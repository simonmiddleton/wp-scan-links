#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#     "pymysql>=1.1.0",
#     "requests>=2.31.0",
#     "rich>=13.0.0",
#     "cryptography>=42.0.0",
# ]
# ///
"""
Scan WordPress posts and pages for external URLs and embeds.

Usage:
    uv run scan-links.py [options]

    --wp-config FILE      Path to wp-config.php (default: next to this script)
    --output FILE.html    Write results to HTML file (default: console)
    --test                Test each URL for accessibility and embed permissions
    --timeout N           HTTP timeout in seconds (default: 10)
    --report-url URL      URL where the HTML report will be served, shown in the
                          summary (default: file:// path of --output)
    --db FILE             SQLite database recording every check result
                          (default: ~/.local/share/scan-links/history.sqlite)
    --no-db               Don't record results or show failure history
    --persistent N        Consecutive failures before a failure is flagged as
                          persistent (default: 3)

Detects:
  - Regular external URLs (href, src, action attributes, CSS url())
  - Embed URLs (iframe src, embed src, object data)
  - Bare URLs alone on their own line (treated as embeds); bare URLs that
    share a line with other text are treated as plain references

When testing embeds, checks that:
  - The resource exists (HTTP 200)
  - Embedding is allowed (X-Frame-Options and CSP headers)

With --test, results are sorted: failures first (grouped by status), then
redirects, skipped and finally successful URLs. Each check is recorded in a
local SQLite database, and the HTML report shows each failure's history
(consecutive failures, when it last worked, intermittent vs persistent).

Interrupt testing with Ctrl+C — partial results will still be output.

When not attached to a terminal (e.g. run from cron), per-URL progress is
suppressed so the output is just the summary and a link to the HTML report.
"""

import argparse
import atexit
import functools
import html as html_lib
from http import HTTPStatus
import re
import os
import signal
import socket
import sqlite3
import sys
import tempfile
import warnings
from collections import defaultdict, deque
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlparse

import ssl as _ssl

import pymysql
import pymysql.cursors
import requests
from requests.exceptions import (
    RequestException,
    ConnectionError as RequestsConnectionError,
    SSLError as RequestsSSLError,
    ConnectTimeout,
    ReadTimeout,
    Timeout,
    TooManyRedirects,
)
from rich.console import Console

console = Console(stderr=True)


def parse_wp_config(config_path: Path) -> dict:
    """
    Parse DB constants and table prefix from wp-config.php and wp-config.env.php files.
    """
    define_re = re.compile(
        r"""define\s*\(\s*['"](\w+)['"]\s*,\s*['"]([^'"]*)['"]\s*\)""",
        re.IGNORECASE,
    )
    prefix_re = re.compile(r"""\$table_prefix\s*=\s*['"]([^'"]+)['"]\s*;""")

    values: dict[str, str] = {}

    def _parse_file(path: Path) -> None:
        text = path.read_text(encoding="utf-8", errors="replace")
        for m in define_re.finditer(text):
            key, val = m.group(1), m.group(2)
            if key not in values:
                values[key] = val
        if "table_prefix" not in values:
            m = prefix_re.search(text)
            if m:
                values["table_prefix"] = m.group(1)

    # Check for seprate config env file
    config_env = config_path.parent / "wp-config.env.php"
    if config_env.exists():
        _parse_file(config_env)

    _parse_file(config_path)
    return values

# Match href/src attributes and CSS url() values containing absolute URLs
URL_PATTERNS = [
    re.compile(r'''(?:href|src|action)\s*=\s*["'](https?://[^"']+)["']''', re.IGNORECASE),
    re.compile(r'''url\(["']?(https?://[^"')]+)["']?\)''', re.IGNORECASE),
]

# Match URLs in embed-specific attributes (data for <object>, src for <iframe>/<embed>)
EMBED_PATTERNS = [
    re.compile(r'''<iframe[^>]+src\s*=\s*["'](https?://[^"']+)["']''', re.IGNORECASE),
    re.compile(r'''<embed[^>]+src\s*=\s*["'](https?://[^"']+)["']''', re.IGNORECASE),
    re.compile(r'''<object[^>]+data\s*=\s*["'](https?://[^"']+)["']''', re.IGNORECASE),
]

# Match bare URLs (on their own line or surrounded by whitespace) — used to find
# links that aren't already captured by an href/src/etc attribute above.
BARE_URL_PATTERN = re.compile(r'(?:^|\s)(https?://[^\s<>"{}|\\^`\[\]]+)(?:\s|$)', re.MULTILINE)

_TITLE_RE = re.compile(r'<title[^>]*>([^<]{1,200})</title>', re.IGNORECASE)

_interrupted = False

# Domains that require a real browser session (Cloudflare, login walls, etc.)
# URLs on these domains are listed but not tested.
BROWSER_ONLY_DOMAINS = {
    "ancestry.com",
    "ancestry.co.uk",
    "ancestry.com.au",
    "ancestry.ca",
    "ancestry.ie",
    "ancestry.de",
    "ancestry.fr",
    "ancestry.it",
    "ancestry.se",
    "ancestry.no",
    "ancestry.dk",
    "ancestry.mx",
    "sciencedirect.com",
    "freepages.rootsweb.com",
    # wikipedia links can be tested however there are a large nunber
    # of them so we hit 429 (rate limiting) quickly. Since wikipedia
    # links are persistent and reliable then we don't need to test them
    "en.wikipedia.org",
    # cemetery links can be tested however there are a large number of
    # them. No rate limiting is done but we don't want to stress the
    # site and the links are persistent and reliable
    "millroadcemetery.org.uk",
    # archive.org refuses connections after a few fetches and links
    # there are stable so don't need testing
    "web.archive.org",
    # Azure WAF protection
    "cwgc.org",
    "britainfromabove.org.uk",
    "oxfordmail.ac.uk",
    "cambstimes.co.uk",
    # return 403 errors
    "architectsjournal.co.uk",
    "astrobin.com",
    # return 405 errors
    "eafa.org.uk",
    "maps.nls.uk",
    "ukcop26.org",
    "cambridgeshire.spydus.co.uk",
    # return 410 errors
    "instagram.com",
    # return 503 errors
    "chsgroup.org.uk",
    # sites known to use Cloudflare protection so can't be checked
    # by the script
    "ccan.co.uk",
    "historicengland.org.uk",
    "orwellparishcouncil.co.uk",
    "meldrethhistory.org.uk",
    # other sites that won't work from curl
    "player.vimeo.com",
    "eprints.soton.ac.uk",
    "livesonline.rcseng.ac.uk",
}


def _is_browser_only(url: str) -> bool:
    host = urlparse(url).netloc.lower().split(":")[0].removeprefix("www.")
    return host in BROWSER_ONLY_DOMAINS or any(
        host.endswith("." + d) for d in BROWSER_ONLY_DOMAINS
    )


# Markers found in Cloudflare JS/managed-challenge response bodies
CF_CHALLENGE_MARKERS = (
    "just a moment",
    "__cf_chl",
    "cf_chl_opt",
    "challenge-platform",
    "/cdn-cgi/challenge-platform",
)


def _is_cf_challenge(resp, body: str = "") -> bool:
    """True if resp is a Cloudflare interstitial/JS challenge (403 or 503).

    Pass a pre-read `body` string when the caller has already consumed the
    response stream. When omitted, reads up to 4 KB (safe on HEAD — returns "").
    """
    if resp.status_code not in (403, 503):
        return False
    if "cloudflare" not in resp.headers.get("server", "").lower():
        return False
    if resp.headers.get("cf-mitigated", "").lower() == "challenge":
        return True
    if not body:
        try:
            body = resp.raw.read(4096, decode_content=True).decode("utf-8", "replace")
        except Exception:
            body = ""
    return any(m in body.lower() for m in CF_CHALLENGE_MARKERS)


def _extract_403_reason(body: str) -> str | None:
    """Extract a short human-readable reason from a 403 response body.

    Tries the <title> tag; strips generic/redundant terms so only the
    site-specific part remains (e.g. 'JSTOR: Access Check', 'Peterhouse').
    Returns None when nothing informative is found.
    """
    m = _TITLE_RE.search(body)
    if not m:
        return None
    title = html_lib.unescape(m.group(1)).strip()
    # Remove noise: leading/trailing code/phrase, pipe-separated site names, etc.
    title = re.sub(r'^\s*403\s*[-–|:]*\s*', '', title, flags=re.IGNORECASE)
    title = re.sub(r'\b(forbidden|error)\b[\s\-–|:]*', '', title, flags=re.IGNORECASE)
    title = re.sub(r'\s+', ' ', title).strip(' -–|:')
    return title[:80] if title else None


def _handle_interrupt(sig, frame):
    global _interrupted
    console.print("\n[yellow]Interrupted — saving results so far...[/yellow]")
    _interrupted = True


def get_connection(cfg: dict):
    return pymysql.connect(
        host=cfg["DB_HOST"],
        user=cfg["DB_USER"],
        password=cfg["DB_PASSWORD"],
        database=cfg["DB_NAME"],
        charset="utf8mb4",
        cursorclass=pymysql.cursors.DictCursor,
    )


def get_site_info(conn, prefix, cfg) -> tuple[str, set[str]]:
    """Return (public site URL, set of internal hostnames).

    The public URL comes from wp_options ('siteurl', falling back to 'home').

    In a decoupled/headless install, WordPress core lets wp-config.php define
    WP_HOME/WP_SITEURL constants that override the wp_options values at
    runtime — typically pointing at a separate backend/CMS host while the
    public-facing domain stays in the database unchanged. Any such constants
    are folded into the internal-hosts set (already parsed generically by
    parse_wp_config, so no host name needs to be known in advance) so links
    to either the public site or its backend are both treated as internal.
    """
    with conn.cursor() as cur:
        cur.execute(
            f"SELECT option_name, option_value FROM {prefix}options WHERE option_name IN ('siteurl', 'home')"
        )
        rows = {r["option_name"]: r["option_value"] for r in cur.fetchall()}

    site_url = rows.get("siteurl") or rows.get("home")
    if not site_url:
        console.print("[red]Error:[/red] siteurl not found in wp_options.")
        sys.exit(1)
    site_url = site_url.rstrip("/")

    hosts = set()
    for val in rows.values():
        host = urlparse(val).netloc.lower().split(":")[0]
        if host:
            hosts.add(host)
    for key in ("WP_HOME", "WP_SITEURL"):
        if key in cfg:
            host = urlparse(cfg[key]).netloc.lower().split(":")[0]
            if host:
                hosts.add(host)

    return site_url, hosts


def fetch_posts(conn, prefix):
    with conn.cursor() as cur:
        cur.execute(f"""
            SELECT ID, post_title, post_type, post_content
            FROM {prefix}posts
            WHERE post_status = 'publish'
              AND post_type IN ('post', 'page')
            ORDER BY ID
        """)
        return cur.fetchall()


def _strip_url_punct(url: str) -> str:
    """Strip trailing punctuation, keeping ) when it closes an unmatched (."""
    while True:
        prev = url
        url = url.rstrip(".,;")
        if url.endswith(")") and url.count("(") < url.count(")"):
            url = url[:-1]
        if url == prev:
            break
    return url


def extract_urls(content):
    urls = set()
    for pattern in URL_PATTERNS:
        for m in pattern.finditer(content or ""):
            urls.add(_strip_url_punct(m.group(1)))
    return urls


def extract_embed_urls(content):
    """Extract URLs used for embedding (iframe, embed, object)."""
    urls = set()
    for pattern in EMBED_PATTERNS:
        for m in pattern.finditer(content or ""):
            urls.add(_strip_url_punct(m.group(1)))
    return urls


def extract_bare_urls(content):
    """Classify bare (non-attribute) URLs by whether the line they're on is
    otherwise empty.

    A bare URL alone on its own line (once HTML tags and WP block comments
    are stripped) is treated as an embed. A bare URL that shares its line
    with other text is just an inline reference, not an embed.

    Returns (embed_urls, reference_urls) — two sets of URLs.
    """
    content = content or ""
    embed_urls = set()
    reference_urls = set()
    for m in BARE_URL_PATTERN.finditer(content):
        raw_url = m.group(1)
        # Use the captured group's own span, not the full match span — the
        # surrounding (?:^|\s)/(?:\s|$) delimiters can consume a newline,
        # which would otherwise pull an adjacent line into the boundaries.
        url_start, url_end = m.span(1)
        line_start = content.rfind("\n", 0, url_start) + 1
        line_end = content.find("\n", url_end)
        if line_end == -1:
            line_end = len(content)
        line = content[line_start:line_end]
        remainder = line.replace(raw_url, "", 1)
        remainder = re.sub(r"<!--.*?-->", "", remainder)
        remainder = re.sub(r"<[^>]+>", "", remainder)
        remainder = remainder.strip()

        url = _strip_url_punct(raw_url)
        if remainder:
            reference_urls.add(url)
        else:
            embed_urls.add(url)
    return embed_urls, reference_urls


def is_external(url, site_hosts):
    try:
        host = urlparse(url).netloc.lower().split(":")[0]
        return bool(host) and host not in site_hosts
    except Exception:
        return False


def collect_urls(posts, site_url, site_hosts):
    """Return sorted list of (url, [(post_id, title, post_url, is_embed, is_bare_ref), ...])."""
    url_refs: dict[str, list] = defaultdict(list)
    for post in posts:
        post_url = f"{site_url}/?p={post['ID']}"
        ref_base = (post["ID"], post["post_title"] or f"(ID {post['ID']})", post_url)

        def _add(url, is_embed, is_bare_ref=False):
            if is_external(url, site_hosts):
                ref = ref_base + (is_embed, is_bare_ref)
                if ref not in url_refs[url]:
                    url_refs[url].append(ref)

        # Collect regular URLs (href/src/action attributes, CSS url())
        for url in extract_urls(post["post_content"]):
            _add(url, is_embed=False)

        # Collect embed URLs (iframe/embed/object)
        for url in extract_embed_urls(post["post_content"]):
            _add(url, is_embed=True)

        # Collect bare URLs — only an embed if it's alone on its line;
        # otherwise it's a plain reference within surrounding text.
        embed_urls, reference_urls = extract_bare_urls(post["post_content"])
        for url in embed_urls:
            _add(url, is_embed=True)
        for url in reference_urls:
            _add(url, is_embed=False, is_bare_ref=True)

    return sorted(url_refs.items())


def _classify_error(exc: RequestException) -> str:
    """Return a short, human-readable description of a requests exception."""
    if isinstance(exc, ConnectTimeout):
        return "Connect timeout"
    if isinstance(exc, ReadTimeout):
        return "Read timeout"
    if isinstance(exc, Timeout):
        return "Timeout"
    if isinstance(exc, TooManyRedirects):
        return "Too many redirects"

    msg = str(exc)

    if isinstance(exc, RequestsSSLError):
        # Extract the human-readable part after the [SSL: REASON] code:
        # e.g. "[SSL: CERTIFICATE_VERIFY_FAILED] certificate verify failed: unable to get local issuer certificate (_ssl.c:1006)"
        m = re.search(r'\[SSL: [A-Z_]+\]\s*([^(]+?)(?:\s*\(_ssl\.c|$)', msg)
        if m:
            detail = m.group(1).strip().rstrip("')")
            if detail:
                return f"SSL: {detail}"
        # Fallback: look for the ssl.SSLError in the exception chain
        cause = exc.__context__
        while cause is not None:
            if isinstance(cause, _ssl.SSLError) and cause.reason:
                return f"SSL: {cause.reason.replace('_', ' ').lower()}"
            cause = getattr(cause, "__context__", None)
        return "SSL error"

    if isinstance(exc, RequestsConnectionError):
        if any(x in msg for x in (
            "nodename nor servname provided",
            "Name or service not known",
            "getaddrinfo failed",
            "No address associated with hostname",
            "Temporary failure in name resolution",
        )):
            return "DNS failure: host not found"
        if "Connection refused" in msg:
            return "Connection refused"
        if "RemoteDisconnected" in msg or "Connection reset by peer" in msg:
            return "Connection reset by server"
        if "timed out" in msg.lower():
            return "Connection timed out"
        m = re.search(r"Failed to establish a new connection:\s*(.+?)(?:'\)|\"|$)", msg)
        if m:
            return f"Connection failed: {m.group(1).strip()[:80]}"
        return "Connection error"

    return str(exc)[:120]


# --- AIA chasing for servers with incomplete certificate chains -------------
#
# Some servers send only their leaf certificate and omit the intermediate.
# Browsers cope by downloading the missing issuer from the URL in the leaf's
# Authority Information Access (AIA) extension; OpenSSL/requests do not, and
# fail with "unable to get local issuer certificate". We do what browsers do:
# fetch the missing intermediates, check that they are genuinely issued by a
# root in certifi's store, and retry with them added to the CA bundle.
#
# The signature check matters: urllib3 enables X509_V_FLAG_PARTIAL_CHAIN, so
# any certificate in the bundle is treated as a trust anchor.

_INCOMPLETE_CHAIN_NOTE = "Incomplete certificate chain (works in browsers)"
_aia_hosts: set[str] = set()         # hosts whose chain we completed via AIA
_aia_failed_hosts: set[str] = set()  # hosts where AIA chasing didn't help
_aia_pems: list[str] = []            # verified intermediates, PEM
_aia_bundle: str | None = None       # certifi roots + _aia_pems, on disk
_aia_used: set[str] = set()          # hosts that needed AIA in the current check
_trusted_roots = None


def _is_missing_issuer(exc: RequestException) -> bool:
    msg = str(exc)
    return ("unable to get local issuer certificate" in msg
            or "unable to verify the first certificate" in msg)


def _roots():
    global _trusted_roots
    if _trusted_roots is None:
        from cryptography import x509
        with open(requests.certs.where(), "rb") as f:
            with warnings.catch_warnings():
                # certifi has a legacy root with a non-positive serial number
                warnings.simplefilter("ignore")
                _trusted_roots = x509.load_pem_x509_certificates(f.read())
    return _trusted_roots


def _load_certs(data: bytes) -> list:
    from cryptography import x509
    from cryptography.hazmat.primitives.serialization import pkcs7
    loaders = (
        lambda d: [x509.load_der_x509_certificate(d)],
        x509.load_pem_x509_certificates,
        pkcs7.load_der_pkcs7_certificates,  # .p7c bundles
        pkcs7.load_pem_pkcs7_certificates,
    )
    for load in loaders:
        try:
            return load(data)
        except Exception:
            continue
    return []


def _ca_issuer_urls(cert) -> list[str]:
    from cryptography import x509
    from cryptography.x509.oid import AuthorityInformationAccessOID
    try:
        aia = cert.extensions.get_extension_for_class(x509.AuthorityInformationAccess)
    except x509.ExtensionNotFound:
        return []
    return [
        d.access_location.value for d in aia.value
        if d.access_method == AuthorityInformationAccessOID.CA_ISSUERS
        and isinstance(d.access_location, x509.UniformResourceIdentifier)
    ]


def _is_valid_ca(cert, issuer) -> bool:
    """True if `cert` is a currently valid CA certificate signed by `issuer`."""
    from cryptography import x509
    now = datetime.now(timezone.utc)
    if not (cert.not_valid_before_utc <= now <= cert.not_valid_after_utc):
        return False
    try:
        bc = cert.extensions.get_extension_for_class(x509.BasicConstraints).value
    except x509.ExtensionNotFound:
        return False
    if not bc.ca:
        return False
    try:
        cert.verify_directly_issued_by(issuer)
    except Exception:
        return False
    return True


def _aia_complete_chain(host: str, port: int, timeout) -> bool:
    """Fetch and verify the intermediates `host` fails to send. Returns True if
    the CA bundle now holds what's needed to verify it."""
    global _aia_bundle
    from cryptography import x509
    from cryptography.hazmat.primitives.serialization import Encoding

    # Grab the leaf without verifying it — we only want to read its AIA URLs.
    ctx = _ssl.create_default_context()
    ctx.check_hostname = False
    ctx.verify_mode = _ssl.CERT_NONE
    try:
        with socket.create_connection((host, port), timeout=timeout) as sock:
            with ctx.wrap_socket(sock, server_hostname=host) as tls:
                der = tls.getpeercert(binary_form=True)
        cert = x509.load_der_x509_certificate(der)
    except Exception:
        return False

    roots = _roots()
    known = {c.subject: c for c in _load_certs("".join(_aia_pems).encode())}
    chain = []  # fetched intermediates, leaf-most first
    for _ in range(4):
        root = next((r for r in roots if r.subject == cert.issuer), None)
        if root is not None:
            break
        if cert.issuer in known:
            cert = known[cert.issuer]
            continue
        issuer = None
        for u in _ca_issuer_urls(cert):
            try:
                r = requests.get(u, timeout=timeout,
                                 headers={"User-Agent": "link-checker/1.0"})
                r.raise_for_status()
            except RequestException:
                continue
            issuer = next((c for c in _load_certs(r.content)
                           if c.subject == cert.issuer), None)
            if issuer is not None:
                break
        if issuer is None or issuer.subject == issuer.issuer:
            return False  # dead end, or a self-signed cert we won't trust
        chain.append(issuer)
        cert = issuer
    else:
        return False
    if not chain:
        return False

    # Check top-down: the topmost must be signed by a trusted root (or by an
    # intermediate already verified), and each one below by its parent.
    parent = root if root is not None else known.get(chain[-1].issuer)
    if parent is None:
        return False
    for c in reversed(chain):
        if not _is_valid_ca(c, parent):
            return False
        parent = c

    _aia_pems.extend(c.public_bytes(Encoding.PEM).decode() for c in chain)
    if _aia_bundle is None:
        fd, _aia_bundle = tempfile.mkstemp(prefix="scan-links-ca-", suffix=".pem")
        os.close(fd)
        atexit.register(lambda: os.path.exists(_aia_bundle) and os.unlink(_aia_bundle))
    with open(requests.certs.where()) as src, open(_aia_bundle, "w") as dst:
        dst.write(src.read())
        dst.write("\n" + "".join(_aia_pems))
    return True


def _http(method: str, url: str, **kwargs):
    """requests.request() that completes broken certificate chains via AIA,
    like a browser. Records hosts that needed it in _aia_used."""
    host = urlparse(url).hostname
    verify = _aia_bundle if host in _aia_hosts else True
    for _ in range(4):  # one per broken host along a redirect chain
        try:
            resp = requests.request(method, url, verify=verify, **kwargs)
        except RequestsSSLError as e:
            if not _is_missing_issuer(e):
                raise
            req = getattr(e, "request", None)
            failed = urlparse(req.url if req is not None else url)
            fhost = failed.hostname
            if fhost in _aia_failed_hosts or (fhost in _aia_hosts and verify is not True):
                raise
            if fhost not in _aia_hosts:
                if not _aia_complete_chain(fhost, failed.port or 443, kwargs.get("timeout")):
                    _aia_failed_hosts.add(fhost)
                    raise
                _aia_hosts.add(fhost)
            verify = _aia_bundle
            continue
        if verify is not True:
            for r in (*resp.history, resp):
                h = urlparse(r.url).hostname
                if h in _aia_hosts:
                    _aia_used.add(h)
        return resp
    raise RequestsSSLError(f"Too many incomplete certificate chains: {url}")


def _note_incomplete_chain(fn):
    """Append a note to a successful check that relied on AIA chasing."""
    @functools.wraps(fn)
    def wrapper(url, timeout):
        _aia_used.clear()
        code, error, note = fn(url, timeout)
        if _aia_used and error is None and code is not None:
            note = f"{note}; {_INCOMPLETE_CHAIN_NOTE}" if note else _INCOMPLETE_CHAIN_NOTE
        return code, error, note
    return wrapper


# Errors seen when a server silently rejects a browser-like User-Agent.
_UA_BLOCK_ERRORS = frozenset({"Connection reset by server"})


@_note_incomplete_chain
def test_url(url, timeout):
    """Returns (status_code_or_None, error_string_or_None, note_or_None)."""
    browser_headers = {"User-Agent": "Mozilla/5.0 (compatible; link-checker/1.0)"}
    # Some CDNs/origins block requests whose UA claims to be a browser (at least
    # from datacenter IPs) but accept plain bot UAs. Seen as 520 via Cloudflare
    # and 502 via SiteGround's CDN; some SiteGround sites instead drop the
    # connection without responding.
    plain_headers = {"User-Agent": "link-checker/1.0"}

    def _fetch(u, headers=browser_headers):
        try:
            resp = _http("HEAD", u, timeout=timeout, allow_redirects=True, headers=headers)
            if resp.status_code in (403, 404, 405, 503):
                # Fast CF detection from HEAD headers (no body on HEAD).
                if _is_cf_challenge(resp):
                    return None, None, "Cloudflare challenge"
                # Fallback to GET for servers that reject/misbehave on HEAD.
                resp = _http(
                    "GET", u, timeout=timeout, allow_redirects=True, headers=headers, stream=True
                )
                # Read body once — used for CF detection and 403 reason extraction.
                body = ""
                if resp.status_code in (403, 503):
                    try:
                        body = resp.raw.read(4096, decode_content=True).decode("utf-8", "replace")
                    except Exception:
                        pass
                resp.close()
                if _is_cf_challenge(resp, body):
                    return None, None, "Cloudflare challenge"
                note = _extract_403_reason(body) if resp.status_code == 403 else None
                return resp.status_code, None, note
            return resp.status_code, None, None
        except RequestException as e:
            return None, _classify_error(e), None

    code, error, note = _fetch(url)

    if code in (502, 520) or error in _UA_BLOCK_ERRORS:
        retry = _fetch(url, plain_headers)
        if retry[0] is not None and retry[0] != code:
            code, error, note = retry

    if code == 403 and note is None and url.startswith("http:"):
        https_code, https_error, https_note = _fetch("https:" + url[5:])
        if https_code is not None and 200 <= https_code < 300:
            return 200, None, "HTTPS upgrade required"

    return code, error, note


def _check_embed_allowed(resp, url: str, body: str = "") -> str | None:
    """Check if URL can be embedded based on security headers and content analysis.

    Returns None if embedding is allowed, otherwise returns reason embedding is blocked.
    """
    # Check X-Frame-Options header
    x_frame = resp.headers.get("X-Frame-Options", "").strip().upper()
    if x_frame == "DENY":
        return "X-Frame-Options: DENY"
    if x_frame == "SAMEORIGIN":
        try:
            req_host = urlparse(url).netloc.lower()
            return "X-Frame-Options: SAMEORIGIN (may block if parent differs)"
        except Exception:
            return "X-Frame-Options: SAMEORIGIN"

    # Check Content-Security-Policy frame-ancestors
    csp = resp.headers.get("Content-Security-Policy", "")
    if "frame-ancestors" in csp.lower():
        frame_ancestors = re.search(r"frame-ancestors\s+([^;]+)", csp, re.IGNORECASE)
        if frame_ancestors:
            policy = frame_ancestors.group(1).strip()
            if policy == "'none'":
                return "CSP frame-ancestors: 'none'"
            # If it doesn't include 'self' or '*' or our site, it might block
            if "'self'" not in policy and "*" not in policy:
                return f"CSP frame-ancestors: {policy[:60]}"

    # Check for sandbox compatibility issues in content
    if not body and hasattr(resp, 'raw'):
        try:
            body = resp.raw.read(16384, decode_content=True).decode("utf-8", "replace")
        except Exception:
            body = ""

    # Look for patterns that commonly break in sandboxed iframes
    if body:
        # Check for postMessage usage (often breaks with origin=null in sandboxes)
        if 'postMessage' in body:
            pass  # postMessage usage is common, but might indicate iframe incompatibility
        # Check for window.parent or window.top access (breaks in sandboxes)
        if re.search(r'window\.(parent|top|opener|frames)', body, re.IGNORECASE):
            return "Page accesses window.parent/top (breaks in sandboxed iframes)"
        # Check for reCAPTCHA (often has sandbox issues)
        if 'recaptcha' in body.lower():
            return "Page uses reCAPTCHA (may fail in sandboxed iframes)"

    return None


@_note_incomplete_chain
def test_embed_url(url, timeout):
    """Test if a URL exists and can be embedded. Returns (status_code_or_None, error_string_or_None, embed_note_or_None)."""
    result = _check_embed(url, timeout, {"User-Agent": "Mozilla/5.0 (compatible; link-checker/1.0)"})
    if result[0] in (502, 520) or result[1] in _UA_BLOCK_ERRORS:
        # See test_url: some servers reject browser-like UAs.
        retry = _check_embed(url, timeout, {"User-Agent": "link-checker/1.0"})
        if retry[0] is not None and retry[0] != result[0]:
            result = retry
    return result


def _check_embed(url, timeout, headers):
        try:
            resp = _http("HEAD", url, timeout=timeout, allow_redirects=True, headers=headers)
            body = ""

            # For 2xx responses, read body to check for sandbox compatibility issues
            if resp.status_code and 200 <= resp.status_code < 300:
                try:
                    get_resp = _http(
                        "GET", url, timeout=timeout, allow_redirects=True, headers=headers, stream=True
                    )
                    body = get_resp.raw.read(16384, decode_content=True).decode("utf-8", "replace")
                    get_resp.close()
                except Exception:
                    pass
            elif resp.status_code in (403, 404, 405, 503):
                # Fallback to GET for servers that reject/misbehave on HEAD
                resp = _http(
                    "GET", url, timeout=timeout, allow_redirects=True, headers=headers, stream=True
                )
                if resp.status_code in (403, 503):
                    try:
                        body = resp.raw.read(4096, decode_content=True).decode("utf-8", "replace")
                    except Exception:
                        pass
                resp.close()

            # Check if URL exists and can be embedded
            if resp.status_code and 200 <= resp.status_code < 300:
                embed_note = _check_embed_allowed(resp, url, body)
                return resp.status_code, None, embed_note
            else:
                return resp.status_code, None, None
        except RequestException as e:
            return None, _classify_error(e), None


# Codes well-known enough that showing just the number is sufficient.
_COMMON_HTTP_CODES = frozenset({
    200, 201, 204,
    301, 302, 303, 304, 307, 308,
    400, 401, 403, 404, 405, 408, 409, 410, 422, 429,
    500, 501, 502, 503, 504,
})
# Cloudflare-specific codes not in the stdlib HTTPStatus enum.
_EXTRA_STATUS_NAMES = {
    520: "Unknown Error",
    521: "Web Server Down",
    522: "Connection Timed Out",
    523: "Origin Unreachable",
    524: "Timeout Occurred",
    525: "SSL Handshake Failed",
    526: "Invalid SSL Certificate",
    527: "Railgun Error",
    530: "Site Frozen",
}


def _status_reason(code: int) -> str | None:
    """Return a reason phrase for uncommon codes, None for well-known ones."""
    if code in _COMMON_HTTP_CODES:
        return None
    if code in _EXTRA_STATUS_NAMES:
        return _EXTRA_STATUS_NAMES[code]
    try:
        return HTTPStatus(code).phrase
    except ValueError:
        return None


def _status_class(code, error=None):
    if code is None:
        return "fail" if error else "skip"
    if 200 <= code < 300:
        return "ok"
    if 300 <= code < 400:
        return "redirect"
    return "fail"


def _status_label(code, error):
    if error:
        return "ERROR"
    if code is None:
        return "SKIP"
    reason = _status_reason(code)
    return f"{code} {reason}" if reason else str(code)


def esc(s):
    return html_lib.escape(str(s))


# ── Check history (SQLite) ─────────────────────────────────────────────────────

_DB_SCHEMA = """
CREATE TABLE IF NOT EXISTS runs (
    id          INTEGER PRIMARY KEY,
    site_url    TEXT NOT NULL,
    started_at  TEXT NOT NULL,
    finished_at TEXT,
    interrupted INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS checks (
    id          INTEGER PRIMARY KEY,
    run_id      INTEGER NOT NULL REFERENCES runs(id),
    url         TEXT NOT NULL,
    checked_at  TEXT NOT NULL,
    outcome     TEXT NOT NULL,      -- ok | redirect | fail | skip
    status_code INTEGER,
    error       TEXT,
    note        TEXT
);
CREATE INDEX IF NOT EXISTS checks_url ON checks(url, checked_at);
"""


def _default_db_path() -> Path:
    base = os.environ.get("XDG_DATA_HOME") or str(Path.home() / ".local" / "share")
    return Path(base) / "scan-links" / "history.sqlite"


def _now_iso() -> str:
    return datetime.now().isoformat(timespec="seconds")


def open_db(path: Path) -> sqlite3.Connection:
    path.parent.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(path)
    db.executescript(_DB_SCHEMA)
    return db


def start_run(db, site_url: str) -> int:
    cur = db.execute(
        "INSERT INTO runs (site_url, started_at) VALUES (?, ?)", (site_url, _now_iso())
    )
    db.commit()
    return cur.lastrowid


def record_check(db, run_id: int, url: str, result: tuple) -> None:
    code, error, note = result
    db.execute(
        "INSERT INTO checks (run_id, url, checked_at, outcome, status_code, error, note)"
        " VALUES (?, ?, ?, ?, ?, ?, ?)",
        (run_id, url, _now_iso(), _status_class(code, error), code, error, note),
    )


def finish_run(db, run_id: int, interrupted: bool) -> None:
    db.execute(
        "UPDATE runs SET finished_at = ?, interrupted = ? WHERE id = ?",
        (_now_iso(), int(interrupted), run_id),
    )
    db.commit()


def failure_history(db, site_url: str, urls, window: int = 10) -> dict[str, dict]:
    """Summarise past checks of each URL (skipped checks are ignored).

    Returns {url: {streak, since, last_ok, first_checked, checks,
                   recent_fails, recent_total}} where `streak` is the number
    of consecutive failures up to and including the latest check.
    """
    hist = {}
    for url in urls:
        rows = db.execute(
            """SELECT c.checked_at, c.outcome FROM checks c JOIN runs r ON r.id = c.run_id
               WHERE r.site_url = ? AND c.url = ? AND c.outcome != 'skip'
               ORDER BY c.checked_at DESC, c.id DESC""",
            (site_url, url),
        ).fetchall()
        if not rows:
            continue
        streak = 0
        for _, outcome in rows:
            if outcome != "fail":
                break
            streak += 1
        recent = rows[:window]
        hist[url] = {
            "streak": streak,
            "since": rows[streak - 1][0] if streak else None,
            "last_ok": next((t for t, o in rows if o != "fail"), None),
            "first_checked": rows[-1][0],
            "checks": len(rows),
            "recent_fails": sum(1 for _, o in recent if o == "fail"),
            "recent_total": len(recent),
        }
    return hist


def _is_persistent(h: dict | None, threshold: int) -> bool:
    return bool(h) and h["streak"] >= threshold


# ── Result ordering ───────────────────────────────────────────────────────────

# Failures first, then redirects, skipped, untested (interrupted), successes.
_CLASS_RANK = {"fail": 0, "redirect": 1, "skip": 2, "untested": 3, "ok": 4}


def order_for_report(url_list, test_results=None, history=None):
    """Group URLs by status for output.

    Returns [(group_label_or_None, [(url, refs), ...]), ...]. Without test
    results there's a single unlabelled group in URL order. Groups are
    ordered by _CLASS_RANK, then ERROR before numeric codes, codes ascending.
    Within a group, the longest-failing URLs come first, then by error/note
    text so similar problems sit together.
    """
    if test_results is None:
        return [(None, list(url_list))]
    history = history or {}
    groups: dict[tuple, list] = {}
    for url, refs in url_list:
        if url in test_results:
            code, error, note = test_results[url]
            cls = _status_class(code, error)
            label = _status_label(code, error)
            code_key = (0 if error else 1, code or 0)
            detail = error or note or ""
        else:
            cls, label, code_key, detail = "untested", "NOT TESTED", (0, 0), ""
        streak = history.get(url, {}).get("streak", 0)
        groups.setdefault((_CLASS_RANK[cls], code_key, label), []).append(
            ((-streak, detail, url), (url, refs))
        )
    return [
        (label, [item for _, item in sorted(items, key=lambda x: x[0])])
        for (_, _, label), items in sorted(groups.items(), key=lambda g: g[0])
    ]


# ── Console output ────────────────────────────────────────────────────────────

def print_console_list(url_list, test_results=None, history=None):
    for group_label, items in order_for_report(url_list, test_results, history):
        if group_label is not None:
            console.print(f"[bold reverse] {group_label} ({len(items)}) [/bold reverse]\n")
        _print_console_items(items, test_results)


def _print_console_items(items, test_results):
    for url, refs in items:
        if test_results is not None:
            if url in test_results:
                code, error, note = test_results[url]
                if error:
                    status = f"[red]ERROR[/red] [dim]{error}[/dim]"
                elif code is None:
                    status = f"[dim]SKIP ({note})[/dim]"
                else:
                    color = "green" if 200 <= code < 300 else ("yellow" if 300 <= code < 400 else "red")
                    suffix = f" [dim]({note})[/dim]" if note else ""
                    status = f"[{color}]{code}[/{color}]{suffix}"
            else:
                status = "[dim]—[/dim]"
            console.print(f"{status}  [bold]{url}[/bold]")
        else:
            console.print(f"[bold]{url}[/bold]")

        for ref in refs:
            _, title, post_url, *rest = ref
            is_embed = rest[0] if len(rest) > 0 else False
            is_bare_ref = rest[1] if len(rest) > 1 else False
            embed_label = " [yellow][EMBED][/yellow]" if is_embed else ""
            ref_note = " [dim](bare link, referenced in text — not an embed)[/dim]" if is_bare_ref else ""
            console.print(f"     [dim]↳ {title}[/dim]{embed_label}{ref_note}  [blue]{post_url}[/blue]")
        console.print()


# ── HTML output ───────────────────────────────────────────────────────────────

_HTML_STYLE = """
body { font-family: system-ui, -apple-system, sans-serif; font-size: 14px;
       padding: 1.5rem 2rem; color: #222; max-width: 1400px; margin: 0 auto; }
h1 { font-size: 1.25rem; margin-bottom: 0.2rem; }
.meta { color: #666; font-size: 0.85rem; margin-bottom: 1.5rem; }
table { border-collapse: collapse; width: 100%; table-layout: fixed; }
col.url { width: 40%; }
col.status { width: 18%; }
col.refs { width: 42%; }
col.refs-only { width: 55%; }
th { text-align: left; padding: 0.5rem 0.75rem; background: #f0f0f0;
     border-bottom: 2px solid #ccc; position: sticky; top: 0; }
td { padding: 0.4rem 0.75rem; border-bottom: 1px solid #e8e8e8;
     vertical-align: top; word-break: break-all; }
tr.ok td { background: #f6fff6; }
tr.fail td { background: #fff5f5; }
tr.redirect td { background: #fffbe6; }
.ok { color: #1a7a1a; font-weight: bold; }
.fail, .error { color: #c00; font-weight: bold; }
.redirect { color: #8a5a00; font-weight: bold; }
.untested { color: #aaa; }
.skip { color: #888; }
tr.skip td { background: #f8f8f8; }
small { display: block; color: #777; font-size: 0.8em; word-break: break-all; }
a.ext { color: #1155cc; }
a.post { color: #555; font-size: 0.88em; }
a.edit { color: #999; font-size: 0.8em; margin-left: 0.4em; }
a.edit:hover { color: #1155cc; }
.refs { display: flex; flex-direction: column; gap: 2px; }
.ref-item { display: flex; align-items: baseline; gap: 4px; }
.embed-badge { background: #fff3cd; color: #856404; padding: 2px 6px; border-radius: 3px; font-size: 0.75em; font-weight: bold; }
.ref-badge { background: #eee; color: #666; padding: 2px 6px; border-radius: 3px; font-size: 0.75em; font-style: italic; }
tr.group td { background: #e4e4e4; font-weight: bold; border-bottom: 1px solid #ccc; padding-top: 0.6rem; }
tr.group .count { color: #666; font-weight: normal; }
.hist { margin-top: 0.3rem; color: #555; font-size: 0.8em; word-break: normal; }
.hist div { margin-top: 1px; }
.hist-badge { display: inline-block; padding: 1px 6px; border-radius: 3px; font-size: 0.75em;
              font-weight: bold; margin-top: 0.3rem; }
.hist-badge.persistent { background: #c00; color: #fff; }
.hist-badge.intermittent { background: #fde2c4; color: #8a4500; }
.hist-badge.new { background: #dbe8ff; color: #1a4fa0; }
.filter { margin: 0 0 1rem; font-size: 0.9rem; }
"""

def summary_parts(url_list, test_results=None, site_url=None,
                  history=None, threshold=3) -> list[str]:
    """Summary line items shown at the top of the HTML report (unescaped)."""
    parts = [f"{len(url_list)} URLs"]
    if site_url:
        parts.append(f"site: {site_url}")
    if test_results is not None:
        tested_count = len(test_results)
        fail_count = sum(
            1 for code, err, note in test_results.values()
            if err or (code is not None and code >= 400)
        )
        skip_count = sum(
            1 for code, err, note in test_results.values()
            if code is None and not err
        )
        parts += [f"{tested_count - skip_count} tested", f"{fail_count} failed/error"]
        if skip_count:
            parts.append(f"{skip_count} skipped (browser-only)")
        if history is not None and fail_count:
            persistent = sum(
                1 for url, (code, err, _) in test_results.items()
                if _status_class(code, err) == "fail"
                and _is_persistent(history.get(url), threshold)
            )
            parts.append(f"{persistent} persistent failures (≥{threshold} consecutive)")
    return parts


def _date(iso: str) -> str:
    return iso[:10]


def _history_html(h: dict | None, threshold: int) -> str:
    """Failure-history block shown under a failing URL's status."""
    if not h:
        return ""
    streak = h["streak"]
    lines = []
    if h["checks"] == 1:
        badge = ("new", "first check")
        lines.append("First time checked")
    elif streak >= threshold:
        badge = ("persistent", "persistent")
    elif h["recent_fails"] > streak:
        badge = ("intermittent", "intermittent")
    elif streak == 1:
        badge = ("new", "new failure")
    else:
        badge = None

    if streak > 1:
        lines.append(f"Failed last {streak} checks, since {_date(h['since'])}")
    elif streak == 1 and h["checks"] > 1:
        lines.append("Failed this check only")
    if h["last_ok"]:
        lines.append(f"Last OK {_date(h['last_ok'])}")
    elif h["checks"] > 1:
        lines.append(f"Never OK (first checked {_date(h['first_checked'])})")
    if h["recent_total"] > 1 and h["recent_fails"] != streak:
        lines.append(f"{h['recent_fails']} of last {h['recent_total']} checks failed")

    badge_html = (
        f'<span class="hist-badge {badge[0]}">{esc(badge[1])}</span>' if badge else ""
    )
    return (
        f'{badge_html}<div class="hist">'
        + "".join(f"<div>{esc(line)}</div>" for line in lines)
        + "</div>"
    )


_FILTER_JS = """
const cb = document.getElementById('persistent-only');
if (cb) cb.addEventListener('change', () => {
  const t = +cb.dataset.threshold;
  let groupRow = null, visible = 0;
  const flush = () => { if (groupRow) groupRow.hidden = cb.checked && visible === 0; };
  for (const tr of document.querySelectorAll('tbody tr')) {
    if (tr.classList.contains('group')) { flush(); groupRow = tr; visible = 0; continue; }
    const show = !cb.checked || +(tr.dataset.streak || 0) >= t;
    tr.hidden = !show;
    if (show) visible++;
  }
  flush();
});
"""


def write_html(url_list, output_file, test_results=None, site_url=None, timestamp=None,
               history=None, threshold=3):
    has_test = test_results is not None
    timestamp = timestamp or datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    title = "WordPress External Links"
    if has_test:
        title += " — Test Results"

    if has_test:
        col_defs = '<col class="url"><col class="status"><col class="refs">'
        header = "<tr><th>URL</th><th>Status</th><th>Referenced By</th></tr>"
    else:
        col_defs = '<col class="url"><col class="refs-only">'
        header = "<tr><th>URL</th><th>Referenced By</th></tr>"

    n_cols = 3 if has_test else 2
    rows = []
    for group_label, items in order_for_report(url_list, test_results, history):
        if group_label is not None:
            rows.append(
                f'<tr class="group"><td colspan="{n_cols}">{esc(group_label)} '
                f'<span class="count">· {len(items)}</span></td></tr>'
            )
        for url, refs in items:
            rows.append(_html_row(url, refs, test_results, site_url, history, threshold))

    meta = " &nbsp;·&nbsp; ".join(
        esc(p) for p in summary_parts(url_list, test_results, site_url, history, threshold)
    )

    filter_html = ""
    if history and has_test:
        filter_html = (
            f'<p class="filter"><label><input type="checkbox" id="persistent-only" '
            f'data-threshold="{threshold}"> Show only persistent failures '
            f'(failed ≥{threshold} consecutive checks)</label></p>'
        )

    page = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)}</title>
<style>{_HTML_STYLE}</style>
</head>
<body>
<h1>{esc(title)}</h1>
<p class="meta">Generated {timestamp} &nbsp;·&nbsp; {meta}</p>
{filter_html}
<table>
<colgroup>{col_defs}</colgroup>
<thead>{header}</thead>
<tbody>
{"".join(rows)}
</tbody>
</table>
<script>{_FILTER_JS}</script>
</body>
</html>
"""
    Path(output_file).write_text(page, encoding="utf-8")


def _html_row(url, refs, test_results, site_url, history, threshold) -> str:
    has_test = test_results is not None
    def _make_ref_html(ref):
        pid, t, pu = ref[0], ref[1], ref[2]
        is_embed = ref[3] if len(ref) > 3 else False
        is_bare_ref = ref[4] if len(ref) > 4 else False
        embed_badge = '<span class="embed-badge">[EMBED]</span>' if is_embed else ''
        ref_badge = '<span class="ref-badge" title="Bare link surrounded by other text — treated as a reference, not an embed">reference only</span>' if is_bare_ref else ''
        return (
            f'<span class="ref-item">'
            f'<a class="post" href="{esc(pu)}" target="_blank">{esc(t)}</a>'
            f'{embed_badge}{ref_badge}'
            f'<a class="edit" href="{esc(site_url)}/wp-admin/post.php?post={pid}&action=edit" target="_blank">(edit)</a>'
            f'</span>'
        )
    ref_html = '<div class="refs">' + "".join(_make_ref_html(ref) for ref in refs) + "</div>"

    if has_test:
        if url not in test_results:
            status_html = '<span class="untested">—</span>'
            row_class = ""
        else:
            code, error, note = test_results[url]
            cls = _status_class(code, error)
            label = _status_label(code, error)
            extra = f"<small>{esc(error[:120])}</small>" if error else (f"<small>{esc(note)}</small>" if note else "")
            row_class = f' class="{cls}"'
            if cls == "fail" and history is not None:
                h = history.get(url)
                extra += _history_html(h, threshold)
                row_class += f' data-streak="{h["streak"] if h else 0}"'
            status_html = f'<span class="{cls}">{label}</span>{extra}'
        return (
            f'<tr{row_class}>'
            f'<td><a class="ext" href="{esc(url)}" target="_blank">{esc(url)}</a></td>'
            f'<td>{status_html}</td>'
            f'<td>{ref_html}</td>'
            f"</tr>"
        )
    else:
        return (
            f"<tr>"
            f'<td><a class="ext" href="{esc(url)}" target="_blank">{esc(url)}</a></td>'
            f'<td>{ref_html}</td>'
            f"</tr>"
        )


# ── Main ──────────────────────────────────────────────────────────────────────

def main():
    signal.signal(signal.SIGINT, _handle_interrupt)

    script_dir = Path(__file__).resolve().parent

    parser = argparse.ArgumentParser(
        description="Scan WordPress posts/pages for external URLs.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--wp-config", metavar="FILE",
        default=str(script_dir / "wp-config.php"),
        help="Path to wp-config.php (default: wp-config.php next to this script)",
    )
    parser.add_argument(
        "--output", metavar="FILE.html",
        help="Write results to HTML file (default: console)",
    )
    parser.add_argument(
        "--test", action="store_true",
        help="Test each URL and report HTTP status",
    )
    parser.add_argument(
        "--timeout", type=float, default=10, metavar="SECS",
        help="HTTP request timeout in seconds (default: 10)",
    )
    parser.add_argument(
        "--report-url", metavar="URL",
        help="URL where the HTML report is served, shown in the summary "
             "(default: file:// path of --output)",
    )
    parser.add_argument(
        "--db", metavar="FILE", default=str(_default_db_path()),
        help="SQLite database recording each check result "
             "(default: %(default)s)",
    )
    parser.add_argument(
        "--no-db", action="store_true",
        help="Don't record check results or show failure history",
    )
    parser.add_argument(
        "--persistent", type=int, default=3, metavar="N",
        help="Consecutive failed checks before a failure counts as persistent "
             "(default: 3)",
    )
    args = parser.parse_args()

    # Per-URL progress is only useful interactively; under cron it would
    # bury the summary in the emailed output.
    progress = console.is_terminal

    # Load config
    config_path = Path(args.wp_config)
    if not config_path.exists():
        console.print(f"[red]Error:[/red] wp-config.php not found: {config_path}")
        sys.exit(1)
    cfg = parse_wp_config(config_path)
    for key in ("DB_HOST", "DB_USER", "DB_PASSWORD", "DB_NAME"):
        if key not in cfg:
            console.print(f"[red]Error:[/red] {key} not found in {config_path}")
            sys.exit(1)
    table_prefix = cfg.get("table_prefix", "wp_")

    # Connect and gather data
    conn = get_connection(cfg)
    site_url, site_hosts = get_site_info(conn, table_prefix, cfg)
    console.print(f"[dim]Site: {site_url}[/dim]")
    if len(site_hosts) > 1:
        console.print(f"[dim]Internal hosts: {', '.join(sorted(site_hosts))}[/dim]")

    posts = fetch_posts(conn, table_prefix)
    console.print(f"[dim]{len(posts)} published posts/pages[/dim]")

    url_list = collect_urls(posts, site_url, site_hosts)
    conn.close()
    console.print(f"[dim]{len(url_list)} unique external URLs[/dim]\n")

    # Test URLs if requested
    test_results = None
    history = None
    db = run_id = None
    if args.test:
        test_results = {}
        total = len(url_list)
        if not args.no_db:
            db = open_db(Path(args.db))
            run_id = start_run(db, site_url)

        def _set_result(url, result) -> None:
            test_results[url] = result
            if db is not None:
                record_check(db, run_id, url, result)
        if progress:
            console.print(f"Testing {total} URLs (Ctrl+C to stop and save partial results)\n")

        def _domain(url: str) -> str:
            return urlparse(url).netloc.lower()

        def _print_status(code, error, note=None) -> None:
            if not progress:
                return
            if error:
                console.print(f"[red]ERROR[/red] [dim]{error}[/dim]")
            elif code is None:
                console.print(f"[dim]SKIP ({note})[/dim]")
            else:
                color = "green" if 200 <= code < 300 else ("yellow" if 300 <= code < 400 else "red")
                label = _status_label(code, None)
                suffix = f" [dim]({note})[/dim]" if note else ""
                console.print(f"[{color}]{label}[/{color}]{suffix}")

        def _has_embed_ref(refs: list) -> bool:
            """Check if any ref is an embed (4th element is True)."""
            return any(len(ref) > 3 and ref[3] for ref in refs)

        queue: deque[tuple] = deque(
            (i, url, refs) for i, (url, refs) in enumerate(url_list)
        )
        retries: list[tuple] = []   # (orig_index, url, refs) deferred due to 429
        deferred_domains: set[str] = set()
        seq = 0  # running count for progress label

        # Phase 1: main queue
        while queue and not _interrupted:
            orig_idx, url, refs = queue.popleft()
            seq += 1
            if progress:
                console.print(f"[dim][{seq}/{total}][/dim] {url} ", end="")

            if _is_browser_only(url):
                _print_status(None, None, "browser-only")
                _set_result(url, (None, None, "browser-only"))
                continue

            # Use embed tester if this URL is used for embedding
            if _has_embed_ref(refs):
                code, error, note = test_embed_url(url, args.timeout)
            else:
                code, error, note = test_url(url, args.timeout)

            if code == 429:
                domain = _domain(url)
                deferred_domains.add(domain)
                retries.append((orig_idx, url, refs))
                # Sweep remaining queue: pull out all same-domain entries
                remaining: deque[tuple] = deque()
                for item in queue:
                    (retries if _domain(item[1]) == domain else remaining).append(item)
                queue = remaining
                if progress:
                    console.print("[yellow]429 — rate limited, deferred[/yellow]")
            else:
                _set_result(url, (code, error, note))
                _print_status(code, error, note)

        # Phase 2: retry deferred URLs
        if retries and not _interrupted:
            n_domains = len(deferred_domains)
            if progress:
                console.print(
                    f"\n[bold]Retrying {len(retries)} deferred URL(s) "
                    f"from {n_domains} rate-limited domain(s)[/bold]\n"
                )
            for orig_idx, url, refs in retries:
                if _interrupted:
                    break
                if progress:
                    console.print(f"[dim][retry][/dim] {url} ", end="")
                if _has_embed_ref(refs):
                    code, error, note = test_embed_url(url, args.timeout)
                else:
                    code, error, note = test_url(url, args.timeout)
                _set_result(url, (code, error, note))
                _print_status(code, error, note)

        if progress:
            console.print()

        if db is not None:
            finish_run(db, run_id, _interrupted)
            failing = [u for u, (c, e, _) in test_results.items()
                       if _status_class(c, e) == "fail"]
            history = failure_history(db, site_url, failing)
            db.close()

    # Output results
    if args.output:
        timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        write_html(url_list, args.output, test_results, site_url, timestamp,
                   history, args.persistent)
        report_link = args.report_url or Path(args.output).resolve().as_uri()
        console.print(f"Generated {timestamp}")
        for part in summary_parts(url_list, test_results, site_url, history, args.persistent):
            console.print(f"  {part}", highlight=False, soft_wrap=True)
        # soft_wrap stops Rich folding long URLs at 80 columns off-terminal
        console.print(f"[green]Report:[/green] {report_link}", soft_wrap=True)
    else:
        print_console_list(url_list, test_results, history)


if __name__ == "__main__":
    main()
