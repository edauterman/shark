"""Measure page loads through a client proxy for the page-load table (tab:pageload).

Baseline: start the proxy first (servers from scripts/web_deploy.py), then
run from paper_figs/:

    go run ./cmd/plaintext_proxy -servers scripts/config/pageload_servers_baseline.json
    python3 repro_pageload_measure.py --system baseline --site mitnews --runs 10

Private: the script starts the proxy itself and restarts it before every load
(one 17-round batch per page view; see EVAL_INSTRUCTIONS.md):

    python3 repro_pageload_measure.py --system private --site webmd \
        --proxy-cmd "/tmp/lw_proxy -rounds 17 -max-batches 1 -servers ../scripts/config/pageload_servers_private.json"
    python3 repro_pageload_measure.py --system private --site webmd --manual  # your own browser

Each run of each URL:
  1. waits until the proxy is idle and resets its counters (GET/POST on
     the proxy's -stats-addr, default 127.0.0.1:8889),
  2. loads the page in a fresh browser context (empty cache) through the proxy,
  3. reads first render (first-contentful-paint) and page load (the load event's
     end) from the browser's Performance API, both relative to navigation start,
  4. waits for the proxy to go idle again (the private proxy finishes its fixed
     R-round batch) and saves its counters: bytes up/down and, for the private
     system, metadata/data block queries and how many were useful.
One JSON line per run is appended to --out (default
repro_out/pageload/<system>.jsonl); repro_table_pageload.py turns them into the
table.

Automated mode uses Playwright's Firefox, set up like the README's browser
instructions: HTTP proxy, HSTS preload list and HTTPS-only/first off, caches
off.  Install with `pip install playwright && python -m playwright install
firefox` (on Linux also `sudo python -m playwright install-deps firefox`).

Manual mode prints each URL and a console snippet; open the URL in a fresh
private window of a browser that uses the proxy (README "Browser setup"), run
the snippet in DevTools, and paste what it copies.  The proxy counters are
recorded the same way as in automated mode.
"""

import argparse
import datetime
import gzip
import json
import os
import shlex
import subprocess
import sys
import time
import urllib.request

from repro_common import REPRO_OUT_DIR
import repro_pageload_render as render

# (site, label, URL) in the paper's order.  The proxies only speak plain HTTP.
URLS = [
    ("webmd", "Home page", "http://www.webmd.com/"),
    ("webmd", "Article", "http://www.webmd.com/drugs/2/drug-5190/clopidogrel-oral/details"),
    ("webmd", "Article", "http://www.webmd.com/cancer/understanding-cancer-basics"),
    ("mitnews", "Home page", "http://news.mit.edu/"),
    ("mitnews", "Article", "http://news.mit.edu/2025/studying-war-new-nuclear-age-caitlin-talmadge-1028"),
    ("mitnews", "Article", "http://news.mit.edu/2025/new-method-could-improve-manufacturing-gene-therapy-drugs-1028"),
]

TIMING_JS = """() => {
  const n = performance.getEntriesByType('navigation')[0];
  const p = performance.getEntriesByName('first-contentful-paint')[0];
  return {first_render_ms: p ? p.startTime : null,
          page_load_ms: n ? n.loadEventEnd : null,
          dom_content_loaded_ms: n ? n.domContentLoadedEventEnd : null,
          dom_interactive_ms: n ? n.domInteractive : null,
          resources: performance.getEntriesByType('resource').length,
          html_chars: document.documentElement.outerHTML.length,
          time_origin_ms: performance.timeOrigin};
}"""

# For manual mode: run in the DevTools console after the page has loaded; it
# copies one JSON line to the clipboard (copy() is a DevTools console helper).
CONSOLE_SNIPPET = ("copy(JSON.stringify((n=>({first_render_ms:(performance.getEntriesByName("
                   "'first-contentful-paint')[0]||{}).startTime??null,page_load_ms:n.loadEventEnd}))"
                   "(performance.getEntriesByType('navigation')[0])))")

FIREFOX_PREFS = {
    # README "Browser setup": plain HTTP through the proxy, no HSTS/HTTPS upgrades.
    "network.stricttransportsecurity.preloadlist": False,
    "dom.security.https_only_mode": False,
    "dom.security.https_first": False,
    "dom.security.https_first_schemeless": False,
    # Every run starts cold.
    "browser.cache.disk.enable": False,
    "browser.cache.memory.enable": False,
    "browser.cache.offline.enable": False,
    # No speculative or background requests through the proxy.
    "network.http.speculative-parallel-limit": 0,
    "network.dns.disablePrefetch": True,
    "network.prefetch-next": False,
    "network.predictor.enabled": False,
    "browser.urlbar.speculativeConnect.enabled": False,
}


class Proxy:
    """The proxy's stats endpoint (lightweb/webstats)."""

    def __init__(self, addr):
        self.base = "http://" + addr

    def stats(self):
        with urllib.request.urlopen(self.base + "/stats", timeout=10) as r:
            return json.load(r)

    def reset(self):
        urllib.request.urlopen(urllib.request.Request(self.base + "/reset", method="POST"), timeout=10).close()

    def wait_idle(self, quiet_s, timeout_s):
        """Wait until no browser request is in flight and no batch is running
        for quiet_s seconds.  Returns the last snapshot."""
        deadline = time.time() + timeout_s
        idle_since = None
        while True:
            s = self.stats()
            if s["in_flight"] == 0 and not s["batch_running"]:
                idle_since = idle_since or time.time()
                if time.time() - idle_since >= quiet_s:
                    return s
            else:
                idle_since = None
            if time.time() > deadline:
                print(f"  warning: proxy still busy after {timeout_s:.0f} s "
                      f"(in_flight={s['in_flight']}, batch_running={s['batch_running']})")
                return s
            time.sleep(0.2)


def summarize(stats):
    out = {"bytes_up": stats["bytes_up"], "bytes_down": stats["bytes_down"],
           "requests": stats["requests"], "batches": len(stats["batches"])}
    if stats["batches"]:
        for k in ("metadata_queries", "useful_metadata_queries", "data_queries", "useful_data_queries"):
            out[k] = sum(b[k] for b in stats["batches"])
        out["rounds"] = stats["batches"][0]["rounds"]
    return out


def describe(rec):
    s = rec["stats"]
    f = lambda x: "n/a" if x is None else f"{x:.3f} s"
    t = f"first render {f(rec['first_render_s'])}, page load {f(rec['page_load_s'])}"
    q = ""
    if s.get("batches"):
        q = (f", metadata {s['useful_metadata_queries']}/{s['metadata_queries']}, "
             f"data {s['useful_data_queries']}/{s['data_queries']} useful, {s['batches']} batch(es)")
    return f"{t}; up {s['bytes_up'] / 1024:.1f} KB, down {s['bytes_down'] / 1024:.1f} KB{q}"


def check(rec, system):
    s = rec["stats"]
    if system == "private" and s["batches"] != 1:
        print(f"  warning: {s['batches']} browsing batches during this page (expected 1); "
              "requests that arrive after a batch's rounds start another batch")
    if rec["page_load_s"] is not None and rec["first_render_s"] is None:
        print("  warning: no first-contentful-paint entry (nothing painted, or the browser doesn't report it)")
    if rec.get("html_chars") is not None and rec["html_chars"] < 100:
        print(f"  warning: the page is nearly empty ({rec['html_chars']} characters of HTML); the proxy "
              "probably failed to fetch it (see the proxy's output)")


def ms_to_s(x):
    return None if x is None else x / 1000.0


# ---------------------------------------------------------------------------
# Private system: one 17-round batch per page view (cmd/proxy -max-batches 1,
# restarted before every load so each page view starts cold).
#
#   first render = first-contentful-paint (browser)
#   page load    = end of the round in which the proxy delivered the last
#                  resource that lightweb has for the page, from navigation start
#   comm         = the page view's batch (all of it)
#
# "Lightweb has it" means the URL is in the site's url_assignments (exported to
# repro_out/pageload/lightweb_urls_<site>.json.gz); the proxy hashes the URL
# without "http://", with "index.html" after a trailing "/".

def lightweb_key(url):
    k = url.split("://", 1)[-1].split("#", 1)[0]
    return k + "index.html" if k.endswith("/") else k


_LW_URLS = {}


def lightweb_urls(args, site):
    path = args.lightweb_urls or os.path.join(REPRO_OUT_DIR, "pageload", f"lightweb_urls_{site}.json.gz")
    if path not in _LW_URLS:
        with gzip.open(path, "rt") as f:
            _LW_URLS[path] = set(json.load(f))
    return _LW_URLS[path]


def lightweb_page_load(stats, lw, time_origin_ms):
    """Page load and per-request breakdown from the proxy's request log."""
    log = stats.get("log", [])
    delivered = [r for r in log if lightweb_key(r["url"]) in lw and r["resp_bytes"] > 0]
    missed = [r["url"] for r in log if lightweb_key(r["url"]) in lw and r["resp_bytes"] == 0]
    absent = [r["url"] for r in log if lightweb_key(r["url"]) not in lw]
    out = {"requests_total": len(log), "lightweb_delivered": len(delivered),
           "lightweb_not_delivered": len(missed), "not_in_lightweb": len(absent),
           "not_delivered_urls": missed, "not_in_lightweb_urls": absent,
           "page_load_ms": None, "last_delivery_round": None}
    if not delivered or time_origin_ms is None:
        return out
    out["delivered"] = [[r["url"], round((r["end_ms"] - time_origin_ms) / 1000, 3)] for r in delivered]
    last = max(r["end_ms"] for r in delivered)
    rounds = [t for b in stats.get("batches", []) for t in b.get("round_end_ms") or []]
    # The proxy notes a round's end when its queries return; the browser gets
    # the response a few ms later.  Match a delivery to the round that just
    # ended (tolerance: a quarter of a round, at most 100 ms).
    gaps = [b - a for a, b in zip(rounds, rounds[1:])]
    slack = min(100.0, 0.25 * sorted(gaps)[len(gaps) // 2]) if gaps else 100.0
    later = [t for t in rounds if t >= last - slack]
    end = min(later) if later else last  # after the last round (shouldn't happen): use its own time
    out["page_load_ms"] = end - time_origin_ms
    out["last_delivery_round"] = (rounds.index(end) + 1) if later else None
    return out


class ProxyProcess:
    """Starts a fresh proxy (--proxy-cmd) for each page load."""

    def __init__(self, cmd, log_path, stats):
        self.cmd, self.log_path, self.stats, self.p = shlex.split(cmd), log_path, stats, None

    def start(self, timeout=120):
        self.stop()
        log = open(self.log_path, "a")
        log.write(f"\n=== {datetime.datetime.now().isoformat(timespec='seconds')} {' '.join(self.cmd)}\n")
        log.flush()
        self.p = subprocess.Popen(self.cmd, stdout=log, stderr=subprocess.STDOUT)
        deadline = time.time() + timeout
        while time.time() < deadline:
            if self.p.poll() is not None:
                sys.exit(f"error: proxy exited (code {self.p.returncode}); see {self.log_path}")
            try:
                if self.stats.stats().get("ready"):
                    return
            except OSError:
                pass
            time.sleep(0.2)
        sys.exit(f"error: proxy not ready after {timeout} s; see {self.log_path}")

    def stop(self):
        if self.p and self.p.poll() is None:
            self.p.terminate()
            try:
                self.p.wait(10)
            except subprocess.TimeoutExpired:
                self.p.kill()
                self.p.wait()
        self.p = None


VIEWPORT = {"width": 1280, "height": 720}


def new_context(browser, args):
    """Fresh context (no cache, cookies or storage) with the render probe."""
    ctx = browser.new_context(viewport=VIEWPORT)
    ctx.add_init_script(render.RENDER_INIT_JS)
    return ctx


def render_metrics(page, delivered_urls):
    """Last-render metrics (repro_pageload_render.py); call after the batch."""
    try:
        data = page.evaluate(render.RENDER_READ_JS)
    except Exception as e:
        return {"render_error": str(e).splitlines()[0]}
    r = render.last_render(data, delivered_urls)
    for k in ("last_render", "last_render_viewport", "last_dom_mutation"):
        r[k + "_s"] = ms_to_s(r.pop(k + "_ms"))
    return r


def run_private(args, urls, proxy, write):
    from playwright.sync_api import sync_playwright
    pp = ProxyProcess(args.proxy_cmd, args.proxy_log, proxy)
    try:
        with sync_playwright() as p:
            browser = p.firefox.launch(headless=not args.headed, proxy={"server": "http://" + args.proxy},
                                       firefox_user_prefs=FIREFOX_PREFS)
            version = f"firefox {browser.version} (playwright)"
            print(f"Browser: {version}, proxy {args.proxy} (restarted per load: {args.proxy_cmd})")
            for site, label, url in urls:
                lw = lightweb_urls(args, site if site != "custom" else args.site)
                for run in range(-args.warmup, args.runs):
                    pp.start()
                    proxy.reset()
                    ctx = new_context(browser, args)
                    page = ctx.new_page()
                    error, timings = None, {}
                    try:
                        # With one batch, every request is answered by the batch's end, so
                        # the load event fires then at the latest.
                        page.goto(url, wait_until="load", timeout=args.timeout * 1000)
                    except Exception as e:
                        error = str(e).splitlines()[0]
                    stats = proxy.wait_idle(args.quiet, args.timeout)
                    try:
                        timings = page.evaluate(TIMING_JS)
                    except Exception as e:
                        error = error or str(e).splitlines()[0]
                    pl = lightweb_page_load(stats, lw, timings.get("time_origin_ms"))
                    rm = render_metrics(page, [u for u, _ in pl.get("delivered", [])])
                    shot = None
                    if want_screenshot(args, run):
                        shot = screenshot_path(args, URLS.index((site, label, url)) if (site, label, url) in URLS
                                               else urls.index((site, label, url)), site, url, run)
                        try:
                            page.screenshot(path=shot, full_page=True, timeout=args.timeout * 1000)
                        except Exception as e:
                            print(f"  warning: screenshot failed: {str(e).splitlines()[0]}")
                            shot = None
                    ctx.close()
                    pp.stop()
                    browser_load = timings.get("page_load_ms")
                    timings["page_load_ms"] = pl.pop("page_load_ms")
                    extra = dict(pl, browser_load_event_s=ms_to_s(browser_load), **rm)
                    write(site, label, url, run, version, timings, stats, error, screenshot=shot, extra=extra)
            browser.close()
    finally:
        pp.stop()


def want_screenshot(args, run):
    if args.screenshots == "all":
        return True
    return args.screenshots == "last" and run == args.runs - 1


def screenshot_path(args, idx, site, url, run):
    slug = url.split("://", 1)[-1].rstrip("/").replace("/", "_") or site
    slug = "".join(c if c.isalnum() or c in "._-" else "-" for c in slug)[:100]
    d = os.path.join(args.screenshot_dir, args.system)
    os.makedirs(d, exist_ok=True)
    tag = "warmup" if run < 0 else f"run{run + 1}"
    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    return os.path.join(d, f"{idx + 1:02d}_{slug}_{tag}_{stamp}.png")


def run_automated(args, urls, proxy, write):
    from playwright.sync_api import sync_playwright
    with sync_playwright() as p:
        browser = p.firefox.launch(headless=not args.headed, proxy={"server": "http://" + args.proxy},
                                   firefox_user_prefs=FIREFOX_PREFS)
        version = f"firefox {browser.version} (playwright)"
        print(f"Browser: {version}, proxy {args.proxy}")
        for site, label, url in urls:
            for run in range(-args.warmup, args.runs):
                proxy.wait_idle(args.quiet, args.timeout)
                proxy.reset()
                ctx = new_context(browser, args)
                page = ctx.new_page()
                error = None
                timings = {}
                try:
                    page.goto(url, wait_until="load", timeout=args.timeout * 1000)
                    page.wait_for_function(
                        "() => (performance.getEntriesByType('navigation')[0] || {}).loadEventEnd > 0",
                        timeout=args.timeout * 1000)
                    timings = page.evaluate(TIMING_JS)
                except Exception as e:  # keep going; the record says what failed
                    error = str(e).splitlines()[0]
                stats = proxy.wait_idle(args.quiet, args.timeout)
                # Everything the proxy served with content counts as delivered.
                rm = render_metrics(page, [r["url"] for r in stats.get("log", []) if r["resp_bytes"] > 0])
                # Screenshot only after the counters are read, so it can't
                # change the timings or bytes of this run.
                shot = None
                if error is None and want_screenshot(args, run):
                    shot = screenshot_path(args, URLS.index((site, label, url)) if (site, label, url) in URLS
                                           else urls.index((site, label, url)), site, url, run)
                    try:
                        page.screenshot(path=shot, full_page=True, timeout=args.timeout * 1000)
                    except Exception as e:
                        print(f"  warning: screenshot failed: {str(e).splitlines()[0]}")
                        shot = None
                ctx.close()
                write(site, label, url, run, version, timings, stats, error, screenshot=shot, extra=rm)
        browser.close()


def run_manual(args, urls, proxy, write):
    print("Manual mode.  Use a browser whose HTTP proxy is %s (README 'Browser setup'),\n"
          "a fresh private window for each load (or DevTools > Network > Disable cache),\n"
          "and type the URLs exactly as shown (http://).  After each page has loaded, run\n"
          "this in the DevTools console; it copies one line to the clipboard:\n\n  %s\n"
          % (args.proxy, CONSOLE_SNIPPET))
    version = input("Browser and version (for the record, e.g. 'Firefox 133'): ").strip() or "manual"
    for site, label, url in urls:
        for run in range(-args.warmup, args.runs):
            proxy.wait_idle(args.quiet, args.timeout)
            proxy.reset()
            tag = "warm-up" if run < 0 else f"run {run + 1}/{args.runs}"
            line = input(f"\n[{tag}] Load {url}\n  then paste the copied line (Enter = no timings): ").strip()
            timings, error = {}, None
            if line:
                try:
                    timings = json.loads(line)
                except json.JSONDecodeError as e:
                    error = f"could not parse pasted timings: {e}"
            stats = proxy.wait_idle(args.quiet, args.timeout)
            write(site, label, url, run, version, timings, stats, error)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--system", required=True, choices=["private", "baseline"],
                   help="which proxy is running (recorded with each run)")
    p.add_argument("--site", choices=["webmd", "mitnews", "all"], default="all",
                   help="which URLs (default: all six; the private deployment serves one site at a time)")
    p.add_argument("--url", action="append", metavar="URL",
                   help="measure this URL instead (repeatable); recorded with site 'custom'")
    p.add_argument("--runs", type=int, default=5, help="measured loads per URL (default: %(default)s)")
    p.add_argument("--warmup", type=int, default=1,
                   help="extra loads per URL first, recorded but marked warmup (default: %(default)s)")
    p.add_argument("--manual", action="store_true", help="you load the pages in your own browser")
    p.add_argument("--headed", action="store_true", help="automated mode: show the browser window")
    p.add_argument("--proxy", default="127.0.0.1:8888", help="proxy address (default: %(default)s)")
    p.add_argument("--stats", default="127.0.0.1:8889", help="proxy stats address (default: %(default)s)")
    p.add_argument("--quiet", type=float, default=1.0,
                   help="seconds the proxy must stay idle before a run starts/ends (default: %(default)s)")
    p.add_argument("--timeout", type=float, default=180, help="per-page timeout, s (default: %(default)s)")
    p.add_argument("--screenshots", choices=["last", "all", "none"], default="last",
                   help="automated mode: save a full-page PNG of each URL's last measured run "
                        "(default), of every run, or none")
    p.add_argument("--screenshot-dir", default=os.path.join(REPRO_OUT_DIR, "pageload", "screenshots"),
                   help="screenshots go to <dir>/<system>/ (default: %(default)s)")
    p.add_argument("--proxy-cmd",
                   help="private, automated: command that starts the proxy; it is restarted before every "
                        "load, e.g. \"go run ../cmd/proxy -rounds 17 -max-batches 1 -servers "
                        "../scripts/config/pageload_servers_private.json\" (a prebuilt binary starts faster)")
    p.add_argument("--proxy-log", default=os.path.join(REPRO_OUT_DIR, "pageload", "proxy_private.log"),
                   help="where the restarted proxy's output goes (default: %(default)s)")
    p.add_argument("--lightweb-urls",
                   help="URL list of what lightweb has (default: repro_out/pageload/lightweb_urls_<site>.json.gz)")
    p.add_argument("--out", help="JSON-lines file to append to (default: repro_out/pageload/<system>.jsonl)")
    args = p.parse_args()

    known = {u[2]: u for u in URLS}
    urls = ([known.get(u, ("custom", "Page", u)) for u in args.url] if args.url else
            [u for u in URLS if args.site in ("all", u[0])])
    out = args.out or os.path.join(REPRO_OUT_DIR, "pageload", f"{args.system}.jsonl")
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    proxy = Proxy(args.stats)
    private_auto = args.system == "private" and not args.manual
    if private_auto:
        if not args.proxy_cmd:
            sys.exit("error: --system private needs --proxy-cmd (the proxy is restarted before every load)")
        if args.site == "all" and not args.url:
            sys.exit("error: the private deployment serves one site at a time; pass --site webmd or mitnews")
        try:
            proxy.stats()
            sys.exit(f"error: something is already serving http://{args.stats}/stats; stop that proxy, "
                     "this script starts its own")
        except OSError:
            pass
        print(f"{len(urls)} URL(s) x ({args.warmup} warm-up + {args.runs}) loads -> {out}")
    try:
        mode = "private" if private_auto else proxy.stats()["mode"]
    except OSError as e:
        sys.exit(f"error: no proxy stats endpoint at http://{args.stats}/stats ({e}); start the proxy first")
    if mode != args.system:
        sys.exit(f"error: the proxy at {args.stats} is the {mode} proxy, not {args.system}")
    if not private_auto:
        print(f"{len(urls)} URL(s) x ({args.warmup} warm-up + {args.runs}) loads -> {out}")

    def write(site, label, url, run, version, timings, stats, error, screenshot=None, extra=None):
        rec = {"system": args.system, "site": site, "label": label, "url": url,
               "run": run, "warmup": run < 0, "mode": "manual" if args.manual else "automated",
               "browser": version,
               "first_render_s": ms_to_s(timings.get("first_render_ms")),
               "page_load_s": ms_to_s(timings.get("page_load_ms")),
               "dom_content_loaded_s": ms_to_s(timings.get("dom_content_loaded_ms")),
               "dom_interactive_s": ms_to_s(timings.get("dom_interactive_ms")),
               "resources": timings.get("resources"), "html_chars": timings.get("html_chars"),
               "stats": summarize(stats), "error": error, "screenshot": screenshot,
               "time": datetime.datetime.now().isoformat(timespec="seconds")}
        rec.update(extra or {})
        with open(out, "a") as f:
            f.write(json.dumps(rec) + "\n")
        tag = "warm-up" if run < 0 else f"run {run + 1}"
        print(f"{url} [{tag}]: " + (f"ERROR {error}" if error else describe(rec)))
        if screenshot:
            print(f"  screenshot: {screenshot}")
        if extra and "last_render_s" in extra:
            f = lambda x: "n/a" if x is None else f"{x:.3f} s"
            print(f"  last render {f(extra['last_render_s'])} ({extra['last_render_url']}), in first viewport "
                  f"{f(extra['last_render_viewport_s'])}")
            if extra.get("frame_gap_max_ms") and extra["frame_gap_max_ms"] > 200:
                print(f"  note: the longest gap between animation frames was {extra['frame_gap_max_ms']:.0f} ms "
                      "(render times are only as precise as the frames)")
        if extra and "lightweb_delivered" in extra:
            print(f"  lightweb: {extra['lightweb_delivered']} delivered (last in round "
                  f"{extra['last_delivery_round']}), {extra['lightweb_not_delivered']} not delivered "
                  f"within the batch, {extra['not_in_lightweb']} not in lightweb")
        check(rec, args.system)

    (run_manual if args.manual else run_private if private_auto else run_automated)(args, urls, proxy, write)
    print(f"Appended to {out}")


if __name__ == "__main__":
    main()
