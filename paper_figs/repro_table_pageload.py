#!/usr/bin/env python3
"""Generate tab:pageload from the browser measurements.

Input: the JSONL records that repro_pageload_measure.py appends, one file per
system (by default repro_out/pageload/baseline.jsonl and private.jsonl).
Warm-up runs and runs with an error or without a page-load time are left out.
Each cell is the median over the remaining runs of that system and URL:

  Up / Down     client <-> proxy bytes the proxy counted while the page loaded
                (for the private system that is the 208-byte encrypted queries
                and the encrypted replies; for the baseline the requested paths
                and the compressed files).
  Goodput       private only: useful / total metadata (data) block queries.
                The proxy always sends rounds x 3 metadata and rounds x 5 data
                queries per page (the "medium" template has 17 rounds).
  First render  first-contentful-paint, in seconds from navigation start.
  Page load     --page-load picks the definition (seconds from navigation start):
                  last-render (default): the browser's first animation frame
                    after it finished with the last resource the proxy
                    delivered (for the private system, only resources
                    lightweb has); see repro_pageload_render.py.  Requests
                    the page did not make itself (the favicon) are left out.
                  last-render-viewport: the same, but leaves out images
                    outside the first viewport.
                  load-event: loadEventEnd.  For webmd under the private
                    system it waits for requests lightweb can't answer
                    (absent resources get an empty reply at the batch's end).
                  last-delivery: private only, the end of the round that
                    delivered the last lightweb resource (baseline: load event).
                Runs recorded before a field existed are left out (with a note).

The ratios of private over baseline (page-load time and client download),
computed from the same medians, are printed as a note; the table has no caption.

Usage:
  python3 repro_table_pageload.py [--baseline FILE] [--private FILE]
      [--out repro_out/pageload/pageload-table.tex] [--redact] [--last N]
      [--page-load last-render|last-render-viewport|load-event|last-delivery]
"""
import argparse
import json
import os
import statistics
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from repro_pageload_measure import URLS  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_DIR = os.path.join(HERE, "repro_out", "pageload")


def load(path, last):
    """Return {url: [record, ...]} of the usable measurement runs in path."""
    by_url = {}
    if not path or not os.path.exists(path):
        return by_url
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            if r.get("warmup") or r.get("error") or r.get("page_load_s") is None:
                continue
            by_url.setdefault(r["url"], []).append(r)
    if last:
        by_url = {u: rs[-last:] for u, rs in by_url.items()}
    return by_url


PAGE_LOAD = {  # --page-load: (baseline field, private field)
    "last-render": ("last_render_s", "last_render_s"),
    "last-render-viewport": ("last_render_viewport_s", "last_render_viewport_s"),
    "load-event": ("page_load_s", "browser_load_event_s"),
    "last-delivery": ("page_load_s", "page_load_s"),
}


def pick_page_load(by_url, field):
    """Sets r["pl"] = r[field]; drops (and counts) runs without the field."""
    out, dropped = {}, 0
    for u, rs in by_url.items():
        keep = [dict(r, pl=r[field]) for r in rs if r.get(field) is not None]
        dropped += len(rs) - len(keep)
        if keep:
            out[u] = keep
    return out, dropped


def med(xs):
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else None


def summarize(runs):
    if not runs:
        return None
    s = {
        "n": len(runs),
        "up_kb": med([r["stats"]["bytes_up"] / 1024 for r in runs]),
        "down_kb": med([r["stats"]["bytes_down"] / 1024 for r in runs]),
        "first_render_s": med([r.get("first_render_s") for r in runs]),
        "page_load_s": med([r["pl"] for r in runs]),
        "no_fcp": sum(r.get("first_render_s") is None for r in runs),
    }
    for kind in ("metadata", "data"):
        g = [r["stats"]["useful_%s_queries" % kind] / r["stats"]["%s_queries" % kind]
             for r in runs if r["stats"].get("%s_queries" % kind)]
        s[kind + "_goodput"] = med(g)
    s["batches"] = sorted({r["stats"].get("batches", 0) for r in runs})
    s["not_delivered"] = med([r.get("lightweb_not_delivered") for r in runs])
    s["not_in_lightweb"] = med([r.get("not_in_lightweb") for r in runs])
    return s


def display_url(url, redact):
    u = url.split("://", 1)[-1]
    if u.endswith("/"):
        u = u[:-1]
    if redact and u.startswith("news.mit.edu"):
        u = "news.<university>.edu" + ("/<redacted-for-blind-review>" if "/" in u else "")
    return u


def fmt_kb(x):
    return "--" if x is None else "%d" % round(x)


def fmt_s(x):
    return "--" if x is None else "%.3f s" % x


def fmt_pct(x):
    return "" if x is None else "%.1f\\%%" % (100 * x)


def ratio_range(pairs):
    rs = [p / b for p, b in pairs if p is not None and b]
    if not rs:
        return None
    lo, hi = min(rs), max(rs)
    return "%d" % round(lo) if round(lo) == round(hi) else "%d--%d" % (round(lo), round(hi))


def build(base, priv, redact):
    rows, load_pairs, down_pairs, notes = [], [], [], []
    for i, (site, label, url) in enumerate(URLS):
        b, p = summarize(base.get(url)), summarize(priv.get(url))
        u = display_url(url, redact)
        # Full-width row that wraps long URLs at "/" and "-" instead of
        # running past the table (the news.mit.edu article URLs are ~80 chars).
        title = "\\emph{%s} ({\\def\\UrlBreaks{\\do\\/\\do-}\\url{%s}})" % (label, u)
        if i:
            rows.append("         \\midrule")
        rows.append("        \\multicolumn{7}{@{}p{\\columnwidth}@{}}{\\raggedright %s} \\\\" % title)
        if b:
            rows.append("         No privacy & %s & %s & & & %s & %s \\\\" % (
                fmt_kb(b["up_kb"]), fmt_kb(b["down_kb"]),
                fmt_s(b["first_render_s"]), fmt_s(b["page_load_s"])))
        else:
            rows.append("         No privacy & -- & -- & & & -- & -- \\\\")
        if p:
            rows.append("         \\sys & %s & %s & %s & %s & %s & %s \\\\" % (
                fmt_kb(p["up_kb"]), fmt_kb(p["down_kb"]),
                fmt_pct(p["metadata_goodput"]), fmt_pct(p["data_goodput"]),
                fmt_s(p["first_render_s"]), fmt_s(p["page_load_s"])))
        else:
            rows.append("         \\sys & -- & -- & & & -- & -- \\\\")
        if b and p:
            load_pairs.append((p["page_load_s"], b["page_load_s"]))
            down_pairs.append((p["down_kb"], b["down_kb"]))
        for name, s in (("baseline", b), ("private", p)):
            if s is None:
                notes.append("%s: no usable runs for %s" % (name, url))
                continue
            if s["no_fcp"]:
                notes.append("%s: %d/%d runs of %s had no first-contentful-paint" % (
                    name, s["no_fcp"], s["n"], url))
            if name == "private" and s["not_delivered"]:
                notes.append("private: %s: median %g request(s) for resources lightweb has were not "
                             "delivered within the batch (page load counts only what was delivered)" % (
                                 url, s["not_delivered"]))
            if name == "private" and s["not_in_lightweb"]:
                notes.append("private: %s: median %g request(s) for resources not in lightweb" % (
                    url, s["not_in_lightweb"]))
            if name == "private" and s["batches"] != [1]:
                notes.append("private: %s had runs with %s browsing batches (expected 1)" % (
                    url, s["batches"]))
    lr, dr = ratio_range(load_pairs), ratio_range(down_pairs)
    notes.append("private / baseline: page-load time %sx, client download %sx" % (lr or "?", dr or "?"))
    tex = r"""\begin{table}[t!]
\centering
{\footnotesize
    \begin{tabular}{lrrrrrr}
        \toprule
& \multicolumn{2}{c}{\clap{Client comm. (KB)}} & \multicolumn{2}{c}{\clap{Goodput}} & \multicolumn{2}{c}{Latency} \\
& Up & Down & \clap{Metadata}& Data & \multicolumn{1}{c}{\clap{First render}} & \multicolumn{1}{c}{\clap{Page load}} \\
       \toprule
%s
       \bottomrule
    \end{tabular}
\label{tab:pageload}
    }
\end{table}
""" % "\n".join(rows)
    return tex, notes


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--baseline", default=os.path.join(DEFAULT_DIR, "baseline.jsonl"))
    ap.add_argument("--private", default=os.path.join(DEFAULT_DIR, "private.jsonl"))
    ap.add_argument("--out", default=os.path.join(DEFAULT_DIR, "pageload-table.tex"))
    ap.add_argument("--redact", action="store_true",
                    help="show news.mit.edu as news.<university>.edu (blind review), as in the submitted paper")
    ap.add_argument("--last", type=int, default=0,
                    help="use only the last N usable runs per URL (default: all)")
    ap.add_argument("--page-load", choices=list(PAGE_LOAD), default="last-render",
                    help="which page-load definition to report (default: %(default)s; see above)")
    args = ap.parse_args()

    base, priv = load(args.baseline, args.last), load(args.private, args.last)
    bf, pf = PAGE_LOAD[args.page_load]
    base, bd = pick_page_load(base, bf)
    priv, pd = pick_page_load(priv, pf)
    for name, n, field in (("baseline", bd, bf), ("private", pd, pf)):
        if n:
            print("note: %s: %d run(s) have no %s (recorded before it existed?) and are left out" % (
                name, n, field), file=sys.stderr)
    if not base and not priv:
        sys.exit("no usable runs in %s or %s" % (args.baseline, args.private))
    tex, notes = build(base, priv, args.redact)
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w") as f:
        f.write(tex)
    print(tex)
    for n in notes:
        print("note: " + n, file=sys.stderr)
    print("Wrote " + args.out, file=sys.stderr)


if __name__ == "__main__":
    main()
