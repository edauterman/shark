"""Step 2: the page-template cost table (tab:templates).

    python3 repro_collect.py           # first, once (or --get-only etc.; then pass --data-dir)
    python3 repro_table_templates.py   # -> repro_out/templates-table.tex (also printed)

A deployment has --metadata-clusters (default 3) metadata block stores (1 KB
blocks, 8745 GB) and --data-clusters (default 5) data block stores (32 KB
blocks, 50 TB), each a 3-machine cluster.  A page load makes R rounds, one
request to every cluster per round, so a template with R rounds makes
3R metadata and 5R data block requests.  Default templates: Small R = 1,
Medium R = 17, Large R = 30 (3/5, 51/85, 90/150 requests).

Per request, from the data directory (the same numbers as tab:block's columns):
  offline time   Refresh time / m        online time   median Get time
  offline comm   n*l / m                 online comm   leader + follower bytes per query
Then, for a template:
  Max page weight      data requests x 32 KB
  Server time          sum over requests of (time x 3 machines), in machine-seconds
  Server compute cost  total machine-seconds x --price-per-hour / 3600 (i3en.24xlarge, $10.848)
  Server-server comm   sum over requests
  Client upload        requests x 208 B (two encrypted address shares)
  Client download      requests x two encrypted, gob-encoded reply shares: 2,425 B per
                       1 KB block and 73,820 B per 32 KB block (gob writes random uint64
                       shares in up to 9 bytes, so ~9/8 of the block)
The client sizes were measured 2026-12-12 with cmd/clientbytes, which runs the
real client and reply encodings; --measure-client re-measures them with the
local Go.  Sizes use binary units (1 KB = 2^10 B, 1 MB = 2^20 B, 1 GB = 2^30 B).
"""

import os
import re
import subprocess
import sys

from repro_common import REPO_DIR, TABLE_COLUMNS, generator_arg_parser, require_dats
from repro_table_block import column_values

KB, MB, GB = 1 << 10, 1 << 20, 1 << 30
MACHINES_PER_CLUSTER = 3
# (label, entry bytes, data GB) for the metadata and data stores, as in tab:block.
STORES = {label: (eb, gb) for label, eb, gb in TABLE_COLUMNS}
META_EB, DATA_EB = STORES["Metadata"][0], STORES["Data"][0]
# Client bytes per request, measured with cmd/clientbytes (200 samples each).
CLIENT_UPLOAD_B = {META_EB: 208.0, DATA_EB: 208.0}
CLIENT_DOWNLOAD_B = {META_EB: 2425.1, DATA_EB: 73819.9}


def measure_client_bytes():
    out = subprocess.run(["go", "run", "./cmd/clientbytes", f"-entrybytes={META_EB},{DATA_EB}"],
                         cwd=REPO_DIR, check=True, capture_output=True, text=True).stdout
    print(out.strip())
    up, down = {}, {}
    for eb, u, d in re.findall(r"entrybytes=(\d+) upload=([\d.]+) download=([\d.]+)", out):
        up[int(eb)], down[int(eb)] = float(u), float(d)
    if set(up) != {META_EB, DATA_EB}:
        sys.exit("error: could not parse cmd/clientbytes output")
    return up, down


def template_values(name, rounds, args, per, up, down):
    reqs = {META_EB: rounds * args.metadata_clusters, DATA_EB: rounds * args.data_clusters}
    t = lambda key: sum(reqs[eb] * per[eb][key] for eb in reqs)
    off_ms, on_ms = t("off_s") * MACHINES_PER_CLUSTER, t("on_s") * MACHINES_PER_CLUSTER
    price_s = args.price_per_hour / 3600
    return dict(
        name=name, rounds=rounds, meta_reqs=reqs[META_EB], data_reqs=reqs[DATA_EB],
        page_b=reqs[DATA_EB] * DATA_EB,
        upload_b=sum(reqs[eb] * up[eb] for eb in reqs),
        download_b=sum(reqs[eb] * down[eb] for eb in reqs),
        off_ms=off_ms, on_ms=on_ms,
        cost=(off_ms + on_ms) * price_s, off_cost=off_ms * price_s, on_cost=on_ms * price_s,
        off_b=t("off_b"), on_b=t("on_b"),
    )


# --- formatting, matching the published table's style ---

def f_size(b, mb_digits=2):
    return f"{b / KB:.0f} KB" if b < MB else f"{b / MB:.{mb_digits}f} MB"

def f_kb1(b):
    return f"{b / KB:.1f} KB"

def f_mb1(b):
    return f"{b / KB:.0f} KB" if b < MB else f"{b / MB:.1f} MB"

def f_comm(b):
    return f"{b / MB:.2f} MB" if b < GB else f"{b / GB:.2f} GB"


TEMPLATE = r"""\begin{table}[t!]
    \centering
    {\footnotesize
    \begin{tabular}{lrrrr}
    \toprule
    & %(names)s \\
    \midrule
    Max page weight & %(page)s \\
    Metadata block reqs & %(meta)s \\
    Data block reqs & %(data)s \\
    %%Max page-load time & 1.88 s & 26.83 s & 46.15 s \\ <-- commenting out because here stash is only half-full, doesn't really represent max page-load time
    Client upload & %(upload)s \\
    Client download & %(download)s \\
    Server compute cost & %(cost)s \\
      \rlap{Server time (machine-seconds)} & &  \\
~-- \emph{Offline} & %(off_ms)s \\
~-- \emph{Online} & %(on_ms)s \\
%%    \rlap{Server compute cost (AWS \$)} & & & & \\
%%~~-- \emph{Offline} & %(off_cost)s \\
%%~~-- \emph{Online}    & %(on_cost)s \\
\rlap{Server-server communication} & &   \\
~-- \emph{Offline} & %(off_b)s \\
~-- \emph{Online} & %(on_b)s \\
    \bottomrule
    \end{tabular}
    }
    \label{tab:templates}
\end{table}
"""


def render(rows, args):
    def row(fmt, key):
        return " & ".join(fmt(r[key]) for r in rows)
    return TEMPLATE % dict(
        names=" & ".join(r["name"] for r in rows),
        page=row(f_size, "page_b"),
        meta=row(str, "meta_reqs"),
        data=row(str, "data_reqs"),
        upload=row(f_kb1, "upload_b"),
        download=row(f_mb1, "download_b"),
        cost=row(lambda x: f"\\${x:.3f}", "cost"),
        off_ms=row(lambda x: f"{x:.2f}", "off_ms"),
        on_ms=row(lambda x: f"{x:.2f}", "on_ms"),
        off_cost=row(lambda x: f"\\${x:.3f}", "off_cost"),
        on_cost=row(lambda x: f"\\${x:.3f}", "on_cost"),
        off_b=row(f_comm, "off_b"),
        on_b=row(f_comm, "on_b"),
    )


def main():
    p = generator_arg_parser(__doc__.splitlines()[0], "templates-table.tex")
    p.add_argument("--metadata-clusters", type=int, default=3, metavar="N",
                   help="metadata block-store clusters, one request each per round (default: %(default)s)")
    p.add_argument("--data-clusters", type=int, default=5, metavar="N",
                   help="data block-store clusters, one request each per round (default: %(default)s)")
    p.add_argument("--templates", nargs="+", default=["Small=1", "Medium=17", "Large=30"],
                   metavar="NAME=ROUNDS", help="template names and rounds (default: %(default)s)")
    p.add_argument("--price-per-hour", type=float, default=10.848,
                   help="on-demand $/hour per machine (default: %(default)s, i3en.24xlarge)")
    p.add_argument("--measure-client", action="store_true",
                   help="re-measure client upload/download per request with cmd/clientbytes (~5 s)")
    args = p.parse_args()
    templates = []
    for t in args.templates:
        name, _, r = t.partition("=")
        if not r.isdigit() or int(r) <= 0:
            p.error(f"bad template {t!r}; use NAME=ROUNDS")
        templates.append((name, int(r)))
    require_dats(args.data_dir, [META_EB, DATA_EB])
    out = os.path.abspath(args.out)

    up, down = measure_client_bytes() if args.measure_client else (CLIENT_UPLOAD_B, CLIENT_DOWNLOAD_B)
    os.chdir(args.data_dir)  # parse.py's getters read the .dat files from the cwd
    per = {eb: column_values(eb, gb) for eb, gb in STORES.values()}
    rows = [template_values(name, r, args, per, up, down) for name, r in templates]
    tex = render(rows, args)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        f.write(tex)
    print(tex)
    for label, (eb, gb) in STORES.items():
        c = per[eb]
        print(f"per {label} request: offline {c['off_s'] * 1e3:.1f} ms, online {c['on_s'] * 1e3:.1f} ms, "
              f"offline comm {c['off_b'] / MB:.2f} MB, online comm {c['on_b'] / KB:.1f} KB; "
              f"client up {up[eb]:.0f} B, down {down[eb]:.0f} B")
    print("Wrote", out)


if __name__ == "__main__":
    main()
