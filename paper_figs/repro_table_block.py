"""Step 2: the oblivious block store cost table (tab:block).

    python3 repro_collect.py      # first, once
    python3 repro_table_block.py  # -> repro_out/block-table.tex (also printed)

Columns: Data = 32 KB entries, 50 TB; Metadata = 1 KB entries, 8745 GB.

Where each cell comes from:
  stash m             stash entries of the measured stash run (10*sqrt(n), truncated to whole MB)
  Refresh time        "Setup time" of the full-size setup run
  Get offline time    Refresh time / m
  Get online time     median Get time (middle 100 queries) of the stash run
  Refresh comm        n*l
  Get offline comm    n*l / m
  Get online comm     leader "Bytes sent per query" + follower bytes (parse.py)
  Client comm         2(l + log n), analytical
Sizes use binary units (1 MB = 2^20 B, 1 TB = 2^40 B), like the figures.
"""

import math
import os
import sys

from repro_common import TABLE_COLUMNS, generator_arg_parser, require_dats, stash_mb_for
from parse import (get_online_comm_by_stash_mb, get_online_time_by_stash_mb,
                   get_setup_comm_by_data_gb, get_setup_time_by_data_gb)

MB = 1 << 20
TB = 1 << 40


def column_values(eb, data_gb):
    """Raw numbers for one column (seconds and bytes).  Reads the .dat files in the cwd."""
    n = data_gb * (1 << 30) // eb
    stash_mb = stash_mb_for(data_gb, eb)
    m = stash_mb * MB // eb
    refresh_s = get_setup_time_by_data_gb(eb, data_gb)
    online_s = get_online_time_by_stash_mb(eb, stash_mb)
    online_b = get_online_comm_by_stash_mb(eb, stash_mb)
    if None in (refresh_s, online_s, online_b):
        sys.exit(f"error: missing {eb}-byte runs for {data_gb} GB (stash {stash_mb} MB) in the "
                 "data directory; run repro_collect.py (without --only figures)")
    data_b = n * eb
    return dict(
        eb=eb, n=n, m=m, data_b=data_b,
        refresh_s=refresh_s,
        refresh_measured_b=get_setup_comm_by_data_gb(eb, data_gb),
        off_s=refresh_s / m, on_s=online_s, get_s=refresh_s / m + online_s,
        off_b=data_b / m, on_b=online_b, get_b=data_b / m + online_b,
        client_b=2 * (eb + math.ceil(math.log2(n)) / 8),
    )


# --- formatting, matching the published table's style ---

def f_bytes_entry(b):
    return f"{b // 1024} KB" if b >= 1024 else f"{b} B"

def f_count_b(x):
    return f"{x / 1e9:.2f} B"

def f_tb(b):
    return f"{b / TB:.1f}".rstrip("0").rstrip(".") + " TB"

def f_hms(s):
    s = int(s)
    return f"{s // 3600}h {s % 3600 // 60}m {s % 60}s"

def f_ms(s):
    return f"{s * 1000:.1f} ms"

def f_mb_or_kb(b):
    return f"{b / MB:.1f} MB" if b >= MB / 2 else f"{b / 1024:.0f} KB"

def f_kb(b):
    return f"{b / 1024:.0f} KB"


TEMPLATE = r"""\begin{table}[t]
\centering
{\footnotesize
\centering
\begin{tabular}{ll rrr}
\toprule
& & \textbf{Analytical} & \multicolumn{2}{c}{\textbf{Concrete}} \\
& & & \multicolumn{1}{c}{\emph{Data}} & \multicolumn{1}{c}{\emph{Metadata}} \\
\midrule
    & Entry size & $\ell$ & %(entry)s \\
    & Entries & $n$ & %(entries)s \\ %% %(entries_exact)s \\
    & Data size & $n \ell$ & %(data)s \\
    & Stash size & $m$ & %(stash)s \\
\midrule
  \multirow{4}{*}{\rott{\textbf{Time}}} &\rlap{Offline (\texttt{Refresh})} & $n \ell / B_\mathsf{copy}$ & %(refresh)s \\
& \rlap{Per query (\texttt{Get})}& & %(get)s \\
    %%& & $ 16t + 2 m \ell / B_\mathsf{mem}$ & \\
& ~~-- \emph{Offline} & $(n\ell/B_\mathsf{copy})/m$ & %(off)s \\
& ~~-- \emph{Online} & $16t + 2 m \ell / B_\mathsf{mem}$ & %(on)s \\
\midrule
\multirow{5}{*}{\rott{\centering \textbf{Comm.}}}
&\rlap{Server, offline (\texttt{Refresh})}& $n\ell$ & %(refresh_b)s \\
    & Server, \rlap{per query (\texttt{Get})} & & %(get_b)s \\
& ~~-- \emph{Offline}~~~~~~~~~~ & $n\ell/m$ & %(off_b)s \\
& ~~-- \emph{Online} & \llap{$84\lambda + 27\ell + \log( \lambda^{3\lambda}\ell^2 )$}  & %(on_b)s \\
     %%& & $n \ell / m$ & \\
     & \rlap{Client, per query (\texttt{Get})}& $2(\ell+\log n)$ & %(client_b)s\\
\bottomrule
\end{tabular}
}
\label{tab:block}
\end{table}
"""


def render(cols):
    def row(fmt, key):
        return " & ".join(fmt(c[key]) for c in cols)
    return TEMPLATE % dict(
        entry=row(f_bytes_entry, "eb"),
        entries=row(f_count_b, "n"),
        entries_exact=" & ".join(str(c["n"]) for c in cols),
        data=row(f_tb, "data_b"),
        stash=row(lambda x: f"{x:,}", "m"),
        refresh=row(f_hms, "refresh_s"),
        get=row(f_ms, "get_s"),
        off=row(f_ms, "off_s"),
        on=row(f_ms, "on_s"),
        refresh_b=row(f_tb, "data_b"),
        get_b=row(f_mb_or_kb, "get_b"),
        off_b=row(f_mb_or_kb, "off_b"),
        on_b=row(f_mb_or_kb, "on_b"),
        client_b=row(f_kb, "client_b"),
    )


def main():
    args = generator_arg_parser(__doc__.splitlines()[0], "block-table.tex").parse_args()
    require_dats(args.data_dir, sorted({eb for _, eb, _ in TABLE_COLUMNS}))
    out = os.path.abspath(args.out)

    os.chdir(args.data_dir)  # parse.py's getters read the .dat files from the cwd
    cols = [column_values(eb, data_gb) for _, eb, data_gb in TABLE_COLUMNS]
    tex = render(cols)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        f.write(tex)
    print(tex)
    for (label, _, _), c in zip(TABLE_COLUMNS, cols):
        print(f"[{label}] measured Refresh bytes: {c['refresh_measured_b'] / TB:.2f} TB "
              f"(n*l = {c['data_b'] / TB:.2f} TB); Get online bytes: {c['on_b']:,}")
    print("Wrote", out)


if __name__ == "__main__":
    main()
