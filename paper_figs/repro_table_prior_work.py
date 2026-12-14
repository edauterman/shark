"""Step 2: the comparison with prior work (fig:prior-work: tab:linearscan + preprocessing PIR).

    python3 repro_collect.py            # first, once (or --get-only etc.; then pass --data-dir)
    python3 repro_table_prior_work.py   # -> repro_out/prior-work-table.tex (also printed)

50 TB of 32 KB blocks: n = 1,677,721,600 blocks, stash m = 10*sqrt(n) = 409,600
(truncated to whole MB, as in the runs).  Where each estimate comes from:

  PIR (RAM) CPU     data size / memory bandwidth (--mem-mbps, default 17,971 MBps,
                    measured on i3en.24xlarge); analytical, as in Figure 9 (right)
  PIR (SSD) CPU     data size / SSD bandwidth (--ssd-mbps, default 1,834 MBps); analytical
  Shark CPU         MEASURED: (Refresh time / m + median Get time) x 3 machines x 96
                    cores, from the data directory -- the same number as the 50 TB point
                    of the core-seconds figures and the table's Get time x 288
  PIR RAM / SSD     the whole database (n*l) in RAM or on SSD; O(1) RAM for PIR (SSD)
  Shark RAM         Refresh permutation (8 bytes x (n+m), a []uint64 on the leader)
                    + each of the 3 servers' 2 replicated shares of the stash (2*m*l each)
                    + each follower's tag-to-index map (oram.Follower.addrMap, a Go
                      map[uint64]int over all n+m locations): --addrmap-bytes-per-entry,
                      default 27.46 B, measured with cmd/mapmem under Go 1.23.5 (the
                      experiments' version) at (n+m)/2^k entries for k = 6..9 (stable to
                      0.2%%); --measure-addrmap re-measures it with the local Go
  Shark SSD         2 copies of the padded database, 2*(n+m)*l (leader DB + follower 2's
                    shuffled copy)
  Ren et al. client --rms24-client-gb (default 160 GB): taken from the paper, not computed;
  storage           sqrt(n)*lambda*l with lambda = 80 alone gives 100 GiB, so the paper's
                    figure includes constants from RMS24 that aren't modeled here

Only the Shark CPU cell depends on the measurements; the rest follows from n, l, m
and the bandwidth constants.  Sizes use binary units (1 TB = 2^40 B), like the
other outputs.
"""

import math
import os
import re
import subprocess
import sys

from repro_common import REPO_DIR, generator_arg_parser, require_dats, stash_mb_for
from repro_table_block import column_values

KB, MB, GB, TB = 1 << 10, 1 << 20, 1 << 30, 1 << 40
ENTRY_BYTES = 32 * KB
DATA_GB = 50 * 1024
SERVERS, CORES_PER_SERVER = 3, 96  # i3en.24xlarge
FOLLOWERS = 2  # each keeps an addrMap
# Heap bytes per addrMap entry, measured 2026-12-12 with cmd/mapmem (Go 1.23.5,
# as on the instances): 27.41-27.47 B at 3.3M-26M entries = (n+m)/2^k, k = 6..9.
ADDRMAP_BYTES_PER_ENTRY = 27.46


def measure_addrmap_bytes_per_entry(entries):
    """Run cmd/mapmem at entries/2^7 with the local Go toolchain."""
    out = subprocess.run(["go", "run", "./cmd/mapmem", f"-entries={entries}", "-scale=7"],
                         cwd=REPO_DIR, check=True, capture_output=True, text=True).stdout
    print(out.strip())
    m = re.search(r"bytes_per_entry=([\d.]+)", out)
    if not m:
        sys.exit("error: could not parse cmd/mapmem output")
    return float(m.group(1))


def values(args):
    c = column_values(ENTRY_BYTES, DATA_GB)  # reads the .dat files in the cwd
    n, m, l = c["n"], c["m"], ENTRY_BYTES
    data_mb = n * l / MB
    per_entry = (measure_addrmap_bytes_per_entry(n + m) if args.measure_addrmap
                 else args.addrmap_bytes_per_entry)
    addrmap_b = FOLLOWERS * per_entry * (n + m)
    return dict(
        n=n, m=m, data_b=n * l,
        pir_ram_cpu=data_mb / args.mem_mbps,
        pir_ssd_cpu=data_mb / args.ssd_mbps,
        shark_cpu=c["get_s"] * SERVERS * CORES_PER_SERVER,
        shark_get_s=c["get_s"],
        shark_perm_b=8 * (n + m),
        shark_stash_b=SERVERS * 2 * m * l,
        addrmap_per_entry=per_entry,
        shark_addrmap_b=addrmap_b,
        shark_ram_b=8 * (n + m) + SERVERS * 2 * m * l + addrmap_b,
        shark_ssd_b=2 * (n + m) * l,
        rms24_gb=args.rms24_client_gb,
        rms24_formula_gib=math.sqrt(n) * 80 * l / GB,
    )


def f_int(x):
    return f"{round(x):,}"


def f_tb(b):
    t = b / TB
    return f"{t:.2f}" if t < 1 else f"{t:.0f}"


TEMPLATE = r"""\begin{figure*}[t!]
\begin{minipage}[t]{0.61\textwidth}
    \centering
    {\footnotesize
    \begin{tabular}[t]{lrrrrrr}
    \multicolumn{7}{l}{\emph{Comparison with linear-scan PIR}} \\
    \toprule
      &\multicolumn{3}{c}{-------- \emph{Asymptotic} --------}&\multicolumn{3}{c}{-------- \emph{Estimates} --------}\\
&\llap{Ops.} & RAM & SSD & CPU (core-s) & RAM (TB) & SSD (TB) \\
%%& &&& %%\scriptsize{\emph{Core-sec.}}&\scriptsize{\emph{GB}}&\scriptsize{\emph{TB}}\\
[-3pt]
    \midrule
\rlap{PIR (RAM)} & $n\ell$ & $n\ell$ & 0 & \llap{%(pir_ram_cpu)s} & %(data_tb)s & 0 \\
PIR (SSD) & $n\ell$ & $1$ & $n\ell$ & \llap{%(pir_ssd_cpu)s} & \llap{< 1} &  {%(data_tb)s} \\
\textbf{\sys} & $\sqrt{n}\ell$& $n + \sqrt{n}\ell$ & $n\ell$ & %(shark_cpu)s & %(shark_ram)s &  \llap{%(shark_ssd)s} \\
\midrule
\multicolumn{7}{l}{\emph{Total data size: %(data_tb)s TB}} \\
    \bottomrule
    \end{tabular}
    }
    \label{tab:linearscan}
\end{minipage}
\begin{minipage}[t]{0.38\textwidth}
    \centering
    {\footnotesize
    \begin{tabular}[t]{lrrrr}
    \multicolumn{4}{l}{\emph{Comparison with preprocessing PIR}} \\
    \toprule
    & & \multicolumn{2}{c}{Client storage} \\
& \llap{Ops.} &  \emph{Asymptotic} & \emph{Estimate (GB)} \\
[-3pt]
    \midrule
Ren et al.~\cite{RMS24} & $\sqrt{n}\ell$ & $\sqrt{n}\lambda\ell$ & %(rms24)s \\
\textbf{\sys} & $\sqrt{n}\ell$& 0 & 0 \\
    \bottomrule
    \end{tabular}
    }
\end{minipage}
\label{fig:prior-work}
\end{figure*}
"""


def render(v, args):
    return TEMPLATE % dict(
        pir_ram_cpu=f_int(v["pir_ram_cpu"]),
        pir_ssd_cpu=f_int(v["pir_ssd_cpu"]),
        shark_cpu=f_int(v["shark_cpu"]),
        data_tb=f_tb(v["data_b"]),
        shark_ram=f_tb(v["shark_ram_b"]),
        shark_ssd=f_tb(v["shark_ssd_b"]),
        rms24=f_int(v["rms24_gb"]),
    )


def main():
    p = generator_arg_parser(__doc__.splitlines()[0], "prior-work-table.tex")
    p.add_argument("--mem-mbps", type=float, default=17971,
                   help="memory bandwidth for the PIR (RAM) estimate, MB/s (default: %(default)s)")
    p.add_argument("--ssd-mbps", type=float, default=1834,
                   help="SSD bandwidth for the PIR (SSD) estimate, MB/s (default: %(default)s)")
    p.add_argument("--addrmap-bytes-per-entry", type=float, default=ADDRMAP_BYTES_PER_ENTRY,
                   help="heap bytes per entry of each follower's tag-to-index map (default: "
                        "%(default)s, measured with cmd/mapmem under Go 1.23.5)")
    p.add_argument("--measure-addrmap", action="store_true",
                   help="re-measure the map's bytes per entry with the local Go (cmd/mapmem, ~10 s)")
    p.add_argument("--rms24-client-gb", type=float, default=160,
                   help="Ren et al. client storage, GB, from the paper (default: %(default)s)")
    args = p.parse_args()
    require_dats(args.data_dir, [ENTRY_BYTES])
    out = os.path.abspath(args.out)

    os.chdir(args.data_dir)  # parse.py's getters read the .dat files from the cwd
    v = values(args)
    tex = render(v, args)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        f.write(tex)
    print(tex)
    print(f"Shark: Get {v['shark_get_s'] * 1e3:.1f} ms x {SERVERS * CORES_PER_SERVER} cores = "
          f"{v['shark_cpu']:.1f} core-s (stash m = {v['m']:,}, stash {stash_mb_for(DATA_GB, ENTRY_BYTES)} MB)")
    print(f"Shark RAM: permutation {v['shark_perm_b'] / GB:.1f} GiB + stash shares "
          f"{v['shark_stash_b'] / GB:.1f} GiB + {FOLLOWERS} tag-to-index maps "
          f"{v['shark_addrmap_b'] / GB:.1f} GiB ({v['addrmap_per_entry']:.2f} B/entry) = "
          f"{v['shark_ram_b'] / TB:.3f} TB; "
          f"SSD 2(n+m)l = {v['shark_ssd_b'] / TB:.2f} TB")
    print(f"Ren et al.: {v['rms24_gb']:g} GB from the paper (sqrt(n)*lambda*l alone = "
          f"{v['rms24_formula_gib']:.0f} GiB)")
    print("Wrote", out)


if __name__ == "__main__":
    main()
