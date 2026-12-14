"""Step 2: Figure 9 (right), core-seconds per query vs. data size, compared with a linear scan.

    python3 repro_collect.py           # first, once
    python3 repro_fig_linear_scan.py   # -> repro_out/scale-block-store-with-dpf.pgf
                                       #    and repro_out/dpf-legend.pgf (the legend)

Shark: (Refresh time / stash entries + median Get time) x 3 machines x 96
cores, at a 10*sqrt(n) stash for each data size (32 KB blocks).  Linear scan:
data size / 17,971 MBps memory bandwidth (measured on the same instance type),
computed analytically.  Drawn by scale-block-store-with-dpf.py.  The legend is
a separate file drawn by dpf-legend.py.
"""

import os

from repro_common import FIG_ENTRY_BYTES, generator_arg_parser, require_dats, run_figure_script


def main():
    p = generator_arg_parser(__doc__.splitlines()[0], "scale-block-store-with-dpf.pgf")
    p.add_argument("--legend-out", default=None,
                   help="legend file (default: dpf-legend.pgf next to --out)")
    args = p.parse_args()
    require_dats(args.data_dir, [FIG_ENTRY_BYTES])
    run_figure_script("scale-block-store-with-dpf.py", args.data_dir, args.out)
    legend = args.legend_out or os.path.join(os.path.dirname(os.path.abspath(args.out)),
                                             "dpf-legend" + os.path.splitext(args.out)[1])
    run_figure_script("dpf-legend.py", args.data_dir, legend)


if __name__ == "__main__":
    main()
