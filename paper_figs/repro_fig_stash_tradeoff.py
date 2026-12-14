"""Step 2: Figure 9 (left), server-server comm vs. core-seconds as the stash size varies.

    python3 repro_collect.py              # first, once
    python3 repro_fig_stash_tradeoff.py   # -> repro_out/compute-vs-comm.pgf

50 TB of 32 KB blocks.  Each point is one stash size from the 50 TB stash
sweep: core-seconds = (Refresh time / stash entries + median Get time) x 3
machines x 96 cores, comm = n*l / stash entries + measured online bytes.
Points over 500 MB are dropped.  The orange star is the 409,600-entry stash.
Drawn by compute-vs-comm.py.
"""

from repro_common import FIG_ENTRY_BYTES, generator_arg_parser, require_dats, run_figure_script


def main():
    args = generator_arg_parser(__doc__.splitlines()[0], "compute-vs-comm.pgf").parse_args()
    require_dats(args.data_dir, [FIG_ENTRY_BYTES], kinds=("setup", "vary-stash"))
    run_figure_script("compute-vs-comm.py", args.data_dir, args.out)


if __name__ == "__main__":
    main()
