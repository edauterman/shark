"""Step 2: figure of data size vs. server core-seconds per query (32 KB blocks).

    python3 repro_collect.py            # first, once
    python3 repro_fig_core_seconds.py   # -> repro_out/scale-block-store.pgf

Per data size: offline = Refresh time / stash entries, online = median Get time,
both times 3 machines x 96 cores.  Drawn by scale-block-store.py.
"""

from repro_common import FIG_ENTRY_BYTES, generator_arg_parser, require_dats, run_figure_script


def main():
    args = generator_arg_parser(__doc__.splitlines()[0], "scale-block-store.pgf").parse_args()
    require_dats(args.data_dir, [FIG_ENTRY_BYTES])
    run_figure_script("scale-block-store.py", args.data_dir, args.out)


if __name__ == "__main__":
    main()
