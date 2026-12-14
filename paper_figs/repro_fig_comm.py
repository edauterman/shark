"""Step 2: figure of data size vs. server-server communication per query (32 KB blocks).

    python3 repro_collect.py   # first, once
    python3 repro_fig_comm.py  # -> repro_out/scale-block-store-comm.pgf

Per data size: offline = n*l / stash entries, online = measured bytes per Get
(leader log + follower bytes from parse.py).  Drawn by scale-block-store-comm.py.
"""

from repro_common import FIG_ENTRY_BYTES, generator_arg_parser, require_dats, run_figure_script


def main():
    args = generator_arg_parser(__doc__.splitlines()[0], "scale-block-store-comm.pgf").parse_args()
    require_dats(args.data_dir, [FIG_ENTRY_BYTES])
    run_figure_script("scale-block-store-comm.py", args.data_dir, args.out)


if __name__ == "__main__":
    main()
