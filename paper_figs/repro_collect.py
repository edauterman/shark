"""Step 1: collect the block-store measurements for both figures and the table.

    python3 repro_collect.py                  # from the logs behind the paper (no EC2)
    python3 repro_collect.py --log LOG ...    # from other logs
    python3 repro_collect.py --run            # run everything on EC2 once, then collect
    python3 repro_collect.py --run --only table   # just the table's runs
    python3 repro_collect.py --run --clusters 3   # same runs split across 3 clusters at once
    python3 repro_collect.py --run --clusters 3 --dry-run   # show the split and estimates only
    python3 repro_collect.py --dummy-tags     # old Refresh + newly measured dummy tag time (EC2, ~15 min)
    python3 repro_collect.py --dummy-tags-log LOG   # same, from an earlier --dummy-tags log (no EC2)

Going by the existing logs, the Refresh runs alone take about 15 h for
everything: 50 TB 3h48m, 32 TB 2h23m, 16 TB 1h9m, 1 KB/8745 GB 6h26m, the
rest under an hour.  The stash runs and machine setup come on top of that.

--clusters N runs the jobs on N independent 3-machine clusters (instances
shark-c<i>-leader / -follower-1 / -follower-2, machines file
scripts/config/machines_c<i>.json), one log per cluster.  Each data size is
its own job.  Jobs are assigned longest first, each to the least-loaded
cluster.  The 1 KB / 8745 GB Refresh (~6.5 h) is a single job, so more than
about 3 clusters does not help.  Each cluster is 3 x i3en.24xlarge (288 vCPUs),
so check your EC2 vCPU quota first.

Writes setup-/stash-measure-{32KB,1KB}.dat and sources.txt to --data-dir
(default repro_out/data).  Then run any of:

    python3 repro_fig_core_seconds.py    # data size vs core-seconds (offline/online)
    python3 repro_fig_comm.py            # data size vs server-server comm
    python3 repro_fig_stash_tradeoff.py  # Figure 9 left: comm vs core-seconds over stash sizes
    python3 repro_fig_linear_scan.py     # Figure 9 right: core-seconds vs linear scan
    python3 repro_table_block.py         # tab:block

Each experiment runs once even though several outputs use it.  The 50 TB
Refresh and 50 TB stash runs are both figure points and table cells.

--dummy-tags: since commit f4ff312, Setup (Refresh) also generates one dummy
stash tag per stash slot with a batched MPC PRF.  The Refresh logs predate it.
Instead of re-running every Refresh (~15 h), this times only that step
(cmd/dummytags, no DB) on one cluster, at a 10*sqrt(n) stash for each data
size, and adds it to the logged Refresh time.  The result is an upper bound
on Refresh with the current code (the step is assumed not to overlap with
anything else).  Get runs still come from the logs (or --log).  Output goes
to repro_out/dummytags/ unless --data-dir is given, with a per-size summary
in dummy-tags.txt.  --run still re-runs everything in full.
"""

import argparse
import os

from repro_common import (DEFAULT_DATA_DIR, DEFAULT_SETUP_SOURCES, FIG_DATA_GB, FIG_ENTRY_BYTES,
                          DEFAULT_AZ, DEFAULT_GIT_KEY, REPRO_OUT_DIR, git_key_agent,
                          TABLE_COLUMNS, VARY_STASH_DATA_GB, VARY_STASH_OFFSETS, build_dats,
                          run_experiments_parallel, runs_in_log, size_tag, vary_stash_mb)
from repro_common import (collect, dummy_tag_entries, go_duration, parse_dummy_tag_log, REPO_DIR,
                          stash_mb_for)
from parse import parse_time_string_to_s
import subprocess
import sys

def stash_job_est_s(stash_entries):
    """Rough time for one stash (Get) job: a padded 1 GB DB and 100 queries.
    Fitted to the per-run timestamps in the old Get logs (11_29 paddedstash:
    ~64 s at 2,560 entries, ~150 s at 409,600; 11_30 varystash: ~320 s at
    1,126,400), i.e. ~60 s + 230 us/entry, plus ~100 us/entry for the dummy
    tags the new Setup generates.  Only used to balance clusters and print
    estimates."""
    return 60 + 330e-6 * stash_entries
# Dummy tag generation, end to end on 3 machines: ~100 us per stash entry
# (measured on one 8-core host with 3 local processes).  Only for --dry-run.
DUMMY_TAG_EST_S_PER_ENTRY = 100e-6


def needs(only, fig_sizes):
    """{entry bytes: [data GB]} for setup runs and stash runs (the same sizes)."""
    out = {}
    if only in (None, "figures"):
        out.setdefault(FIG_ENTRY_BYTES, []).extend(fig_sizes)
    if only in (None, "table"):
        for _, eb, data_gb in TABLE_COLUMNS:
            out.setdefault(eb, []).append(data_gb)
    return {eb: sorted(set(gbs)) for eb, gbs in out.items()}


# Refresh times of the largest paper runs, used to estimate job lengths when the
# default logs aren't available (e.g. on a fresh clone): 50 TB of 32 KB blocks
# took 3h47m54s and 8745 GB of 1 KB blocks took 6h26m28s.
FALLBACK_REFRESH_S = {(32 * 1024, 51200): 13674.0, (1024, 8745): 23188.0}


def known_refresh_s():
    """{(entry bytes, data GB): Refresh seconds} from the default logs, for
    scheduling estimates only.  Logs that aren't present are skipped; if none
    are, FALLBACK_REFRESH_S is used."""
    out = {}
    for log, eb, gbs in DEFAULT_SETUP_SOURCES:
        try:
            runs = runs_in_log(log, "setup", eb, set(gbs))
        except FileNotFoundError:
            continue
        for gb, run in runs.items():
            out[(eb, gb)] = parse_time_string_to_s(run["setup_time"])
    return out or dict(FALLBACK_REFRESH_S)


def jobs_for(need, vary_stash=False, refresh=True):
    """One (label, runExperiment.py call, estimated seconds) per run, covering
    `need` (each (entry size, data size) once) and, with vary_stash, the 50 TB
    stash sweep.  refresh=False leaves out the Refresh runs (--get-only)."""
    known = known_refresh_s()
    jobs = []
    for eb, gbs in need.items():
        # Seconds per GB at the largest size measured for this entry size, for sizes not in the logs.
        biggest = max((g for (e, g) in known if e == eb), default=None)
        rate = known[(eb, biggest)] / biggest if biggest else 1.0
        for g in gbs:
            # Refresh (setup) time and bytes on the full-size DB.
            if refresh:
                jobs.append((f"refresh {size_tag(eb)} {g} GB",
                             f"r.benchDBSizes(entrybytes_list=[{eb}], dbgb_list=[{g}])",
                             known.get((eb, g), rate * g)))
            # Online Get time and bytes with a 10*sqrt(n)-entry stash (padded 1 GB DB).
            if eb == 32 * 1024:
                call = f"r.benchStashSizesPadded(dbgb_list=[{g}])"
            elif eb == 1024:
                call = f"r.benchStashSizesPadded1KB(dbgb={g})"
            else:
                raise ValueError(f"no stash benchmark for {eb}-byte entries")
            jobs.append((f"stash {size_tag(eb)} {g} GB", call, stash_job_est_s(dummy_tag_entries(g, eb))))
    if vary_stash:
        for i in VARY_STASH_OFFSETS:
            # Offset 0 (stash 10*sqrt(n) on 50 TB) is the same run as the 50 TB stash job above.
            if i == 0 and VARY_STASH_DATA_GB in need.get(FIG_ENTRY_BYTES, []):
                continue
            jobs.append((f"stash sweep 50TB {vary_stash_mb(i)} MB",
                         f"r.benchStashSizesPaddedVaried(offsets=[{i}])",
                         stash_job_est_s(vary_stash_mb(i) * (1 << 20) // FIG_ENTRY_BYTES)))
    return jobs


def schedule(jobs, n_clusters):
    """Longest job first, each to the least-loaded cluster."""
    clusters = [[] for _ in range(n_clusters)]
    loads = [0.0] * n_clusters
    for job in sorted(jobs, key=lambda j: -j[2]):
        i = loads.index(min(loads))
        clusters[i].append(job)
        loads[i] += job[2]
    return [c for c in clusters if c], [l for l in loads if l]


def hm(s):
    return f"{int(s // 3600)}h{int(s % 3600 // 60):02d}m"


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    src = p.add_mutually_exclusive_group()
    src.add_argument("--run", action="store_true",
                     help="run the experiments on EC2 first (slow and costs money) and use the new log")
    src.add_argument("--smoke", action="store_true",
                     help="quick end-to-end check on EC2 before a full run: one 2 GB refresh and one "
                          "2 GB Get run (32 KB blocks), written to repro_out/smoke/ unless --data-dir "
                          "is given; prints what it measured, including follower bytes")
    src.add_argument("--log", action="append", metavar="LOG",
                     help="take runs from this log instead of the default logs; repeatable, "
                          "later logs take precedence (relative paths resolve against scripts/)")
    src.add_argument("--dummy-tags", action="store_true",
                     help="time only the dummy stash tag generation on EC2 (one cluster, no DB) and "
                          "add it to the logged Refresh times: an upper bound on Refresh with the "
                          "current code, without re-running Refresh")
    src.add_argument("--get-only", action="store_true",
                     help="re-run only the Get runs (and the dummy tag benchmark) on EC2, across "
                          "--clusters; Refresh = old logged Refresh + dummy tag time; writes "
                          "repro_out/get_only/ unless --data-dir is given")
    src.add_argument("--get-only-log", nargs="+", metavar="LOG",
                     help="like --get-only, from the logs an earlier --get-only run wrote (no EC2)")
    p.add_argument("--dummy-tags-log", metavar="LOG",
                   help="like --dummy-tags, but take the dummy tag times from this earlier "
                        "--dummy-tags log instead of running on EC2")
    p.add_argument("--dummy-tags-reps", type=int, default=3, metavar="N",
                   help="with --dummy-tags/--get-only: repetitions per stash size; the slowest is used "
                        "(default: %(default)s)")
    p.add_argument("--only", choices=["figures", "table"],
                   help="collect (and with --run, run) only what the figures or the table need")
    p.add_argument("--sizes", type=int, nargs="+", default=FIG_DATA_GB, metavar="GB",
                   help="figure data sizes in GB (default: 2 GB ... 32 TB, 50 TB)")
    p.add_argument("--reuse-cluster", action="store_true",
                   help="with --run: use already running, set-up instances instead of provisioning")
    p.add_argument("--on-finish", choices=["stop", "terminate", "keep"], default="stop",
                   help="with --run: what each cluster does with its instances when its jobs end "
                        "or fail (default: %(default)s, like runExperiment.py; stopped instances "
                        "keep their EBS root volume and are not reused by the next --run)")
    p.add_argument("--git-key", default=DEFAULT_GIT_KEY, metavar="PATH",
                   help="with --run/--smoke: SSH key the instances use to clone the repo from GitHub, "
                        "forwarded through a dedicated ssh-agent that holds only this key "
                        "(default: %(default)s, the repo deploy key); 'none' forwards your own ssh-agent")
    p.add_argument("--az", default=DEFAULT_AZ, metavar="ZONE",
                   help="with --run/--smoke: availability zone for all instances (default: %(default)s, "
                        "where the latest paper runs ran); 'config' uses placement from "
                        "scripts/config/ec2.json as is")
    p.add_argument("--clusters", type=int, default=1, metavar="N",
                   help="with --run: split the runs across N clusters running at the same time")
    p.add_argument("--dry-run", action="store_true",
                   help="with --run: print the per-cluster runs and time estimates, then exit")
    p.add_argument("--data-dir", default=None,
                   help=f"where to write the .dat files (default: {DEFAULT_DATA_DIR})")
    args = p.parse_args()

    need = needs(args.only, args.sizes)
    vary_stash = args.only in (None, "figures")  # Figure 9 (left)
    if args.smoke:
        need, vary_stash, args.run = {FIG_ENTRY_BYTES: [2]}, False, True
        args.only = "smoke"
    data_dir = args.data_dir or (os.path.join(REPRO_OUT_DIR, "smoke") if args.smoke else DEFAULT_DATA_DIR)
    logs = args.log
    if args.get_only or args.get_only_log:
        if args.dummy_tags_log:
            p.error("--dummy-tags-log can't be combined with --get-only")
        get_only_main(args, need, vary_stash, args.data_dir or os.path.join(REPRO_OUT_DIR, "get_only"))
        return
    if args.dummy_tags or args.dummy_tags_log:
        if args.run or args.smoke:
            p.error("--dummy-tags-log can't be combined with --run or --smoke")
        if args.dummy_tags and args.dummy_tags_log:
            p.error("use either --dummy-tags or --dummy-tags-log")
        dummy_tags_main(args, need, vary_stash, args.data_dir or os.path.join(REPRO_OUT_DIR, "dummytags"))
        return
    if args.run:
        jobs = jobs_for(need, vary_stash)
        clusters, loads = schedule(jobs, max(1, args.clusters))
        total = sum(j[2] for j in jobs)
        print(f"{len(jobs)} runs, ~{hm(total)} sequential; on {len(clusters)} cluster(s) "
              f"~{hm(max(loads))} (estimates: Refresh times from the logs, Get runs fitted to the "
              f"old Get logs; plus ~6 min launch and setup per cluster)")
        for i, (c, load) in enumerate(zip(clusters, loads)):
            print(f"  cluster c{i} (~{hm(load)}): " + ", ".join(j[0] for j in c))
        if args.dry_run:
            for i, c in enumerate(clusters):
                print(f"cluster c{i} calls:\n    " + "\n    ".join(j[1] for j in c))
            return
        git_key = None if args.git_key.lower() == "none" else os.path.expanduser(args.git_key)
        with git_key_agent(git_key):
            logs = run_experiments_parallel(args.only or "all", [[j[1] for j in c] for c in clusters],
                                            args.reuse_cluster, args.on_finish,
                                            az=None if args.az == "config" else args.az)
    build_dats(data_dir, need, need, logs, vary_stash=vary_stash)
    if args.smoke:
        smoke_report(data_dir)


DUMMY_TAG_HEADER = [
    "Refresh = logged Refresh + dummy tag generation (cmd/dummytags).",
    "Dummy tags at a 10*sqrt(n) stash; 'added' is until both followers finish, 'leader' is",
    "the leader's part only.  Upper bound: assumes no overlap with the rest of Setup.",
]


def dummy_tag_sizes(need):
    """{(entry bytes, data GB): stash entries} for the Refresh sizes in `need`."""
    return {(eb, g): dummy_tag_entries(g, eb) for eb, gbs in need.items() for g in gbs}


def dummy_tag_call(entries, reps):
    return f"r.benchDummyTags({sorted(set(entries), reverse=True)}, reps={reps})"


def require_dummytags_on_main():
    # The instances clone main from GitHub, so cmd/dummytags must be there.
    if subprocess.run(["git", "cat-file", "-e", "origin/main:cmd/dummytags/dummytags.go"],
                      cwd=REPO_DIR, capture_output=True).returncode != 0:
        sys.exit("error: cmd/dummytags/dummytags.go is not on origin/main (as of the last fetch); "
                 "the instances clone main from GitHub, so commit and push it first")


def measured_dummy_tags(logs, sizes):
    """{stash entries: (leader s, total s)} from the "Dummy tags:" lines in
    `logs` (slowest repetition wins).  Exits if a size in `sizes` is missing."""
    measured = {}
    for log in logs:
        for m, (ld, tot) in parse_dummy_tag_log(log).items():
            prev = measured.get(m, (0.0, 0.0))
            measured[m] = (max(prev[0], ld), max(prev[1], tot))
    missing = sorted(set(sizes.values()) - set(measured))
    if missing:
        sys.exit(f"error: no dummy tag time for stash entries {missing} in {logs}")
    return measured


def dummy_tag_adjuster(sizes, measured, label):
    """(adjust, rows): adjust(run) adds the dummy tag time to a setup run; rows
    collects one summary row per adjusted run."""
    rows = []

    def adjust(run):
        eb, g = int(run["entry_bytes"]), int(run["data_gb"])
        m = sizes[(eb, g)]
        old = parse_time_string_to_s(run["setup_time"])
        add = measured[m][1]  # total: until both followers are done
        rows.append((size_tag(eb), g, m, old, measured[m][0], add))
        return dict(run, setup_time=go_duration(old + add), refresh_before_dummy_tags=run["setup_time"],
                    dummy_tags_time=go_duration(add), dummy_tags_entries=m,
                    source=f"{run['source']} + dummy tags from {label}")
    return adjust, rows


def short(seconds):
    return go_duration(seconds)[:-4] + "s"


def dummy_tag_summary(rows, label):
    lines = DUMMY_TAG_HEADER + [f"Dummy tag times from: {label}", "",
                                f"{'size':>5} {'data GB':>8} {'stash entries':>13} {'logged':>14} "
                                f"{'leader':>10} {'added':>10} {'new':>14} {'+%':>6}"]
    for tag, g, m, old, ld, add in sorted(rows, key=lambda r: (r[0], r[1])):
        lines.append(f"{tag:>5} {g:>8} {m:>13,} {short(old):>14} {ld:>9.2f}s "
                     f"{add:>9.2f}s {short(old + add):>14} {100 * add / old:>5.1f}%")
    return lines


def write_report(data_dir, name, lines):
    text = "\n".join(lines) + "\n"
    path = os.path.join(data_dir, name)
    with open(path, "w") as f:
        f.write(text)
    print(text + f"Wrote {path}")


def git_key_from(args):
    return None if args.git_key.lower() == "none" else os.path.expanduser(args.git_key)


def dummy_tags_main(args, need, vary_stash, data_dir):
    sizes = dummy_tag_sizes(need)
    entries = sorted(set(sizes.values()), reverse=True)
    dummy_log = args.dummy_tags_log
    if args.dummy_tags:
        call = dummy_tag_call(entries, args.dummy_tags_reps)
        est = sum(entries) * args.dummy_tags_reps * DUMMY_TAG_EST_S_PER_ENTRY
        print(f"dummy tags: {len(entries)} stash sizes x {args.dummy_tags_reps} reps, ~{est / 60:.0f} min "
              f"of runs plus ~6 min launch and setup, on 1 cluster\n    {call}")
        if args.dry_run:
            return
        require_dummytags_on_main()
        with git_key_agent(git_key_from(args)):
            dummy_log = run_experiments_parallel("dummytags", [[call]], args.reuse_cluster, args.on_finish,
                                                 az=None if args.az == "config" else args.az)[0]
    label = os.path.basename(dummy_log)
    adjust, rows = dummy_tag_adjuster(sizes, measured_dummy_tags([dummy_log], sizes), label)
    build_dats(data_dir, need, need, args.log, vary_stash=vary_stash, setup_adjust=adjust)
    write_report(data_dir, "dummy-tags.txt", dummy_tag_summary(rows, label))


def get_only_main(args, need, vary_stash, data_dir):
    """New Get runs + dummy tag benchmark on EC2 (or from earlier logs), old
    Refresh runs from the default logs, Refresh adjusted by the dummy tags."""
    sizes = dummy_tag_sizes(need)
    logs = args.get_only_log
    if args.get_only:
        jobs = jobs_for(need, vary_stash, refresh=False)
        entries = sorted(set(sizes.values()), reverse=True)
        jobs.append(("dummy tags", dummy_tag_call(entries, args.dummy_tags_reps),
                     sum(entries) * args.dummy_tags_reps * DUMMY_TAG_EST_S_PER_ENTRY))
        clusters, loads = schedule(jobs, max(1, args.clusters))
        print(f"get-only: {len(jobs)} jobs ({len(jobs) - 1} Get runs + dummy tag benchmark), "
              f"~{hm(sum(j[2] for j in jobs))} sequential; on {len(clusters)} cluster(s) ~{hm(max(loads))} "
              f"plus ~6 min launch and setup per cluster (estimates fitted to the old Get logs)")
        for i, (c, load) in enumerate(zip(clusters, loads)):
            print(f"  cluster c{i} (~{hm(load)}): " + ", ".join(j[0] for j in c))
        if args.dry_run:
            for i, c in enumerate(clusters):
                print(f"cluster c{i} calls:\n    " + "\n    ".join(j[1] for j in c))
            return
        require_dummytags_on_main()
        with git_key_agent(git_key_from(args)):
            logs = run_experiments_parallel("getonly", [[j[1] for j in c] for c in clusters],
                                            args.reuse_cluster, args.on_finish,
                                            az=None if args.az == "config" else args.az)
    label = ", ".join(os.path.basename(l) for l in logs)
    measured = measured_dummy_tags(logs, sizes)
    adjust, rows = dummy_tag_adjuster(sizes, measured, label)
    # Refresh: the old logs (DEFAULT_SETUP_SOURCES) + dummy tags.  Get: only the new logs.
    build_dats(data_dir, need, need, logs=None, vary_stash=vary_stash, setup_adjust=adjust,
               stash_logs=logs)
    write_report(data_dir, "dummy-tags.txt", dummy_tag_summary(rows, label))
    write_report(data_dir, "get-only-check.txt", get_only_check(data_dir, need, measured))


def get_only_check(data_dir, need, measured):
    """Compare each new Get run with the old one at the same stash size: online
    time and bytes, and Setup time.  The Get runs' Setup (on a 1 GB DB) now
    includes the dummy tags, so new minus old Setup is a second, real-hardware
    estimate of the dummy tag time to compare with the benchmark."""
    from parse import parse_output
    lines = ["New Get runs vs the old ones (default logs) at the same stash size.",
             "setup +: new minus old Setup time of the Get run (1 GB DB), which now includes",
             "the dummy tags; compare with 'bench', the dummy tag benchmark at that stash size.", "",
             f"{'size':>5} {'stash MB':>9} {'entries':>9} {'old median':>11} {'new median':>11} "
             f"{'old bytes':>10} {'new bytes':>10} {'setup +':>9} {'bench':>8}"]
    for eb, gbs in need.items():
        mbs = sorted(set(stash_mb_for(g, eb) for g in gbs))
        old = {int(r["stash_mb"]): r for r in collect("stash", eb, mbs)}
        for new in parse_output(os.path.join(data_dir, f"stash-measure-{size_tag(eb)}.dat")):
            mb = int(new["stash_mb"])
            o = old[mb]
            m = mb * (1 << 20) // eb
            d_setup = parse_time_string_to_s(new["setup_time"]) - parse_time_string_to_s(o["setup_time"])
            bench = f"{measured[m][1]:.2f}s" if m in measured else "-"
            lines.append(f"{size_tag(eb):>5} {mb:>9} {m:>9,} "
                         f"{parse_time_string_to_s(o['median_middle']) * 1e3:>9.1f}ms "
                         f"{parse_time_string_to_s(new['median_middle']) * 1e3:>9.1f}ms "
                         f"{int(o['query_bytes']):>10,} {int(new['query_bytes']):>10,} "
                         f"{d_setup:>8.2f}s {bench:>8}")
    return lines


def smoke_report(data_dir):
    """Print what the smoke run measured and flag anything missing."""
    from parse import parse_output
    ok = True
    for kind, keys in [("setup", ["setup_time", "setup_bytes"]),
                       ("stash", ["median_middle", "query_bytes",
                                  "follower1_query_bytes", "follower2_query_bytes"])]:
        for run in parse_output(os.path.join(data_dir, f"{kind}-measure-32KB.dat")):
            print(f"smoke {kind}: " + ", ".join(f"{k}={run.get(k, 'MISSING')}" for k in keys))
            ok &= all(k in run for k in keys)
    print("smoke check: OK" if ok else
          "smoke check: FAILED, see MISSING above and the log (follower bytes come from out_<dbgb> on the followers)")


if __name__ == "__main__":
    main()
