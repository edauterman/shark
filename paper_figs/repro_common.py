"""Shared plumbing for the block-store reproduction scripts.

Two stages:

  repro_collect.py   (once) Gets the logs: the logs behind the paper numbers
                     (the DEFAULT_* manifests below, all in scripts/), logs
                     given with --log, or a fresh EC2 run (--run, through
                     scripts/runExperiment.py, saved to
                     scripts/logs/repro_<tag>_<timestamp>.log).  It writes every
                     needed run to setup-measure-<size>.dat and
                     stash-measure-<size>.dat (the format paper_figs/parse.py
                     reads) in one data directory (default repro_out/data).

  repro_fig_core_seconds.py, repro_fig_comm.py, repro_table_block.py
                     Only read that data directory.  The figures are drawn by
                     the existing scale-block-store*.py scripts, run with the
                     data directory as their working directory.

Two kinds of runs feed the figures and the table:
  * "setup" runs: a full-size DB.  Gives the Refresh time and bytes
    ("Setup time", "Setup bytes sent").
  * "stash" runs: a 1 GB DB padded to the target size (-pad_to_gb) with a stash
    of 10*sqrt(n) entries.  Gives the online per-query time and bytes
    ("Median query time (over middle 100 queries)", "Bytes sent per query").
"""

import argparse
import datetime
import math
import os
import re
import subprocess
import sys
import time

from parse import parse_output

PAPER_FIGS_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_DIR = os.path.dirname(PAPER_FIGS_DIR)
SCRIPTS_DIR = os.path.join(REPO_DIR, "scripts")
LOG_DIR = os.path.join(SCRIPTS_DIR, "logs")

KB = 1024
GB = 1 << 30

# Data sizes (GB) on the x-axis of both figures: 2 GB, 4 GB, ..., 32 TB, 50 TB.
FIG_DATA_GB = [1 << p for p in range(1, 16)] + [50 * 1024]
FIG_ENTRY_BYTES = 32 * KB

# Stash sweep on 50 TB of 32 KB blocks (Figure 9, left): stash sizes
# 10*sqrt(n) * (1 + i/4), as in runExperiment.benchStashSizesPaddedVaried.
VARY_STASH_DATA_GB = 50 * 1024
VARY_STASH_OFFSETS = list(range(0, 8)) + [-1, -2, -3]


def vary_stash_mb(offset):
    n = VARY_STASH_DATA_GB * GB / FIG_ENTRY_BYTES
    base = 10 * math.sqrt(n)
    return int((base + offset * base / 4) * FIG_ENTRY_BYTES / (1 << 20))


# Table columns: (label, entry bytes, data GB).
TABLE_COLUMNS = [("Data", 32 * KB, 50 * 1024), ("Metadata", 1 * KB, 8745)]

# Logs (in scripts/) behind the published numbers.
# Setup runs: (log, entry bytes, [data GB taken from that log]).
DEFAULT_SETUP_SOURCES = [
    ("11_26_32KB_scaledb", 32 * KB, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 8192]),
    ("11_24_32KB_scale_db", 32 * KB, [4096]),
    # 16 TB was run twice: 11_25_32KB_scale2 (1h45m) and 11_25_32KB_scaledb4 (1h9m).
    # scaledb4 is in line with the 8 TB and 50 TB runs, so it is used here.
    ("11_25_32KB_scaledb4", 32 * KB, [16384]),
    # The only completed 32 TB setup run (11_25_32KB_32768GB never finished).
    ("9_26_32KB_32768GB_50TB", 32 * KB, [32768]),
    ("11_26_32KB_50TB", 32 * KB, [51200]),
    ("11_28_1KB_8745GB", 1 * KB, [8745]),
]
# Stash runs: (log, entry bytes, [stash MB taken from that log] or None for all).
DEFAULT_STASH_SOURCES = [
    ("11_29_32KB_paddedstash", 32 * KB, None),
    ("11_30_1KB_stash", 1 * KB, None),
]
# 50 TB stash sweep (all runs padded to 51,200 GB).
DEFAULT_VARY_STASH_SOURCES = [
    ("11_30_32KB_varystash", 32 * KB, None),
]


def size_tag(entry_bytes):
    return {1 * KB: "1KB", 32 * KB: "32KB", 128 * KB: "128KB"}[entry_bytes]


def stash_mb_for(data_gb, entry_bytes):
    """Stash size (MB) runExperiment.py uses for a data size: 10*sqrt(n) entries,
    truncated to an integer MB (runIteration formats -stashmb with %d)."""
    n = data_gb * GB / entry_bytes
    return int(10 * math.sqrt(n) * entry_bytes / (1 << 20))


def dummy_tag_entries(data_gb, entry_bytes):
    """Stash entries (maxstashlen) with a 10*sqrt(n) stash, as the Get runs and
    the cost model use: stash_mb_for() MB converted to entries as cmd/leader does."""
    return stash_mb_for(data_gb, entry_bytes) * (1 << 20) // entry_bytes


_GO_UNITS = {"h": 3600.0, "m": 60.0, "s": 1.0, "ms": 1e-3, "us": 1e-6, "µs": 1e-6, "μs": 1e-6, "ns": 1e-9}


def parse_go_duration(s):
    """Seconds in a Go time.Duration string such as 1h2m3.5s, 266.8ms or 950µs."""
    parts = re.findall(r"([\d.]+)(h|ms|us|µs|μs|ns|m|s)", s.strip())
    if not parts or "".join(n + u for n, u in parts) != s.strip():
        raise ValueError(f"bad duration {s!r}")
    return sum(float(n) * _GO_UNITS[u] for n, u in parts)


def parse_dummy_tag_log(path):
    """{stash entries: (leader seconds, total seconds)} from the "Dummy tags:"
    lines cmd/dummytags prints.  With several repetitions, the slowest one is
    kept (this is meant as an upper bound)."""
    out = {}
    with open(_resolve_log(path)) as f:
        for line in f:
            m = re.search(r"Dummy tags: entries=(\d+) leader=(\S+) total=(\S+)", line)
            if not m:
                continue
            n, ld, tot = int(m.group(1)), parse_go_duration(m.group(2)), parse_go_duration(m.group(3))
            prev = out.get(n, (0.0, 0.0))
            out[n] = (max(prev[0], ld), max(prev[1], tot))
    return out


def go_duration(seconds):
    """Format seconds like Go's time.Duration (h/m/s), which parse.py reads."""
    h, rem = divmod(seconds, 3600)
    m, s = divmod(rem, 60)
    return (f"{int(h)}h" if h else "") + (f"{int(m)}m" if h or m else "") + f"{s:.6f}s"


# ---------------------------------------------------------------------------
# Selecting runs from logs
# ---------------------------------------------------------------------------

def _resolve_log(path):
    if os.path.isabs(path) or os.path.exists(path):
        return os.path.abspath(path)
    return os.path.join(SCRIPTS_DIR, path)


def _complete(run, kind):
    keys = ["data_gb", "entry_bytes", "stash_mb"]
    keys += ["setup_time", "setup_bytes"] if kind == "setup" else ["median_middle", "query_bytes"]
    return all(k in run for k in keys)


def runs_in_log(path, kind, entry_bytes, wanted=None):
    """Complete runs of `kind` in log `path`, keyed by data GB (setup) or stash MB
    (stash).  Stash runs are the padded ones (data size 1 GB).  If a key appears
    more than once, the last run wins."""
    out = {}
    for run in parse_output(_resolve_log(path)):
        if not _complete(run, kind) or int(run["entry_bytes"]) != entry_bytes:
            continue
        data_gb = int(run["data_gb"])
        if kind == "setup":
            if data_gb == 1:  # padded stash run, not a full-size setup
                continue
            key = data_gb
        else:
            if data_gb != 1:
                continue
            key = int(run["stash_mb"])
        if wanted is not None and key not in wanted:
            continue
        if key in out:
            print(f"note: {os.path.basename(path)} has several {kind} runs for {key}; using the last")
        out[key] = dict(run, source=os.path.basename(path))
    return out


def collect(kind, entry_bytes, wanted, logs=None, default_sources=None):
    """Runs of `kind` for each key in `wanted` (data GB or stash MB).

    logs=None uses the DEFAULT_* manifests (or default_sources); otherwise each
    log in the list is searched and later logs take precedence.  Exits if
    anything is missing."""
    found = {}
    if logs is None:
        sources = default_sources or (DEFAULT_SETUP_SOURCES if kind == "setup" else DEFAULT_STASH_SOURCES)
        for log, eb, keys in sources:
            if eb == entry_bytes:
                found.update(runs_in_log(log, kind, eb, set(keys) if keys else None))
    else:
        for log in logs:
            found.update(runs_in_log(log, kind, entry_bytes))
    missing = [k for k in wanted if k not in found]
    if missing:
        unit = "GB data" if kind == "setup" else "MB stash"
        sys.exit(f"error: no complete {size_tag(entry_bytes)} {kind} run for {missing} ({unit}) "
                 f"in {logs if logs else 'the default logs'}")
    return [found[k] for k in wanted]


# ---------------------------------------------------------------------------
# Writing .dat files in the format parse.parse_output reads
# ---------------------------------------------------------------------------

_FIELDS = [
    ("data_gb", "Data size (GB)"),
    ("stash_mb", "Stash size (MB)"),
    ("entry_bytes", "Entry length (B)"),
    ("setup_time", "Setup time"),
    ("setup_bytes", "Setup bytes sent"),
    ("median_middle", "Median query time (over middle 100 queries)"),
    ("mean_middle", "Mean query time (over middle 100 queries)"),
    ("query_bytes", "Bytes sent per query"),
    ("follower1_query_bytes", "Follower 1 per-query bytes"),
    ("follower2_query_bytes", "Follower 2 per-query bytes"),
    # Only with --dummy-tags.  parse.py ignores these labels.
    ("refresh_before_dummy_tags", "Refresh before dummy tags (from log)"),
    ("dummy_tags_time", "Dummy tag generation (added)"),
    ("dummy_tags_entries", "Dummy tag count"),
]


def write_dat(path, runs):
    with open(path, "w") as f:
        for run in runs:
            f.write("--------------------------------\n")
            f.write(f"# source: {run['source']}\n")
            for key, label in _FIELDS:
                if key in run:
                    f.write(f"{label}: {run[key]}\n")
        f.write("--------------------------------\n")


_DEFAULT = object()


def build_dats(out_dir, setup_needs, stash_needs, logs=None, vary_stash=False, setup_adjust=None,
               stash_logs=_DEFAULT):
    """setup_needs / stash_needs: {entry_bytes: [data GB]}.  Stash runs are
    selected at stash_mb_for(data GB).  vary_stash adds the 50 TB stash sweep
    as vary-stash-measure-32KB.dat.  setup_adjust, if given, maps each setup
    run to the run to write (used by --dummy-tags / --get-only).  Setup runs
    come from `logs`, stash runs from `stash_logs` (default: the same as
    `logs`; None means the default logs).  Writes the .dat files into out_dir."""
    if stash_logs is _DEFAULT:
        stash_logs = logs
    os.makedirs(out_dir, exist_ok=True)
    manifest = []
    for eb, data_gbs in setup_needs.items():
        runs = collect("setup", eb, data_gbs, logs)
        if setup_adjust:
            runs = [setup_adjust(r) for r in runs]
        write_dat(os.path.join(out_dir, f"setup-measure-{size_tag(eb)}.dat"), runs)
        manifest += [f"setup {size_tag(eb):>5} {r['data_gb']:>6} GB  <- {r['source']}" for r in runs]
    stash_runs = {}  # (entry bytes, stash MB) -> run, for reuse by the stash sweep
    for eb, data_gbs in stash_needs.items():
        stash_mbs = sorted(set(stash_mb_for(g, eb) for g in data_gbs))
        runs = collect("stash", eb, stash_mbs, stash_logs)
        stash_runs.update({(eb, int(r["stash_mb"])): r for r in runs})
        write_dat(os.path.join(out_dir, f"stash-measure-{size_tag(eb)}.dat"), runs)
        manifest += [f"stash {size_tag(eb):>5} {r['stash_mb']:>6} MB  <- {r['source']}" for r in runs]
    if vary_stash:
        # The sweep's 10*sqrt(n) point (offset 0, the Figure 9 star) is the same
        # configuration as the 50 TB stash run used by the scaling figures, Figure 9
        # right and the table.  Use that same run so they all agree, and take only
        # the other stash sizes from the sweep.  If that run isn't being collected
        # (e.g. --sizes without 50 TB), fall back to the sweep's own run.
        shared = stash_runs.get((FIG_ENTRY_BYTES, vary_stash_mb(0)))
        stash_mbs = sorted(set(vary_stash_mb(i) for i in VARY_STASH_OFFSETS
                               if not (i == 0 and shared)))
        runs = collect("stash", FIG_ENTRY_BYTES, stash_mbs, stash_logs, DEFAULT_VARY_STASH_SOURCES)
        if shared:
            runs = sorted(runs + [shared], key=lambda r: int(r["stash_mb"]))
        write_dat(os.path.join(out_dir, f"vary-stash-measure-{size_tag(FIG_ENTRY_BYTES)}.dat"), runs)
        manifest += [f"vary  {size_tag(FIG_ENTRY_BYTES):>5} {r['stash_mb']:>6} MB  <- {r['source']}"
                     for r in runs]
    with open(os.path.join(out_dir, "sources.txt"), "w") as f:
        f.write("\n".join(manifest) + "\n")
    print(f"Wrote .dat files to {out_dir} (sources in sources.txt)")


# ---------------------------------------------------------------------------
# Running experiments on EC2 via scripts/runExperiment.py
# ---------------------------------------------------------------------------

def cluster_names(index, n_clusters, reuse_cluster=False):
    """EC2 Name tags for one cluster.  Clusters this pipeline launches always get
    their own names (shark-c<i>-leader, shark-c<i>-follower-1, ...), even when
    there's only one.  stop()/teardown() act on every running instance with a
    given name, so this keeps them away from other instances named shark-leader
    etc. (e.g. the web-server clusters).  Only --reuse-cluster with a single
    cluster keeps runExperiment.py's own names, to use an existing cluster."""
    if n_clusters == 1 and reuse_cluster:
        return None
    return {"LEADER": f"shark-c{index}-leader",
            "FOLLOWER_1": f"shark-c{index}-follower-1",
            "FOLLOWER_2": f"shark-c{index}-follower-2",
            "MACHINES_FILE": f"config/machines_c{index}.json"}


ON_FINISH = {"stop": "r.stop()", "terminate": "r.teardown()", "keep": "pass"}


DEFAULT_AZ = "us-east-1b"  # where the 409,600-stash runs and the stash sweep ran (Nov 29 - Dec 1, 2025)


def ec2_config_with_az(az):
    """Path (relative to scripts/) of a copy of config/ec2.json with "placement"
    set to availability zone `az`, or the original if az is None.  The original
    has "placement": "default", which runExperiment.provision passes to EC2 as an
    AZ name and EC2 rejects.  A cluster's 3 machines must share an AZ anyway, or
    the latency between them changes."""
    if not az:
        return "config/ec2.json"
    import json
    with open(os.path.join(SCRIPTS_DIR, "config", "ec2.json")) as f:
        props = json.load(f)
    props["placement"] = az
    rel = f"config/ec2_repro_{az}.json"
    with open(os.path.join(SCRIPTS_DIR, rel), "w") as f:
        json.dump(props, f, indent=1)
    return rel


def run_experiments(tag, calls, reuse_cluster=False, on_finish="stop", cluster=None,
                    console_prefix="", az=DEFAULT_AZ):
    """Run `calls` (Python statements on the runExperiment module, imported as
    `r`) on one 3-machine EC2 cluster and save the output as a log.  Returns
    the log path; raises RuntimeError if the run fails.

    By default it does what runExperiment.runExperiment() does: provision (launch
    new instances), get IPs, set up machines, run, then stop the instances.
    reuse_cluster skips provisioning/setup (the instances must already be
    running and set up).  on_finish is "stop" (runExperiment.stop()),
    "terminate" (runExperiment.teardown()) or "keep".  It runs when this
    cluster's jobs end, including when provisioning, setup or a job fails.  `cluster` (from
    cluster_names) overrides runExperiment.py's instance names and machines file
    so several clusters can run at once."""
    os.makedirs(LOG_DIR, exist_ok=True)
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    log_path = os.path.join(LOG_DIR, f"repro_{tag}_{stamp}.log")

    lines = ["import sys, signal",
             "import runExperiment as r",
             # Turn Ctrl-C, a hangup (SSH session dropped) or a kill into an exception, like
             # Ctrl-C, so the finally block below still runs on_finish.
             "def _on_signal(sig, frame): raise SystemExit('got signal %d' % sig)",
             "signal.signal(signal.SIGINT, _on_signal)",  # even if launched with SIGINT ignored
             "signal.signal(signal.SIGHUP, _on_signal)",
             "signal.signal(signal.SIGTERM, _on_signal)",
             f"r.EC2_PROPERTIES_FILE = {ec2_config_with_az(az)!r}"]
    if cluster:
        machines = os.path.join(SCRIPTS_DIR, cluster["MACHINES_FILE"])
        if not os.path.exists(machines):  # get_ips() reads it before writing it
            with open(machines, "w") as f:
                f.write("{}")
        lines += [f"r.{k} = {v!r}" for k, v in cluster.items()]
    # Provisioning and setup go inside the try, so a failure there still
    # stops/terminates whatever instances were launched.
    body = []
    if not reuse_cluster:
        body.append("r.provision()")
    body.append("r.get_ips()")
    if not reuse_cluster:
        body.append("r.setup_all()")
    else:
        # setup_all() applies the WAN emulation (network/wan.sh, via tc), but tc
        # rules don't survive a stop/start, so reapply them on a reused cluster.
        body.append("r.setup_network_all() if r.USE_WAN else None")
    body += calls
    lines.append("try:")
    lines += [f"    {c}; sys.stdout.flush()" for c in body]
    lines.append("finally:")
    lines.append(f"    print('on finish: {on_finish}'); sys.stdout.flush()")
    lines.append(f"    {ON_FINISH[on_finish]}")
    code = "\n".join(lines)

    venv_python = os.path.join(SCRIPTS_DIR, "expenv", "bin", "python")
    python = venv_python if os.path.exists(venv_python) else sys.executable
    print(f"{console_prefix}Running in {SCRIPTS_DIR} with {python}:\n{code}\n"
          f"{console_prefix}Logging to {log_path}\n")
    # The child writes straight to the log file, not through a pipe to this
    # process.  If this process dies (Ctrl-C, closed terminal), the child's
    # output and its on_finish cleanup don't fail on a broken pipe.  The console
    # copy is made by tailing the file.
    with open(log_path, "w") as log:
        proc = subprocess.Popen([python, "-u", "-c", code], cwd=SCRIPTS_DIR,
                                stdout=log, stderr=subprocess.STDOUT)
    with open(log_path) as tail:
        while True:
            done = proc.poll() is not None
            for line in tail:
                sys.stdout.write(console_prefix + line)
            sys.stdout.flush()
            if done:
                break
            time.sleep(0.5)
    rc = proc.returncode
    if rc != 0:
        raise RuntimeError(f"experiment run exited with status {rc}; log is {log_path}")
    return log_path


DEFAULT_GIT_KEY = os.path.expanduser("~/.ssh/lightweb_deploy_key")


class git_key_agent:
    """Context manager: run a dedicated ssh-agent holding only `key_path` and
    point SSH_AUTH_SOCK at it, so the experiment subprocesses (which inherit the
    environment) forward only this key to the instances.  The instances need it
    for `git clone git@github.com:edauterman/shark.git` in
    runExperiment.setup_machine, which uses agent forwarding (ssh -A).  With a
    repo deploy key they can clone, but never see your personal keys, and the
    key is never copied to them.  key_path=None leaves your own agent in place."""

    def __init__(self, key_path):
        self.key_path = key_path
        self.saved = {}

    def __enter__(self):
        if not self.key_path:
            return self
        if not os.path.exists(self.key_path):
            sys.exit(f"error: git key {self.key_path} not found (pass --git-key none to use your own ssh-agent)")
        out = subprocess.run(["ssh-agent", "-s"], check=True, capture_output=True, text=True).stdout
        env = dict(re.findall(r"(SSH_AUTH_SOCK|SSH_AGENT_PID)=([^;]+);", out))
        self.saved = {k: os.environ.get(k) for k in env}
        os.environ.update(env)
        # No passphrase prompt possible here: stdin closed, no askpass.
        r = subprocess.run(["ssh-add", self.key_path], stdin=subprocess.DEVNULL, capture_output=True,
                           text=True, env=dict(os.environ, SSH_ASKPASS="", DISPLAY=""))
        if r.returncode != 0:
            self.__exit__()
            sys.exit(f"error: could not load {self.key_path} into ssh-agent: {r.stderr.strip()}")
        print(f"Forwarding only {self.key_path} to the instances (dedicated ssh-agent)")
        return self

    def __exit__(self, *exc):
        if not self.saved:
            return False
        subprocess.run(["ssh-agent", "-k"], capture_output=True)
        for k, v in self.saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        self.saved = {}
        return False


def run_experiments_parallel(tag, calls_per_cluster, reuse_cluster=False, on_finish="stop",
                             az=DEFAULT_AZ):
    """Run each list of calls on its own cluster, all at the same time.  Returns
    the logs of the clusters that finished; exits after all clusters are done
    if any failed.  Each cluster applies on_finish to its own instances as soon
    as its jobs end, whether they succeeded or failed."""
    from concurrent.futures import ThreadPoolExecutor
    n = len(calls_per_cluster)
    if n == 1:
        return [run_experiments(tag, calls_per_cluster[0], reuse_cluster, on_finish,
                                cluster=cluster_names(0, 1, reuse_cluster), az=az)]

    def one(i):
        return run_experiments(f"{tag}_c{i}", calls_per_cluster[i], reuse_cluster, on_finish,
                               cluster=cluster_names(i, n, reuse_cluster), console_prefix=f"[c{i}] ",
                               az=az)

    with ThreadPoolExecutor(max_workers=n) as pool:
        futures = [pool.submit(one, i) for i in range(n)]
    logs, failed = [], []
    for i, fut in enumerate(futures):
        try:
            logs.append(fut.result())
        except Exception as e:
            failed.append(f"cluster c{i}: {e}")
    if failed:
        sys.exit("error: some clusters failed:\n  " + "\n  ".join(failed) +
                 "\nlogs of the clusters that finished: " + " ".join(logs) +
                 "\n(rerun the failed part, then collect with --log, or --get-only-log after --get-only, "
                 "for every log)")
    return logs


# ---------------------------------------------------------------------------
# Used by the generators (repro_fig_*.py, repro_table_block.py)
# ---------------------------------------------------------------------------

REPRO_OUT_DIR = os.path.join(PAPER_FIGS_DIR, "repro_out")
DEFAULT_DATA_DIR = os.path.join(REPRO_OUT_DIR, "data")


def generator_arg_parser(description, default_out_name):
    p = argparse.ArgumentParser(description=description)
    p.add_argument("--data-dir", default=DEFAULT_DATA_DIR,
                   help="directory written by repro_collect.py (default: %(default)s)")
    p.add_argument("--out", default=os.path.join(REPRO_OUT_DIR, default_out_name),
                   help="output file (default: %(default)s)")
    return p


def require_dats(data_dir, entry_sizes, kinds=("setup", "stash")):
    """Exit with a hint if repro_collect.py has not produced the needed .dat files."""
    for eb in entry_sizes:
        for kind in kinds:
            path = os.path.join(data_dir, f"{kind}-measure-{size_tag(eb)}.dat")
            if not os.path.exists(path):
                sys.exit(f"error: {path} not found; run repro_collect.py first")


def run_figure_script(script, data_dir, out_file):
    """Run an existing paper_figs figure script with data_dir (holding the .dat
    files) as its working directory."""
    out_file = os.path.abspath(out_file)
    os.makedirs(os.path.dirname(out_file), exist_ok=True)
    cmd = [sys.executable, os.path.join(PAPER_FIGS_DIR, script), out_file]
    print("Running", " ".join(cmd), "in", data_dir)
    subprocess.run(cmd, cwd=data_dir, check=True)
    print("Wrote", out_file)
