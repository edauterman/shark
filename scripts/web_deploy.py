"""Deploy the web servers for the page-load measurements (tab:pageload).

A thin command line over runWebServers.py (private system) and
runPlaintextServers.py (no-privacy baseline).  Run from scripts/ with the
experiment venv:

    expenv/bin/python web_deploy.py private up                   # launch + set up 24 machines
    expenv/bin/python web_deploy.py private load --site webmd    # fetch data, start servers
    expenv/bin/python web_deploy.py private servers-json         # -> config/pageload_servers_private.json
    ... measure webmd (paper_figs/repro_pageload_measure.py) ...
    expenv/bin/python web_deploy.py private load --site mitnews  # same machines, other site
    ... measure mitnews ...
    expenv/bin/python web_deploy.py private teardown             # or: stop

    expenv/bin/python web_deploy.py baseline up|load --site S|servers-json|stop|teardown

Private: 3 metadata clusters + 5 data clusters, 3 x i3en.24xlarge each (24
machines, ~$260/hour on demand).  Baseline: 5 machines (~$54/hour).  The two
deployments use separate instance names and machines files, so both can run
at once.  `servers-json` writes the -servers file for cmd/proxy or
cmd/plaintext_proxy with the leaders' public addresses.  The security group
(config/ec2.json "security") must let the browser's machine reach TCP
9990-9995.

Nothing here runs on import; --dry-run prints the steps without doing them.
"""

import argparse
import json
import os
import sys

SCRIPTS_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(SCRIPTS_DIR), "paper_figs"))

SITES = ("webmd", "mitnews")
MACHINES = {"private": "config/machines_web_private.json",
            "baseline": "config/machines_web_baseline.json"}
SERVERS_JSON = "config/pageload_servers_%s.json"
BASELINE_PREFIX = "baseline-"
DEFAULT_AZ = "us-east-1b"


def module_for(system, args):
    """Import and configure runWebServers / runPlaintextServers."""
    from repro_common import ec2_config_with_az
    if system == "private":
        import runWebServers as m
    else:
        import runPlaintextServers as m
        m.INSTANCE_PREFIX = BASELINE_PREFIX
    m.MACHINES_FILE = MACHINES[system]
    # One AZ for every machine (ec2.json's "default" lets EC2 spread them).
    m.EC2_PROPERTIES_FILE = ec2_config_with_az(None if args.az == "config" else args.az)
    if not os.path.exists(m.MACHINES_FILE):  # get_ips() reads it before writing it
        with open(m.MACHINES_FILE, "w") as f:
            f.write("{}")
    return m


def set_site(system, m, args):
    if args.site is None:
        sys.exit("error: load needs --site webmd or --site mitnews")
    if system == "private":
        m.DATA_CONFIG_FILE = f"config/data_{args.site}_5.json"
        cfg = json.load(open(m.DATA_CONFIG_FILE))
        return f"data config {m.DATA_CONFIG_FILE} (S3 prefix {cfg['s3_prefix']})"
    # The baseline serves one site directory, unzipped from S3 raw_data/<dir>.zip.
    m.DBDIR = args.baseline_dbdir or f"/fasttmp0/compressed_data_{args.site}"
    return f"baseline directory {m.DBDIR} (from S3 {m.S3PREFIX}{os.path.basename(m.DBDIR)}.zip)"


def servers_json(system, m, out):
    machines = json.load(open(m.MACHINES_FILE))
    try:
        if system == "private":
            s = {"data": ["http://" + machines["leader-%d_ip_addr" % i] for i in range(m.SHARDS)],
                 "metadata": ["http://" + machines["leader-metadata-%d_ip_addr" % i]
                              for i in range(m.METADATA_SHARDS)]}
        else:
            s = {"baseline": ["http://%s:%d" % (machines["leader-%d_ip_addr" % i], 9990 + i)
                              for i in range(m.SHARDS)]}
    except KeyError as e:
        sys.exit(f"error: {m.MACHINES_FILE} has no {e}; run 'up' (or get_ips) first")
    with open(out, "w") as f:
        json.dump(s, f, indent=1)
    print(f"Wrote {out}:\n{json.dumps(s, indent=1)}")
    return s


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("system", choices=["private", "baseline"])
    p.add_argument("action", choices=["up", "load", "servers-json", "ips", "stop", "teardown"],
                   help="up: launch + set up machines; load: download a site's data and (re)start "
                        "the servers; servers-json: write the proxy's -servers file; ips: refresh "
                        "the machines file (e.g. after a stop/start); stop/teardown: stop or "
                        "terminate the instances")
    p.add_argument("--site", choices=SITES, help="with load: which site's data to serve")
    p.add_argument("--baseline-dbdir", metavar="DIR",
                   help="baseline only: directory to serve (default /fasttmp0/compressed_data_<site>)")
    p.add_argument("--az", default=DEFAULT_AZ,
                   help="availability zone for all instances (default: %(default)s; 'config' uses ec2.json)")
    p.add_argument("--git-key", default=os.path.expanduser("~/.ssh/lightweb_deploy_key"),
                   help="with up: key the instances clone the repo with, via a dedicated ssh-agent "
                        "('none' uses your own agent)")
    p.add_argument("--out", help="with servers-json: output file (default config/pageload_servers_<system>.json)")
    p.add_argument("--dry-run", action="store_true", help="print the steps, do nothing")
    args = p.parse_args()
    os.chdir(SCRIPTS_DIR)

    m = module_for(args.system, args)
    plan = {"up": ["provision", "get_ips", "setup_all"],
            "load": ["download_to_leaders", "start_all_web_servers"],
            "servers-json": [], "ips": ["get_ips"],
            "stop": ["stop"], "teardown": ["teardown"]}[args.action]
    site_note = set_site(args.system, m, args) if args.action == "load" else ""
    n = 3 * (m.SHARDS + m.METADATA_SHARDS) if args.system == "private" else m.SHARDS
    print(f"{args.system}: {args.action} ({n} machines, machines file {m.MACHINES_FILE}, "
          f"EC2 config {m.EC2_PROPERTIES_FILE}){' - ' + site_note if site_note else ''}")
    for step in plan:
        print(f"  {step}()")
    if args.action == "servers-json":
        print(f"  write {args.out or SERVERS_JSON % args.system}")
    if args.dry_run:
        return

    if args.action == "servers-json":
        servers_json(args.system, m, args.out or SERVERS_JSON % args.system)
        return
    from repro_common import git_key_agent
    git_key = None if args.git_key.lower() == "none" else args.git_key
    with git_key_agent(git_key if args.action == "up" else None):
        for step in plan:
            getattr(m, step)()
            sys.stdout.flush()
    if args.action in ("up", "ips"):
        servers_json(args.system, m, SERVERS_JSON % args.system)
    if args.action == "load":
        print("Servers starting.  Large stashes take a few minutes to set up; the proxy "
              "fails to connect until they're listening.")


if __name__ == "__main__":
    main()
