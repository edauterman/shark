# Reproducing the evaluation

This guide covers how to reproduce the paper's evaluation results:

| Result | Generator (in `paper_figs/`) | Output |
|---|---|---|
| Block store cost table (`tab:block`) | `repro_table_block.py` | `repro_out/block-table.tex` |
| Prior-work comparison (`fig:prior-work`) | `repro_table_prior_work.py` | `repro_out/prior-work-table.tex` |
| Page templates (`tab:templates`) | `repro_table_templates.py` | `repro_out/templates-table.tex` |
| Scaling: data size vs. core-seconds | `repro_fig_core_seconds.py` | `repro_out/scale-block-store.pgf` |
| Scaling: data size vs. server-server comm | `repro_fig_comm.py` | `repro_out/scale-block-store-comm.pgf` |
| Figure 9 left: stash size trade-off | `repro_fig_stash_tradeoff.py` | `repro_out/compute-vs-comm.pgf` |
| Figure 9 right: Shark vs. linear scan | `repro_fig_linear_scan.py` | `repro_out/scale-block-store-with-dpf.pgf`, `repro_out/dpf-legend.pgf` |
| Page-load table (`tab:pageload`) | `repro_table_pageload.py` | `repro_out/pageload/pageload-table.tex` |

The first seven come from the block store experiments (Part 1). The page-load table needs the full web deployment and a browser (Part 2).

All experiments run on AWS EC2 in `us-east-1`, on `i3en.24xlarge` instances (about $10.85/hour each on demand; check current pricing). Running them costs real money, as the cost estimates below show.

## Prerequisites

These apply to both parts.

- **AWS credentials** that boto3 can find (environment, `~/.aws/`, or an instance role). They need permission to launch, describe, stop and terminate EC2 instances in `us-east-1`. Part 2 also needs read access to the S3 bucket `lightwebdata`, which holds the web data sets. Check with `aws sts get-caller-identity`.
- **vCPU quota.** Each cluster is 3 × `i3en.24xlarge` (96 vCPUs each, so 288 per cluster). The quota is "Running On-Demand Standard (A, C, D, H, I, M, R, T, Z) instances". Part 1 with 3 clusters needs 864 vCPUs; Part 2's private deployment needs 24 machines (2,304 vCPUs). The default quota is likely lower, so request an increase first. To check:
  ```
  aws service-quotas get-service-quota --region us-east-1 --service-code ec2 \
      --quota-code L-1216C47A --query Quota.Value
  ```
- **Your EC2 key pair (required).** Fill in `scripts/config/aws_key.json`. It is the one place the scripts get the SSH key from, and it ships with placeholders, so the scripts refuse to run until it is filled in:
  ```
  {
  "keyname": "<name of your EC2 key pair in us-east-1>",
  "secret_key_path": "<path to its private key, e.g. ~/.ssh/my-key.pem>"
  }
  ```
  The scripts use this key to log in to the instances.
- **`scripts/config/ec2.json`:** region, AMIs, instance types and security group (`security`). Set `security` to a security group in your account that allows SSH from your machine, traffic between the instances, and (for Part 2) TCP 9990–9995 from the browser's machine.
- **GitHub access from the instances.** Each instance runs `git clone git@github.com:edauterman/shark.git` and builds the code there, so:
  - The instances run the repository's default branch (`main`) as it is on GitHub, not your local working tree. Push any Go changes before running.
  - The instances need an SSH key that can read the repository. `repro_collect.py` forwards a dedicated deploy key (`--git-key`, default `~/.ssh/lightweb_deploy_key`, no passphrase) through its own ssh-agent, so your personal keys are never exposed to the instances. Check it with `ssh -i ~/.ssh/lightweb_deploy_key -o IdentitiesOnly=yes -T git@github.com`. `--git-key none` forwards your own ssh-agent instead, which is what the scripts in `scripts/` do when run directly.
  - If you clone from a fork, change the clone URL in `scripts/runExperiment.py`, `scripts/runWebServers.py` and `scripts/runPlaintextServers.py`.
- **Python (local):** a virtual environment at `scripts/expenv` with `boto3` and `tqdm`. It runs the EC2 orchestration:
  ```
  python3 -m venv scripts/expenv
  scripts/expenv/bin/pip install boto3 tqdm
  ```
  `repro_collect.py` uses it automatically if it exists.
- **Go** is installed on the instances during setup. Locally you need it only for the Part 2 proxies.

## Part 1: block store results

Everything in Part 1 runs from `paper_figs/`. There are two steps:

1. **Collect** (`repro_collect.py`): run the experiments on EC2 and write the measurements to `repro_out/data/`.
2. **Generate** (the `repro_fig_*.py` and `repro_table_*.py` scripts): read `repro_out/data/` and write each figure or table. These run locally in seconds, need no AWS access, and can run in any order.

### Step 1: collect

Do these in order.

**1. Smoke test (~7 min, ~$4, 1 cluster).**
```
cd paper_figs
python3 repro_collect.py --smoke --on-finish terminate
```
This launches one cluster, runs one 2 GB Refresh and one 2 GB Get with 32 KB blocks, writes `repro_out/smoke/`, prints what it measured, and terminates the instances. It must end with `smoke check: OK`. That confirms provisioning, setup, WAN emulation, both Go binaries, log parsing, and collection of follower byte counts.

**2. Dry run (free).**
```
python3 repro_collect.py --run --clusters 3 --dry-run
```
This prints the per-cluster split of runs and time estimates, and launches nothing.

**3. Full run.**
```
tmux        # so a dropped SSH session doesn't interrupt the run
python3 repro_collect.py --run --clusters 3 --on-finish terminate
```

#### What it runs

44 runs, one job per (run type, data size):

| Runs | `runExperiment.py` call | Used by |
|---|---|---|
| Refresh, 32 KB blocks, 2 GB … 32 TB (powers of 2) and 50 TB (16 runs) | `benchDBSizes(entrybytes_list=[32768], dbgb_list=[g])` | both scaling figures, Figure 9 (both panels), `tab:block`, `fig:prior-work`, `tab:templates` |
| Get with a 10·√n stash, 32 KB blocks, same 16 sizes, each on a 1 GB DB padded to that size | `benchStashSizesPadded(dbgb_list=[g])` | same as above |
| Refresh, 1 KB blocks, 8745 GB | `benchDBSizes(entrybytes_list=[1024], dbgb_list=[8745])` | `tab:block` (Metadata column), `tab:templates` |
| Get, 1 KB blocks, 8745 GB (stash 935 MB = 957,440 entries) | `benchStashSizesPadded1KB(dbgb=8745)` | `tab:block` (Metadata column), `tab:templates` |
| Stash sweep on 50 TB: 10·√n·(1 + i/4), i = −3…7, skipping i = 0, which the Get run above covers (10 runs) | `benchStashSizesPaddedVaried(offsets=[i])` | Figure 9 left |

Each experiment runs once, even when several outputs use it.

#### Time and cost

Refresh dominates: the 1 KB / 8745 GB Refresh alone takes about 6.5 hours and the 32 KB / 50 TB Refresh about 4 hours. Each cluster also takes ~6 minutes to launch and set up.

| Plan | Wall clock | Cost |
|---|---|---|
| Smoke test | ~7 min | ~$4 |
| Full run, 1 cluster | ~16–19 h | ~$530–630 |
| Full run, 3 clusters | ~6.5 h (the 1 KB Refresh is the floor; more clusters don't help) | ~$530–630 |
| `--only table` (4 runs), 1 cluster | ~10.5 h | ~$350 |
| `--only figures` (42 runs), 1 cluster | ~10–13 h | ~$330–430 |

Each cluster shuts down as soon as its own jobs finish, so cost tracks total work rather than clusters × wall clock. `--dry-run` prints the estimates for any combination of options.

#### Options

- `--clusters N` splits the runs across N clusters that run at the same time.
- `--only figures` or `--only table` runs only what those outputs need. `--sizes GB ...` restricts the figure data sizes (default: 2 GB … 32 TB, and 50 TB).
- `--on-finish stop|terminate|keep` sets what each cluster does with its instances when its jobs end or fail. The default, `stop`, leaves stopped instances that still bill for their EBS root volumes and that the next `--run` doesn't reuse. `terminate` is recommended.
- `--reuse-cluster` uses instances that are already running and set up, instead of launching new ones.
- `--az ZONE` sets the availability zone for all instances (default `us-east-1b`). If that zone has no `i3en.24xlarge` capacity, try another. `--az config` uses `placement` from `ec2.json` as is.

#### Notes

- **Instance names.** Each cluster gets its own EC2 Name tags (`shark-c<i>-leader`, `shark-c<i>-follower-1`, `shark-c<i>-follower-2`) and machines file (`scripts/config/machines_c<i>.json`). Stop and terminate act on every running instance with a matching name, so make sure nothing else in the account uses these names. With `--reuse-cluster` and one cluster, the names are `shark-leader`, `shark-follower-1` and `shark-follower-2`.
- **One availability zone per cluster.** Servers talk over private IPs and each cluster sits in one AZ, so traffic between them is free. Don't split a cluster across AZs: a 50 TB Refresh moves about 55 TB between the servers, which would cost about $1,100 in cross-AZ transfer.
- **WAN emulation.** Every machine runs `scripts/network/wan.sh` (2.5 ms delay, 10 GBps rate limit). Setup applies it, and `--reuse-cluster` reapplies it, because `tc` rules don't survive an instance stop.
- **Logs.** Each cluster writes `scripts/logs/repro_<all|figures|table>_c<i>_<time>.log`. Console lines are prefixed `[c0]`, `[c1]`, ….
- **Shutdown and cleanup.** Each cluster shuts its instances down when its jobs finish, when a job or setup fails, and on Ctrl-C, SIGHUP or SIGTERM. Nothing shuts them down if the machine running `repro_collect.py` dies or the process is killed with `kill -9`. Afterwards, check the EC2 console for running `shark-c*` instances.
- **If a cluster fails,** the others keep going, and at the end `repro_collect.py` lists the failed clusters and the logs of the ones that finished. Rerun the missing part (e.g. with `--only` or `--sizes`), then rebuild the data from all the logs:
  ```
  python3 repro_collect.py --log logs/repro_all_c0_<time>.log --log ... --log <rerun log>
  ```
  `--log` paths may be relative to `scripts/`. If two logs contain the same run, the later one wins. Each collect rewrites `repro_out/data/`, so if you ran `--only figures` and `--only table` separately, finish with one `--log … --log …` call that lists all the logs.

#### Cheaper partial runs from the paper's logs

The logs behind the published numbers are not in this repository. If you have them in `scripts/` (the file names are in `DEFAULT_*_SOURCES` in `repro_common.py`), three more modes are available:

- `python3 repro_collect.py` with no options rebuilds `repro_out/data/` from those logs in about a second, with no EC2.
- `--get-only` reruns only the 27 Get runs, across `--clusters` (~35 min and ~$60 on 3 clusters). It takes Refresh times from the paper's logs plus the measured cost of dummy stash tag generation, a step of Refresh that those logs don't include (see `--dummy-tags`). It writes `repro_out/get_only/` and per-cluster logs `scripts/logs/repro_getonly_c<i>_<time>.log`. To rebuild from those logs later without EC2, use `--get-only-log LOG ...`.
- `--dummy-tags` times only the dummy stash tag generation, on one cluster with no DB (~18 min, ~$10), and adds it to each logged Refresh time. It uses the 10·√n stash size for each data size, runs 3 repetitions (`--dummy-tags-reps`) and keeps the slowest. It adds the time until both followers finish and assumes no overlap with the rest of Refresh, so the result is an upper bound. It writes `repro_out/dummytags/`. Use `--dummy-tags-log LOG` to rebuild from its log without EC2.

To generate outputs from one of these directories without overwriting the default outputs, pass both `--data-dir` and `--out` to each generator, e.g.:
```
D=repro_out/get_only
python3 repro_table_block.py --data-dir $D --out $D/block-table.tex
```

### Step 2: generate

```
cd paper_figs
python3 repro_table_block.py
python3 repro_table_prior_work.py
python3 repro_table_templates.py
python3 repro_fig_core_seconds.py
python3 repro_fig_comm.py
python3 repro_fig_stash_tradeoff.py
python3 repro_fig_linear_scan.py
```

Each script reads `repro_out/data/` (or `--data-dir`) and writes the output listed in the table at the top (or `--out`). If the files it needs are missing, it says so. `repro_out/data/sources.txt` lists the log each data point came from.

| Script | Reads | Wraps |
|---|---|---|
| `repro_table_block.py` | `setup-`/`stash-measure-{32KB,1KB}.dat` | (writes LaTeX itself, via `parse.py`) |
| `repro_table_prior_work.py` | `setup-`/`stash-measure-32KB.dat` | (writes LaTeX itself) |
| `repro_table_templates.py` | `setup-`/`stash-measure-{32KB,1KB}.dat` | (writes LaTeX itself) |
| `repro_fig_core_seconds.py` | `setup-`/`stash-measure-32KB.dat` | `scale-block-store.py` |
| `repro_fig_comm.py` | `setup-`/`stash-measure-32KB.dat` | `scale-block-store-comm.py` |
| `repro_fig_stash_tradeoff.py` | `setup-measure-32KB.dat`, `vary-stash-measure-32KB.dat` | `compute-vs-comm.py` |
| `repro_fig_linear_scan.py` | `setup-`/`stash-measure-32KB.dat` | `scale-block-store-with-dpf.py`, `dpf-legend.py` |

The generated tables have no `\caption`; the captions are in the paper source.

#### How the numbers are computed

Here n is the number of blocks, ℓ the block size and m the number of stash entries.

- Core-seconds per query = (Refresh time / m + median Get time) × 3 machines × 96 cores.
- Offline (Refresh) comm per query = n·ℓ / m.
- Online comm per query = the leader's "Bytes sent per query" plus both followers' per-query bytes. Runs log the follower bytes (`Follower <i> per-query bytes: N`). For logs that don't have them, `parse.py` falls back to constants (225,637 + 225,569 B for 32 KB blocks, 10,440 × 2 B for 1 KB).
- Linear-scan core-seconds = data size / 17,971 MBps, the memory bandwidth measured on `i3en.24xlarge`.
- Sizes use binary units (1 MB = 2²⁰ B, 1 TB = 2⁴⁰ B).

**`fig:prior-work`** is at 50 TB of 32 KB blocks (n = 1,677,721,600, m = 409,600). Only Shark's CPU cell is measured: (Refresh / m + median Get) × 288 cores, the same number as the 50 TB point in the core-seconds figure. The other cells are analytical:
- Linear-scan PIR CPU = data size / bandwidth (`--mem-mbps`, default 17,971; `--ssd-mbps`, default 1,834).
- Shark RAM = the leader's Refresh permutation, 8(n+m) B = 12.5 GiB, plus 3 servers × 2 replicated stash shares × mℓ = 75 GiB, plus each follower's tag-to-index map over all n+m locations (Go `map[uint64]int`), 2 × 42.9 GiB. The total is 173.4 GiB = 0.17 TB. The map costs 27.46 B per entry, measured with `cmd/mapmem` under Go 1.23.5 (the version the instances install). Override it with `--addrmap-bytes-per-entry`, or re-measure with `--measure-addrmap` (~10 s).
- Shark SSD = 2(n+m)ℓ = 100 TB (the leader's DB and follower 2's shuffled copy).
- Ren et al. client storage = 160 GB, taken from their paper (`--rms24-client-gb`).

**`tab:templates`** models a deployment of 3 metadata clusters (1 KB blocks, 8745 GB) and 5 data clusters (32 KB blocks, 50 TB), each 3 machines (`--metadata-clusters`, `--data-clusters`). A page load makes R rounds of one request to every cluster: Small R = 1, Medium 17, Large 30 (`--templates Small=1 Medium=17 Large=30`), which gives 3/5, 51/85 and 90/150 metadata/data requests.
- Per-request time and comm come from the `tab:block` columns.
- Machine-seconds are summed over requests × 3 machines. Cost is machine-seconds × $10.848/hour (`--price-per-hour`).
- Page weight is data requests × 32 KB.
- Client bytes per request were measured with `cmd/clientbytes`, which runs the real client query and reply encodings: 208 B up; 2,425 B (1 KB blocks) and 73,820 B (32 KB blocks) down. `--measure-client` re-measures them.

#### Plotting requirements

The table generators need only the Python standard library. The figure scripts use `custom_style.py`, which needs:
- `matplotlib`, `numpy` and `brewer2mpl`. `brewer2mpl` needs `pkg_resources`, i.e. `setuptools<81` on recent Pythons.
- a `tufte` module that provides `tuftestyle()`. The `tufte` package on PyPI does not provide it.
- `pdflatex`, because `custom_style.py` uses matplotlib's pgf backend, which runs LaTeX to measure text even for `.pgf` output. On Ubuntu 24.04, `sudo apt-get install --no-install-recommends texlive-latex-base texlive-fonts-recommended cm-super texlive-pictures` is enough.

The figures are written as `.pgf` by default, for `\input` in the paper. `--out` accepts any extension matplotlib supports (e.g. `.pdf` for a quick look); the legend file follows `--out`'s extension.

## Part 2: page-load table (`tab:pageload`)

The page-load table compares Shark ("private") with a non-private baseline, loading real pages from two sites (`webmd`, `mitnews`) in a browser. There are three pieces:

| Step | Tool | What it does |
|---|---|---|
| Deploy | `scripts/web_deploy.py` | launches the servers, loads a site's data, tears them down |
| Measure | `paper_figs/repro_pageload_measure.py` | loads each URL in a browser through the local proxy and records timings and the proxy's counters |
| Table | `paper_figs/repro_table_pageload.py` | turns the records into `tab:pageload` |

### Deployments and cost

| Deployment | Machines | On-demand price |
|---|---|---|
| Private: 3 metadata + 5 data clusters, each 3 × `i3en.24xlarge` | 24 | ~$260/hour |
| Baseline: 5 servers | 5 | ~$54/hour |

Each site needs one `load` (downloading its data from S3 and starting the servers) before it can be measured. Measuring takes minutes per site; with the defaults (1 warm-up + 5 runs per URL, 3 URLs per site), a private page load takes about 5–20 s. Setup dominates the cost, so tear down as soon as both sites are measured.

The two deployments use separate machines files (`scripts/config/machines_web_{private,baseline}.json`) and instance names, so they can run at the same time:
- Private: `leader-<i>`, `follower1-<i>`, `follower2-<i>` (data clusters) and `leader-metadata-<i>`, `follower1-metadata-<i>`, `follower2-metadata-<i>` (metadata clusters).
- Baseline: `baseline-leader-<i>`.

Make sure nothing else in the account uses these names.

The data sets:
- Private: `scripts/config/data_<site>_5.json`, which names the S3 prefix and the database sizes.
- Baseline: S3 `raw_data/compressed_data_<site>.zip`.

### Steps

Run these from `scripts/`. The machine that runs the browser must be able to reach TCP ports 9990–9995 on the servers' public addresses (allowed by the security group `security` in `config/ec2.json`).

```bash
# Baseline (no privacy): 5 machines
expenv/bin/python web_deploy.py baseline up
expenv/bin/python web_deploy.py baseline load --site webmd
expenv/bin/python web_deploy.py baseline servers-json      # -> config/pageload_servers_baseline.json
go run ../cmd/plaintext_proxy -servers config/pageload_servers_baseline.json   # leave running in another terminal
python3 ../paper_figs/repro_pageload_measure.py --system baseline --site webmd
expenv/bin/python web_deploy.py baseline load --site mitnews
python3 ../paper_figs/repro_pageload_measure.py --system baseline --site mitnews
expenv/bin/python web_deploy.py baseline teardown

# Private (Shark): 24 machines
expenv/bin/python web_deploy.py private up
expenv/bin/python web_deploy.py private load --site webmd
expenv/bin/python web_deploy.py private servers-json       # -> config/pageload_servers_private.json
(cd .. && go build -o /tmp/shark_proxy ./cmd/proxy)
P="/tmp/shark_proxy -rounds 17 -max-batches 1 -servers $PWD/config/pageload_servers_private.json"
python3 ../paper_figs/repro_pageload_measure.py --system private --site webmd --proxy-cmd "$P"
expenv/bin/python web_deploy.py private load --site mitnews
python3 ../paper_figs/repro_pageload_measure.py --system private --site mitnews --proxy-cmd "$P"
expenv/bin/python web_deploy.py private teardown

# Table (local, no EC2)
python3 ../paper_figs/repro_table_pageload.py   # -> repro_out/pageload/pageload-table.tex
```

For the private system, the measurement script starts the proxy itself (`--proxy-cmd`) and restarts it before every page load.

`web_deploy.py` also has:
- `ips`, which prints the instances' addresses, and `stop`, which stops the instances without terminating them.
- `--dry-run`, which prints the steps without doing them.
- `--az ZONE` (default `us-east-1b`).

### Client network link

The paper's client link is 50 ms RTT and 100 Mbps. The servers already run `network/wan.sh` (2.5 ms, 10 GBps on all their traffic). Also shape the link between the proxy and each server, on both ends, with `scripts/network/shape_link.sh`. It gives each peer its own netem queue (25 ms each way, 100 Mbit) and leaves other traffic alone, so server-to-server links keep the `wan.sh` setting. It handles up to 15 peers.

```bash
# on each server leader (the proxy talks only to leaders), from ~/shark/scripts:
bash network/shape_link.sh ens5 25ms 100mbit "rate 10GBps delay 2.5ms" <proxy public IP>
# on the browser/proxy machine, from scripts/, listing every server leader:
bash network/shape_link.sh <iface> 25ms 100mbit none <server public IP>...
bash network/shape_link.sh <iface> clear     # afterwards
```

The servers see the proxy at the browser machine's public IP; check with `ss -tn` on a server. Restarting the servers with `load` keeps the shaping, but new instances need it again.

### Measuring

Both proxies are HTTP forward proxies on `127.0.0.1:8888`. They don't support `CONNECT`, so pages are loaded over `http://`. Each proxy also serves per-page counters on `127.0.0.1:8889` (`-stats-addr`; `GET /stats`, `POST /reset`), which the measurement script reads.

`repro_pageload_measure.py` has two modes:
- **Automated (default)** uses Playwright Firefox, headless unless `--headed`. Install it once with `pip install playwright && python -m playwright install firefox && sudo python -m playwright install-deps firefox`. Each run gets a fresh browser context, so nothing is cached, and Firefox's HSTS preload list and HTTPS-only modes are turned off so that `http://` pages load through the proxy. For each run, the script waits until the proxy is idle (`--quiet`, default 1 s), resets the counters, loads the page, waits for idle again, and reads the counters.
- **Manual (`--manual`)** works with any browser set to proxy through `127.0.0.1:8888`. The script prompts for each load and prints a DevTools console snippet that copies the timings to paste back.

Options for both modes:
- `--runs` (default 5) and `--warmup` (default 1) per URL.
- `--site webmd|mitnews|all`, or `--url URL` for specific pages.
- `--out`. By default, records are appended to `repro_out/pageload/<system>.jsonl`.
- `--screenshots last|all|none` (automated mode). The default saves a full-page PNG of each URL's last measured run to `repro_out/pageload/screenshots/<system>/`. Screenshots are taken after the counters are read, so they don't affect the measurements.

**Private system: one fixed batch per page view.** With `-max-batches 1`, each page view gets exactly one batch of 17 rounds (`-rounds 17`, the "medium" template). Every round sends 3 metadata and 5 data queries, with dummy queries filling unused slots, so every page produces the same traffic pattern: 51 metadata and 85 data queries. The batch starts at the page's first request and always runs all 17 rounds. Requests still pending when the batch ends, and any later requests, get an empty reply.

**Which resources count.** A URL is in Shark's database if it appears in the site's `url_assignments.pkl` (S3 `5_shards_*_compressed_<site>/`), exported as `repro_out/pageload/lightweb_urls_<site>.json.gz` (57,986 webmd and 36,128 mitnews URLs). The proxy logs every request (URL, start and end time, bytes returned), and the script classifies each one as delivered, in the database but not delivered within the batch, or not in the database. Each record contains all three counts and URL lists.

**Timings and counters in each record:**
- **First render:** first-contentful-paint, from navigation start.
- **Page load (last render):** the time when the browser has drawn the last resource the proxy delivered, from navigation start. It's defined the same way for both systems; for the private system, only resources in the database count. It is measured inside the page (`repro_pageload_render.py`):
  - A script that runs before the page's own code records every animation frame, element load events (plus `img.decode()` for images), and font `loadingdone` events.
  - Each delivered resource is finished when the browser is done with it: the page HTML when parsing ends (`domInteractive`); other resources at the later of `responseEnd` and the element's load or decode event; fonts at the next font `loadingdone` after that.
  - A resource counts as rendered at the first animation frame that starts at or after its finish time. The HTML never counts before first-contentful-paint. Page load is the latest of these render times.
  - Requests that never render in the page are left out and listed in `render_not_page_resources`: requests the page didn't make itself (the favicon), and icons and manifests declared with `<link rel=...>`.
  - `last_render_viewport_s` also leaves out images below the first 1280×720 viewport.
  - `render_items` gives the per-resource breakdown (URL, kind, finished, rendered, in viewport). If there's a long gap between animation frames, which makes the render times imprecise, the script prints a note.
- **Other page-load definitions:**
  - `page_load_s`: `loadEventEnd` for the baseline; for the private system, the end of the round in which the proxy delivered the last resource in the database.
  - `browser_load_event_s` (private): the browser's load event. When a page needs resources that aren't in the database, this waits for their empty replies at the end of the batch.
- **Up/Down:** client↔server bytes the proxy counted during the load. For the private system these are the encrypted queries and replies: about 28 KB up and 6,248 KiB down per page, the same for every page.
- **Goodput** (private): useful queries / total queries in the batch.

The script warns when a private page ran more or fewer than one batch, when a page has no first-contentful-paint, and when a page is nearly empty (which usually means the proxy couldn't fetch it; the baseline proxy answers a missing file with an empty page).

### Table

`repro_table_pageload.py` reads `repro_out/pageload/baseline.jsonl` and `private.jsonl`. It drops warm-up runs, failed runs, and runs without the chosen page-load field. Each cell is the median per system and URL.
- `--page-load last-render|last-render-viewport|load-event|last-delivery` picks the page-load definition (default `last-render`).
- `--last N` uses only each URL's last N runs, so older runs in the same files can be ignored.
- `--redact` shows news.mit.edu as `news.<university>.edu` and article paths as `/<redacted-for-blind-review>`, as in the submitted paper.

The ranges of private ÷ baseline (page-load time and download) are printed to stderr, along with notes about missing runs or unusual batches.

## Comparing with the paper

The code has been updated since the runs behind the published numbers, so freshly measured times and byte counts will differ somewhat from the paper. Apart from that, these differences between the generated outputs and the published ones are expected:

**`tab:block`**
- Data column, Get offline time: the paper has 32.4 ms. The pipeline computes 33.4 ms (Refresh time / m = 13,674 s / 409,600), which agrees with the paper's own total (480.2 = 446.8 + 33.4), so 32.4 is a typo.
- Metadata column, stash size m: the paper has 957,580; the pipeline uses 957,440. The run used a 935 MB stash = 957,440 entries, because the stash size is rounded down to whole MB (10·√n = 957,591).
- Metadata column, Get online comm: the paper has 88 KB; the measured value is 57 KB (37,170 B leader + 20,880 B followers).

**Figures**
- Figure 9 left includes the offline cost (Refresh time / m) in every point. The published panel left it out, because of a bug in `compute-vs-comm.py` that has since been fixed, so the points sit higher, small stashes the most. The star uses the same 50 TB Get run as Figure 9 right and `tab:block`.
- The comm figures take online comm from the logs (922.5 KB per query); the published figures used 924.3 KB from an earlier run. Both show as 0.9 MB.

**`fig:prior-work`**
- Shark RAM is 0.17 TB rather than the paper's 0.09 TB, because the model includes the followers' tag-to-index maps.

**`tab:templates`**
- Small download: 368 KB rather than 322 KB. 17× and 30× the per-round value give the paper's Medium and Large exactly, so 322 is stale.
- Large cost: $1.196 rather than $1.120.
- Online comm: 4.67/79.40/140.12 MB rather than 4.76/80.90/147.93 MB, because the paper used 88 KB per metadata query (see `tab:block` above).
- Page weight and machine-seconds can differ in the last digit from rounding.

**`tab:pageload`**
- Private download is about 6,248 KiB per page (85 × 73,820 B + 51 × 2,425 B), against the paper's 6,001 KB. Replies are rerandomized, so the shares are uniformly random and gob encodes them in more bytes. Upload is 28 KB (136 × 208 B), as in the paper.
- Latency depends on where the browser runs; a browser in `us-east-1` gives lower numbers than a remote laptop.
