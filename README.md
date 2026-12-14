# Shark

This repository contains the code for "Metadata-Private Access to a Terabyte-Scale Web Archive" by Emma Dauterman, Henry Corrigan-Gibbs, and Nickolai Zeldovich (USENIX Security'27).

> **Warning:** This code is a research prototype and has not received careful code review. It is intended for academic experimentation only and should not be used in production.

Shark is a private web browsing system. Its core is an oblivious block store that lets clients privately fetch data blocks. The repository is organized with the following main components:

- `cmd/` — entry points: the `leader`/`follower` servers, the `proxy` web proxy for browsing, and `plaintext_proxy`/`leaky_proxy` baselines.
- `oram/` — the oblivious RAM protocol (client, leader, and follower logic).
- `dpf/`, `prf/`, `mpc/`, `share/`, `wrap/`, `rand/` — cryptographic building blocks: distributed point functions, PRFs, multiparty-computation primitives, secret sharing, encryption/key wrapping, and randomness.
- `filedb/`, `query/`, `hints/`, `codec/`, `params/` — the file-backed database, query client, precomputed hints, encoding, and system parameters.
- `net/`, `aesctrat/`, `utils/` — networking, fast AES-CTR, and shared utilities.
- `web/`, `webcmd/` — the browser-facing web client and its server commands.
- `crawl/`, `preprocess/` — Python tooling to crawl URLs and build the sharded database and hash tables.
- `plaintext_baseline/` — a non-private baseline server for comparison.
- `scripts/`, `paper_figs/` — experiment, deployment, and analysis scripts plus paper figures.

To reproduce the paper's results (block store figures and tables, and the page-load table), see [`EVAL_INSTRUCTIONS.md`](EVAL_INSTRUCTIONS.md).

## Running Shark in the browser

Browsing with Shark has three parts: build a database from a website, serve it from EC2, and point a browser at the local `proxy`. The deployment matches the paper: 5 data clusters and 3 metadata (hash table) clusters, each a leader plus two followers. The proxy expects exactly that layout: `SHARDS = 5` and `METADATA_SHARDS = 3` in `cmd/proxy/proxy.go`, and `NumShards = 5` in `params/params.go`.

### 1. Build the database

1. Mirror the site with `wget`. The directory layout `wget` writes (`<host>/<path>`) is what the preprocessing scripts and the proxy use as URL keys; a URL ending in `/` maps to `index.html`.
   ```
   mkdir data_mysite && cd data_mysite
   wget -r -nc --page-requisites https://example.com/
   ```
2. Edit `preprocess/common.py`:
   - `INPUT_DIR`: the mirror directory from step 1.
   - `NUM_SHARDS`: set to `5` to match the proxy.
   - `OUTPUT_DIR`, `SHARD_ASSIGNMENTS_FILE`, `URL_ASSIGNMENTS_FILE`, `OUTPUT_SHARD_FILES_DIR`, `METADATA_FILE`: where to write the outputs.
   - `HINTS_FILE`: a JSON object that maps a page URL to the resource URLs to prefetch with it, in the same `<host>/<path>` form (see `hints/mitnews.json`). Use `{}` for no hints.
3. Run the preprocessing scripts (they need the `zstandard` Python package):
   ```
   cd preprocess
   python assign_data.py        # packs compressed files into blocks -> shard_assignments.pkl, url_assignments.pkl
   python gen_shard_files.py    # -> shard_files/data_blocks_<i>, one per data shard
   python gen_metadata_file.py  # -> metadata (the hash table that maps URLs to blocks)
   ```
   Note two numbers from the output: the number of buckets per shard, which `assign_data.py` prints after the total input size, and the "Number of hash table entries" from `gen_metadata_file.py`.

### 2. Serve it on EC2

Before launching anything, fill in your EC2 key pair in `scripts/config/aws_key.json`: `keyname` (the key pair's name in AWS) and `secret_key_path` (the path to its private key). It ships with placeholders, and the scripts refuse to run until it is filled in. Also set the security group (`security`) in `scripts/config/ec2.json` to one in your account.

The servers are launched with `scripts/web_deploy.py`, which reads the experiment config in `scripts/config/ec2.json`. See the page-load section of [`EVAL_INSTRUCTIONS.md`](EVAL_INSTRUCTIONS.md) for setup, cost (24 `i3en.24xlarge` instances, about $260/hour) and the full command list.

1. Upload the output directory to S3 with `scripts/s3/upload_to_s3.py` (edit the bucket, prefix and source directory at the bottom of the script).
2. Write `scripts/config/data_<site>_5.json`, using `scripts/config/data_webmd_5.json` as a template: `numentries` is the buckets per shard, `metadata_numentries` is the number of hash table entries, `entrylen` is 32768 (`BLOCK_SIZE`), `metadata_entrylen` is 1024 (`METADATA_BLOCK_SIZE`), and `s3_prefix` is the S3 prefix from the upload. `web_deploy.py` only accepts the sites listed in its `SITES` tuple (`webmd` and `mitnews`), so add a new site there.
3. From `scripts/`:
   ```
   expenv/bin/python web_deploy.py private up
   expenv/bin/python web_deploy.py private load --site <site>
   expenv/bin/python web_deploy.py private servers-json     # -> config/pageload_servers_private.json
   ```
   When you're done, run `expenv/bin/python web_deploy.py private teardown`.

### 3. Browse

Start the proxy on the browser's machine. It listens on port 8888.
```
go run ./cmd/proxy -servers scripts/config/pageload_servers_private.json -rounds 17
```
`-rounds` sets the request rounds per page (17 is the paper's "medium" template). Without `-servers`, the proxy uses the addresses compiled into `params/params.go`.

Browser setup for proxy for Firefox:

1. Manual proxy configuration 127.0.0.1 on port 8888. Also use it for HTTPS, so that no HTTPS requests bypass the proxy; the proxy refuses them, since it does not support `CONNECT`.
2. about:preferences#privacy "Don’t enable HTTPS-Only Mode"
3. Set network.stricttransportsecurity.preloadlist in about:config to false
4. Clear site data at about:preferences#privacy for HSTS
5. Enter all URLs with http://
6. Check whether a domain is on the HSTS preload list at https://hstspreload.org/

## AI use declaration

AI-based coding assistants were used to help write and edit portions of this codebase and its documentation. 

## License

Licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT license](LICENSE-MIT), at your option.

Some third-party code keeps its own license: files derived from the Go standard library in `aesctrat/` and `web/static/` are under Go's BSD license (`LICENSE-GO` in each directory), `aesctrat/` is also under its own MIT license (`aesctrat/LICENSE`), and other copied files carry their license in their headers.

## Citation

```bibtex
@inproceedings{shark,
  title     = {Metadata-Private Access to a Terabyte-Scale Web Archive},
  author    = {Dauterman, Emma and Corrigan-Gibbs, Henry and Zeldovich, Nickolai},
  booktitle = {36th USENIX Security Symposium (USENIX Security '27)},
  year      = {2027}
}
```
