import pickle
import networkx
import json
import hashlib
import os
# Input: json file of form {hash(url): [dependency_hashes]}
# Output: pickle file of form {hash(url): shard_id}

NUM_SHARDS = 1
BUCKET_SIZE = 2**20 # 1MB

def strip_url(url):
    return url.removeprefix("https://").removeprefix("http://")

def get_hash(url):
    return hashlib.sha256(strip_url(url).encode('utf-8')).hexdigest()

def get_directory_size(path):
    total_size = 0
    for dirpath, dirnames, filenames in os.walk(path):
        for f in filenames:
            fp = os.path.join(dirpath, f)
            # Skip broken symlinks
            if os.path.exists(fp):
                total_size += (os.path.getsize(fp) + 32 * 2)    # account for overhead of storing hash and end marker
    return total_size

def assign_to_shard(url, shard_id, shard_assignments, url_assignments, shard_total_sizes, shard_bucket_sizes):
    url_size = os.path.getsize(os.path.join("../crawl/crawl_data/blobs/", url)) + 32 * 2    # account for overhead of storing hash and end marker
    for bucket_id in range(len(shard_assignments[shard_id])):
        if shard_bucket_sizes[shard_id][bucket_id] + url_size <= BUCKET_SIZE:
            shard_bucket_sizes[shard_id][bucket_id] += url_size
            shard_assignments[shard_id][bucket_id].append(url)
            shard_total_sizes[shard_id] += url_size
            url_assignments[url] = (shard_id, bucket_id)
            return
    panic("No bucket found for URL")


with open("../crawl/crawl_data/deps.json", "rb") as f:
    hash_to_dependencies = json.load(f)

print(hash_to_dependencies)

total_bytes = get_directory_size("../crawl/crawl_data/blobs/")
print(f"Total bytes: {total_bytes}")
bytes_per_shard = int(total_bytes / NUM_SHARDS * 4.0 / 3.0 + 1) # overhead from shard assignment -- GUESS!!
print(f"Bytes per shard: {bytes_per_shard}")
buckets_per_shard = int(bytes_per_shard / BUCKET_SIZE * 4.0 / 3.0 + 1)   # first-fit packing overhead


# To assign to shards:
# 1. Create a graph of dependencies
# 2. Topologically sort the graph
# 3. Traverse in topological order and greedily assign to shards, first-fit packing for buckets

G = networkx.DiGraph()

# 1. Create a graph of dependencies
for digest, dependencies in hash_to_dependencies.items():
    G.add_node(digest)
    for dependency in dependencies:
        G.add_edge(digest, dependency)

# 2. Topologically sort the graph
topological_order = networkx.topological_sort(G)

# 3. Traverse in topological order and greedily assign to shards
shard_assignments = dict() # dictionary of form {shard_id: bucket_id -> [url_digests]}
for i in range(NUM_SHARDS):
    shard_assignments[i] = dict()
    for j in range(buckets_per_shard):
        shard_assignments[i][j] = []
shard_total_sizes = dict() # dictionary of form {shard_id: num_bytes}
for i in range(NUM_SHARDS):
    shard_total_sizes[i] = 0
shard_bucket_sizes = dict() # dictionary of form {shard_id: bucket_id -> num_bytes}
for i in range(NUM_SHARDS):
    shard_bucket_sizes[i] = dict()
    for j in range(buckets_per_shard):
        shard_bucket_sizes[i][j] = 0
url_assignments = dict() # dictionary of form {url_digest: (shard_id, bucket_id)}
for url in topological_order:
    if url not in url_assignments:
        # Just assign to smallest shard (should only call for first in topological order)
        min_shard = min(shard_total_sizes, key=shard_total_sizes.get)
        assign_to_shard(url, min_shard, shard_assignments, url_assignments, shard_total_sizes, shard_bucket_sizes)
    # Set all shards that can assign URLs to
    available_shards = [i for i in range(NUM_SHARDS) if shard_total_sizes[i] < bytes_per_shard]
    for dependency in G.successors(url):
        if dependency in url_assignments:
            available_shards.remove(url_assignments[dependency][0])
    # Assign dependencies to available shards
    for dependency in G.successors(url):
        if dependency not in url_assignments:
            # Just assign to smallest shard (should only call for first in topological order)
            smallest_shard = min(available_shards, key=lambda k: shard_total_sizes[k])
            assign_to_shard(dependency, smallest_shard, shard_assignments, url_assignments, shard_total_sizes, shard_bucket_sizes)
            available_shards.remove(smallest_shard)
            if len(available_shards) == 0:
                # Reset available shards
                available_shards = [i for i in range(NUM_SHARDS) if shard_total_sizes[i] < bytes_per_shard]

print("URLs assigned via dependencies: ", len(url_assignments))

# 4. Any URLs that aren't in the dependency graph should be assigned to a shard
#    (might happen if get back different URL from request -- should debug more when this happens)
not_assigned = 0
with open("../crawl/crawl_data/all_urls.txt", "r") as f:
    all_urls = [line.strip() for line in f.readlines()]
    for url in all_urls:
        url_hash = get_hash(url)
        if url_hash not in url_assignments:
            not_assigned += 1
            min_shard = min(shard_total_sizes, key=shard_total_sizes.get)
            assign_to_shard(url_hash, min_shard, shard_assignments, url_assignments, shard_total_sizes, shard_bucket_sizes)

print(f"Not assigned: {not_assigned}")
print(f"Total: {len(all_urls)}")

print(shard_assignments)
print(url_assignments)

# Write to file
with open("data/shard_assignments.pkl", "wb") as f:
    #print(shard_assignments)
    pickle.dump(shard_assignments, f)

with open("data/url_assignments.pkl", "wb") as f:
    #print(url_assignments)
    pickle.dump(url_assignments, f)

