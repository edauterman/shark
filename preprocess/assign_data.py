import pickle
import hashlib
import os
import math
import glob
from common import *
from urllib.parse import urlsplit, urlunsplit
import json
import zstandard as zstd

STEP_SIZE = EFFECTIVE_BLOCK_SIZE // 10

def get_shard_from_hash(url):
    return int.from_bytes(hashlib.sha256(url.encode('utf-8')).digest(), 'big') % NUM_SHARDS

def get_directory_size(path):
    total_size = 0
    for dirpath, dirnames, filenames in os.walk(path):
        for f in filenames:
            fp = os.path.join(dirpath, f)
            # Skip broken symlinks
            if os.path.exists(fp):
                total_size += (os.path.getsize(fp) + 32 * 2)    # account for overhead of storing hash and end marker
    return total_size

def get_compressed_size(url):
    with open(os.path.join(INPUT_DIR, url), 'rb') as fin:
        block_bytes = fin.read()
        if not block_bytes: # Reached EOF
            return 0
        c = zstd.ZstdCompressor()
        comp = bytearray(c.compress(block_bytes))
        return len(comp) # account for overhead of storing hash and end marker

def try_to_allocate_sized_block_in_shard(url, block_id, block_start, block_end, compressed_block_size,shard_id, shard_assignments, url_assignments, shard_total_sizes, shard_bucket_sizes):
    found_assignment = False
    for bucket_id in range(len(shard_assignments[shard_id])):
        if not found_assignment and shard_bucket_sizes[shard_id][bucket_id] + compressed_block_size <= EFFECTIVE_BLOCK_SIZE:
            shard_assignments[shard_id][bucket_id].append((url, block_id, block_start, block_end, compressed_block_size))
            shard_bucket_sizes[shard_id][bucket_id] += compressed_block_size + 32 * 2 # account for overhead of storing hash and end marker
            shard_total_sizes[shard_id] += compressed_block_size + 32 * 2 # account for overhead of storing hash and end marker
            if url not in url_assignments:
                url_assignments[url] = []
            url_assignments[url].append((shard_id, bucket_id, block_id, block_start, block_end, compressed_block_size))
            found_assignment = True
            return True
    return False

def assign_to_shard(url, shard_assignments, url_assignments, shard_total_sizes, shard_bucket_sizes):
    compressed_size = get_compressed_size(url)    # account for overhead of storing hash and end marker
    num_blocks = math.ceil(float(compressed_size) / EFFECTIVE_BLOCK_SIZE)
    for i in range(num_blocks):
        block_start = i * EFFECTIVE_BLOCK_SIZE
        block_end = min(block_start + EFFECTIVE_BLOCK_SIZE, compressed_size)
        compressed_block_size = block_end - block_start
        shard_id = (get_shard_from_hash(url) + i) % NUM_SHARDS
        try_to_allocate_sized_block_in_shard(url, i, block_start, block_end, compressed_block_size, shard_id, shard_assignments, url_assignments, shard_total_sizes, shard_bucket_sizes)

def not_balanced(shard_set):
    sizes = [len(v) for v in shard_set.values()]
    print(sizes)
    return max(sizes) - min(sizes) > 1

def assign():
    directory_size = get_directory_size(INPUT_DIR)
    print(directory_size)
    buckets_per_shard = math.ceil(float(directory_size) / (EFFECTIVE_BLOCK_SIZE * NUM_SHARDS) * PACKING_FACTOR)
    print(buckets_per_shard)
    shard_assignments = dict() # dictionary of form {shard_id: bucket_id -> [(url, block_id)]}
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
    url_assignments = dict() # dictionary of form {url_digest: (shard_id, bucket_id, block_id)}
    print(f"{INPUT_DIR}/**")
    paths = glob.glob(f"{INPUT_DIR}/**", recursive=True)
    print(paths)
    for i, path in enumerate(paths):
        if i % 1000 == 0:
            print(f"Processed {i}/{len(paths)} files")
        if os.path.isfile(path):
            url = path.removeprefix(INPUT_DIR).removeprefix("/")
            if url[len(url)-1] == '/':
                url = url[:len(url)-1]
            
            assign_to_shard(url, shard_assignments, url_assignments, shard_total_sizes, shard_bucket_sizes)

    with open(HINTS_FILE, "r") as f:
        hints = json.load(f)
    for url in hints:
        shard_set = dict()
        for i in range(NUM_SHARDS):
            shard_set[i] = []
        for hint in hints[url]:
            if hint not in url_assignments:
                continue
            hint_size = os.path.getsize(os.path.join(INPUT_DIR, hint))    # account for overhead of storing hash and end marker
            num_blocks = math.ceil(float(hint_size) / EFFECTIVE_BLOCK_SIZE)
            for (shard_id, bucket_id, block_id, block_start, block_end, compressed_block_size) in url_assignments[hint]:
                shard_set[shard_id].append((hint, block_id, block_start, block_end, compressed_block_size))
        # Until all equal-size, take from largest and copy into smallest
        shard_idx = [0] * NUM_SHARDS
        print("Before balancing")
        print(shard_set)
        if len(shard_set) <= 1:
            continue
        while not_balanced(shard_set):
            largest_shard = max(shard_set, key=lambda x: len(shard_set[x]))
            smallest_shard = min(shard_set, key=lambda x: len(shard_set[x]))

            if shard_idx[largest_shard] >= len(shard_set[largest_shard]):
                break
            copy_item = shard_set[largest_shard][shard_idx[largest_shard]]
            shard_idx[largest_shard] += 1
            try_to_allocate_sized_block_in_shard(copy_item[0], copy_item[1], copy_item[2], copy_item[3], copy_item[4], smallest_shard, shard_assignments, url_assignments, shard_total_sizes, shard_bucket_sizes)
            shard_set[smallest_shard].append(copy_item)
        print("After balancing")
        print(shard_set)

    print(url_assignments)
    print("-----")
    print(url_assignments["cs350s.stanford.edu/lectures/lecture_2.pdf"])
    print(len(url_assignments["cs350s.stanford.edu/lectures/lecture_2.pdf"]))

    with open(OUTPUT_DIR + "shard_assignments.pkl", "wb") as f:
        pickle.dump(shard_assignments, f)
    with open(OUTPUT_DIR + "url_assignments.pkl", "wb") as f:
        pickle.dump(url_assignments, f)
    for shard_id in shard_assignments:
        print(sum(1 for l in shard_assignments[shard_id].values() if len(l) > 0))

assign()
