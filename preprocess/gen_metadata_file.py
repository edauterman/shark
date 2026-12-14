import pickle
import os
import hashlib
from common import *
import math
import json
from pathlib import Path

def get_unused_idx(hash_table, next_idx_map):
    for i in range(len(hash_table)):
        if len(hash_table[i]) == 0 and next_idx_map[i] == -1:
            return i
    for i in range(len(hash_table)):
        if len(hash_table[i]) < max_bucket_size and next_idx_map[i] == -1:
            return i
    panic("No unused index found")

with open(SHARD_ASSIGNMENTS_FILE, "rb") as f:
    shard_assignments = pickle.load(f)

with open(URL_ASSIGNMENTS_FILE, "rb") as f:
    url_assignments = pickle.load(f)

with open(HINTS_FILE, "rb") as f:
    hints = json.load(f)

#num_digests = 0
#num_digests = len(url_assignments)

max_bucket_size = math.floor((METADATA_BLOCK_SIZE - 8) / (32 + BLOCK_ID_BYTES + SHARD_IDX_BYTES + BUCKET_IDX_BYTES + HINT_BYTES))

hash_table_entries = int(len(shard_assignments) * len(shard_assignments[0]) / 5.0)

"""
for url in url_assignments:
    assignments = url_assignments[url]
    num_digests += math.ceil(len(assignments) / max_bucket_size)

hash_table_entries = int(float(num_digests) / LOAD_FACTOR)
"""

entry_counter = 0

# Create hash table
hash_table = list(range(hash_table_entries))
hint_hash_table = list(range(hash_table_entries))
for i in range(hash_table_entries):
    hash_table[i] = []
    hint_hash_table[i] = []
next_idx_map = list(range(hash_table_entries))
for i in range(hash_table_entries):
    next_idx_map[i] = -1
for url in url_assignments:
    digest = get_hash_digest_from_filename(url)
    digest_bytes = bytes.fromhex(digest)
    hash_idx = int.from_bytes(digest_bytes, byteorder='big') % hash_table_entries
    curr_idx = hash_idx
    while True:
        if next_idx_map[curr_idx] != -1:
            curr_idx = next_idx_map[curr_idx]
        else:
            break
    for (shard_id, bucket_id, block_id, block_start, block_end, compressed_block_size) in url_assignments[url]:
        if len(hash_table[curr_idx]) >= max_bucket_size:
            new_idx = get_unused_idx(hash_table, next_idx_map)
            if next_idx_map[new_idx] != -1:
                print("Trying to write to current index: ", curr_idx)
                panic("Next index map is not -1")
            next_idx_map[curr_idx] = new_idx
            curr_idx = new_idx
            
        hash_table[curr_idx].append((digest_bytes, block_id, shard_id, bucket_id, url, False))
        entry_counter += 1

for url in hints:
    digest = get_hash_digest_from_filename(url)
    digest_bytes = bytes.fromhex(digest)
    hash_idx = int.from_bytes(digest_bytes, byteorder='big') % hash_table_entries
    dependency_urls = hints[url]
    for dependency_url in dependency_urls:
        dependency_digest = get_hash_digest_from_filename(dependency_url)
        dependency_digest_bytes = bytes.fromhex(dependency_digest)
        if dependency_url not in url_assignments:
            print("Warning: dependency URL not found in url_assignments")
            continue
        for (shard_id, bucket_id, block_id, block_start, block_end, compressed_block_size) in url_assignments[dependency_url]:
                hint_hash_table[hash_idx].append((dependency_digest_bytes, block_id, shard_id, bucket_id, dependency_url, True))

print("Number of hash table entries (number of buckets): ", hash_table_entries)
print("Max bucket size (values in a bucket): ", max_bucket_size)
print("Hash table entry size (bytes): ", METADATA_BLOCK_SIZE)
print("Buckets with next index: ", sum(1 for i in range(hash_table_entries) if next_idx_map[i] != -1))
print("Total number of entries: ", entry_counter)
print("Total number of URLs: ", len(url_assignments))

# Write to file
with open(METADATA_FILE, "wb") as f:
    for i in range(hash_table_entries):
        bytes_written = 0
        for digest, block_id, shard_id, bucket_id, url, is_hint in hash_table[i]:
            f.write(digest)
            f.write(block_id.to_bytes(BLOCK_ID_BYTES, byteorder='big'))
            f.write(shard_id.to_bytes(SHARD_IDX_BYTES, byteorder='big'))
            f.write(bucket_id.to_bytes(BUCKET_IDX_BYTES, byteorder='big'))
            f.write(is_hint.to_bytes(HINT_BYTES, byteorder='big'))
            bytes_written += 32 + BLOCK_ID_BYTES + SHARD_IDX_BYTES + BUCKET_IDX_BYTES + HINT_BYTES
        bytes_for_hint = METADATA_BLOCK_SIZE - bytes_written - (BLOCK_ID_BYTES + SHARD_IDX_BYTES + BUCKET_IDX_BYTES + HINT_BYTES) - 8 - 32
        if len(hint_hash_table[i]) > 0 and bytes_for_hint > 0:
            f.write(bytes([0xff] * 32))
            bytes_written += 32
            for digest, block_id, shard_id, bucket_id, url, is_hint in hint_hash_table[i]:
                if bytes_written == METADATA_BLOCK_SIZE - 8:
                    break
                f.write(block_id.to_bytes(BLOCK_ID_BYTES, byteorder='big'))
                f.write(shard_id.to_bytes(SHARD_IDX_BYTES, byteorder='big'))
                f.write(bucket_id.to_bytes(BUCKET_IDX_BYTES, byteorder='big'))
                isHintNum = 1 if is_hint else 0
                f.write(isHintNum.to_bytes(HINT_BYTES, byteorder='big'))
                bytes_written += BLOCK_ID_BYTES + SHARD_IDX_BYTES + BUCKET_IDX_BYTES + HINT_BYTES
                if bytes_written > METADATA_BLOCK_SIZE - 8:
                    panic("Wrote past end of metadata block")
        bytes_remaining = METADATA_BLOCK_SIZE - bytes_written - 8
        for j in range(bytes_remaining):
            f.write(b'\x00')
            bytes_written += 1
        if bytes_written > METADATA_BLOCK_SIZE - 8:
            panic("Wrote past end of metadata block")
        for j in range(bytes_written, METADATA_BLOCK_SIZE - 8):
            f.write(b'\x00')
        if next_idx_map[i] != -1:
            # Write pointer to next bucket
            f.write(next_idx_map[i].to_bytes(8, byteorder='big'))
            bytes_written += 8
        else:
            for j in range(8):
                 f.write(b'\xff')

