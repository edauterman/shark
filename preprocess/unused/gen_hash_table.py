import pickle
import hashlib
import os
# Input: pickle file of form {shard_id: [digests]}
# Output: hash table that is input to ORAM, list of URLs that is also input to ORAM

# Hash table contains values {hash(url), shard_id}

LOAD_FACTOR = 0.75
# How many bytes needed to store shard_idx -- entry length needs to be multiple of 8 bytes (also needs to be multiple of block size)
SHARD_IDX_BYTES = 1
BUCKET_IDX_BYTES = 4
PAD_BYTES = 32 - SHARD_IDX_BYTES - BUCKET_IDX_BYTES
OUT_DIR = "data/hash_table/"

with open("data/shard_assignments.pkl", "rb") as f:
    shard_assignments = pickle.load(f)

num_digests = 0
for shard_id in shard_assignments:
    for bucket_id in shard_assignments[shard_id]:
        num_digests += len(shard_assignments[shard_id][bucket_id])

hash_table_entries = int(float(num_digests) / LOAD_FACTOR)

# Create hash table
hash_table = list(range(hash_table_entries))
for i in range(hash_table_entries):
    hash_table[i] = []
for shard_id in shard_assignments:
    for bucket_id in shard_assignments[shard_id]:
        for digest in shard_assignments[shard_id][bucket_id]:
            digest_bytes = bytes.fromhex(digest)
            hash_idx = int.from_bytes(digest_bytes, byteorder='big') % hash_table_entries
            hash_table[hash_idx].append((digest_bytes, shard_id, bucket_id))

# Find max bucket size
max_bucket_size = 0
for i in range(hash_table_entries):
    if len(hash_table[i]) > max_bucket_size:
        max_bucket_size = len(hash_table[i])

print("Number of hash table entries (number of buckets): ", hash_table_entries)
print("Max bucket size (values in a bucket): ", max_bucket_size)
print("Hash table entry length (bytes): ", max_bucket_size * (32 + SHARD_IDX_BYTES + BUCKET_IDX_BYTES + PAD_BYTES))

if not os.path.exists(OUT_DIR):
    os.makedirs(OUT_DIR)

# Write to file
with open(os.path.join(OUT_DIR, "db"), "wb") as f:
    for i in range(hash_table_entries):
        num_written = 0
        for digest, shard_id, bucket_id in hash_table[i]:
            f.write(digest)
            f.write(shard_id.to_bytes(SHARD_IDX_BYTES, byteorder='big'))
            f.write(bucket_id.to_bytes(BUCKET_IDX_BYTES, byteorder='big'))
            f.write(b'\x00' * PAD_BYTES)
            num_written += 1
        if num_written > max_bucket_size:
            panic("Too many entries in bucket")
        for j in range(num_written, max_bucket_size):
            f.write(b'\x00' * (32 + SHARD_IDX_BYTES + BUCKET_IDX_BYTES + PAD_BYTES))

# Keys for lookup are just index of hash bucket
with open(os.path.join(OUT_DIR, "url"), "w") as f:
    for i in range(hash_table_entries):
        f.write(str(i) + "\n")
