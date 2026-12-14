import pickle
import hashlib
import os
from common import *
import zstandard as zstd

def process_chunk(url, block_id, fdb, block_start, block_end, compressed_block_size):
    # Each chunk encoded in bucket with hash(url) content_bytes hash(url)
    with open(os.path.join(INPUT_DIR, url), 'rb') as fin:
        raw_bytes = fin.read()
        c = zstd.ZstdCompressor()
        compressed_bytes = bytearray(c.compress(raw_bytes))
        compressed_bytes = compressed_bytes[block_start:block_end]
        if len(compressed_bytes) != compressed_block_size:
            raise Exception("Compressed bytes are not the expected size: " + str(len(compressed_bytes)) + " != " + str(compressed_block_size))
        hash_url = get_hash_digest_from_filename(url)
        hash_url_bytes = bytes.fromhex(hash_url)
        if len(hash_url_bytes) != 32:
            raise Exception("hash_url is not 32 bytes, actually: " + str(len(hash_url_bytes)))
        fdb.write(hash_url_bytes)
        fdb.write(compressed_bytes)
        fdb.write(hash_url_bytes)
        return len(compressed_bytes) + 32 * 2

def gen_shard_files():
    if not os.path.exists(OUTPUT_SHARD_FILES_DIR):
        os.makedirs(OUTPUT_SHARD_FILES_DIR)
    fdbs = [open(os.path.join(OUTPUT_SHARD_FILES_DIR, 'data_blocks_%d' % i), 'wb') for i in range(NUM_SHARDS)]
    with open(SHARD_ASSIGNMENTS_FILE, 'rb') as f:
        assignments = pickle.load(f)
        ctr = 0
        #print(assignments)
        for shard_id in assignments:
            print("Shard %d has %d buckets" % (shard_id, len(assignments[shard_id])))
            for bucket_id in range(len(assignments[shard_id])):
                bytes_in_bucket = 0
                for (url, block_id, block_start, block_end, compressed_block_size) in assignments[shard_id][bucket_id]:
                    #print("Bucket %d with %d bytes filled, %d bytes left" % (bucket_id, bytes_in_bucket, MAX_BUCKET_SIZE - bytes_in_bucket))
                    ctr += 1
                    bytes_in_bucket += process_chunk(url, block_id, fdbs[shard_id], block_start, block_end, compressed_block_size)
                    # pad end of bucket with 0s
                if bytes_in_bucket > BLOCK_SIZE:
                    raise Exception("Wrote too many bytes to bucket")
                fdbs[shard_id].write(b'\x00' * (BLOCK_SIZE - bytes_in_bucket))

        for fdb in fdbs:
            fdb.close()
        print("Processed ", ctr, " total files")

gen_shard_files()