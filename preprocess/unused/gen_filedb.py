import re
import gzip
import os 
from pathlib import Path
import hashlib
import pickle
# 1MB
MAX_BUCKET_SIZE = 2**20
NUM_SHARDS = 1

IN_DIR = "../crawl/crawl_data/blobs"
ASSIGNMENTS_FILE = "data/shard_assignments.pkl"
DB_DIR = "data/filedb/"

# Input: 
# 1. downloaded html files where filename is hash of url
# 2. shard assignments (hash(url) -> (shard_id, bucket_id))
# Output: shard files in DB_DIR with data contents (each bucket has hash(url) contents hash(url) hash(next_url)...)

def process_chunk(hash_url, filename, fdb, bytes_left):
    # TODO check if html_bytes already encoded
    with open(os.path.join(IN_DIR, filename), 'rb') as fin:
        html_bytes = fin.read()

        if len(html_bytes) > bytes_left:
            raise Exception("html too long: " + str(len(html_bytes)) + " > " + str(bytes_left))
            # Later: truncate here or earlier for long files?
        hash_url_bytes = bytes.fromhex(hash_url)
        if len(hash_url_bytes) != 32:
            raise Exception("hash_url is not 32 bytes, actually: " + str(len(hash_url_bytes)))
        #hash_url_bytes = hash_url.ljust(32, b'\x00')
        #html_bytes = html_bytes.ljust(bytes_left, b'\x00')
        fdb.write(hash_url_bytes)
        fdb.write(html_bytes)
        fdb.write(hash_url_bytes)
        return len(html_bytes) + 32 * 2

if __name__ == "__main__":
    files = [f for f in os.listdir(IN_DIR) if os.path.isfile(os.path.join(IN_DIR, f)) and not f.startswith('.')]
    #print(files)
    if not os.path.exists(DB_DIR):
        os.makedirs(DB_DIR)
    fdbs = [open(os.path.join(DB_DIR, 'db_%d' % i), 'wb') for i in range(NUM_SHARDS)]
    furls = [open(os.path.join(DB_DIR, 'url_%d' % i), 'w') for i in range(NUM_SHARDS)]
    print("Bucket size: ", MAX_BUCKET_SIZE)
    with open(ASSIGNMENTS_FILE, 'rb') as f:
        assignments = pickle.load(f)
        ctr = 0
        #print(assignments)
        for shard_id in assignments:
            print("Shard %d has %d buckets" % (shard_id, len(assignments[shard_id])))
            for bucket_id in range(len(assignments[shard_id])):
                bytes_in_bucket = 0
                for hash_url in assignments[shard_id][bucket_id]:
                    #print("Bucket %d with %d bytes filled, %d bytes left" % (bucket_id, bytes_in_bucket, MAX_BUCKET_SIZE - bytes_in_bucket))
                    ctr += 1
                    #hash_url = hashlib.sha256(url.encode('utf-8')).hexdigest()
                    bytes_in_bucket += process_chunk(hash_url, hash_url, fdbs[shard_id], MAX_BUCKET_SIZE - bytes_in_bucket)
                    # pad end of bucket with 0s
                if bytes_in_bucket > MAX_BUCKET_SIZE:
                    panic("Wrote too many bytes to bucket")
                fdbs[shard_id].write(b'\x00' * (MAX_BUCKET_SIZE - bytes_in_bucket))
                furls[shard_id].write(str(bucket_id) + "\n")


        for fdb in fdbs:
            fdb.close()
        for furl in furls:
            furl.close()
        print("Processed ", ctr, " total files")