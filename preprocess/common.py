import hashlib
NUM_SHARDS = 2
BLOCK_SIZE = 2**15 # 32KB
METADATA_BLOCK_SIZE = 2**10 # 1KB
EFFECTIVE_BLOCK_SIZE = 2**15 - 2*32 # 32KB - 64B
#INPUT_DIR = "../scripts/mit_news_analysis/data/"
INPUT_DIR = "../data_cs350s/"
PACKING_FACTOR = 1.5
SHARD_ASSIGNMENTS_FILE = "../processed_data_cs350s/shard_assignments.pkl"
URL_ASSIGNMENTS_FILE = "../processed_data_cs350s/url_assignments.pkl"
OUTPUT_SHARD_FILES_DIR = "../processed_data_cs350s/shard_files/"
HINTS_FILE = "../processed_data_cs350s/hint.json"

LOAD_FACTOR = 0.75
# How many bytes needed to store shard_idx -- entry length needs to be multiple of 8 bytes (also needs to be multiple of block size)
BLOCK_ID_BYTES = 2
SHARD_IDX_BYTES = 1
BUCKET_IDX_BYTES = 4
HINT_BYTES = 1
METADATA_FILE = "../processed_data_cs350s/metadata"

OUTPUT_DIR = "../processed_data_cs350s/"

def get_hash_digest_from_filename(filename):
    full_path = f"{filename}"
    return hashlib.sha256(full_path.encode('utf-8')).hexdigest()
