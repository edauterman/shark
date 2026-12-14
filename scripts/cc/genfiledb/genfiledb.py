import re
import gzip
import os 

MAX_LEN = 65536

IN_DIR = "../datafiltering/upload/"
DB_FILE = "oram_input/html"
URL_FILE = "oram_input/urls"

# TODO make this real
def download_and_process_chunk(src_key):
    try:
        # Download file
        src_file = "download/" + src_key.replace("/", "_")
        # Get file size
        if not os.path.exists(src_file):
            file_info = s3_client.head_object(Bucket=SRC_BUCKET, Key=src_key)
            file_size = file_info['ContentLength']
            with tqdm(total=file_size, unit='B', unit_scale=True, desc=src_file) as pbar:
                s3_client.download_file(SRC_BUCKET, src_key, src_file, Callback=lambda bytes_transferred: pbar.update(bytes_transferred))
       
        print("Starting to process file")
        dst_file = src_file.replace("download/", "upload/")
        dst_file = dst_file.replace(".warc.gz", "_cleaned.warc.gz")
        process_file_with_filename(src_file, dst_file)

def process_chunk(lines, ctr, furl, fdb):
    url = ""
    length = 0
    match = re.search(r'URL:\s*(\S+)', lines[ctr])
    if match:
        url = match.group(1)
        print(url)
    else:
        print("no match")
    ctr += 1
    match = re.search(r'LEN:\s*(\d+)', lines[ctr])
    if match:
        length = int(match.group(1))
        print(length)
    else:
        print("no match")
    html = ""
    ctr += 1
    while ctr < len(lines):
        match = re.search(r'URL:\s*(\S+)', lines[ctr])
        if match:
            break
        if lines[ctr].startswith("--"):
            ctr += 1
            continue
        html += lines[ctr]
        ctr += 1
    html_bytes = html.encode('utf-8')
    if len(html_bytes) > MAX_LEN:
        print("html too long")
        # TODO: split into multiple chunks correctly
        html_bytes = html_bytes[:MAX_LEN]
    html_bytes = html_bytes.ljust(MAX_LEN, b'\x00')
    print("writing len: ", len(html_bytes))
    fdb.write(html_bytes)
    furl.write(url + '\n')
    return ctr

def process_file(infilename, fdb, furl):
    with gzip.open(infilename, 'rt') as fin:
        lines = fin.readlines()
        ctr = 0
        while ctr < len(lines):
            ctr = process_chunk(lines, ctr, furl, fdb)


if __name__ == "__main__":
    files = [f for f in os.listdir(IN_DIR) if os.path.isfile(os.path.join(IN_DIR, f))]
    fdb = open(DB_FILE, 'wb')
    furl = open(URL_FILE, 'w')
    for file in files:
        print(os.path.join(IN_DIR, file))
        process_file(os.path.join(IN_DIR, file), fdb, furl)
    fdb.close()
    furl.close()
