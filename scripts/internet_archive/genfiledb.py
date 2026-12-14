import re
import gzip
import os 
from pathlib import Path
import hashlib

MAX_LEN = 524288

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
IN_DIR = os.path.join(SCRIPT_DIR, "data/openwebtext_blobs/")
DB_FILE = os.path.join(SCRIPT_DIR, "oram_input/html")
URL_FILE = os.path.join(SCRIPT_DIR, "oram_input/urls")

def process_chunk(html_bytes, fdb):
    #html_bytes = lines.encode('utf-8')
    if len(html_bytes) > MAX_LEN:
        print("html too long")
        # TODO: split into multiple chunks correctly
        html_bytes = html_bytes[:MAX_LEN]
    html_bytes = html_bytes.ljust(MAX_LEN, b'\x00')
    print("writing len: ", len(html_bytes))
    fdb.write(html_bytes)

def process_directory(indir, fdb, furl):
    url_file = os.path.join(indir, "url.txt")
    url_map = {}
    with open(url_file, 'r') as fin:
        urls = fin.readlines()
        for url in urls:
            url = url.strip()
            url_map[hashlib.sha256(url.encode('utf-8')).hexdigest()] = url
    all_files = [f for f in os.listdir(indir) if os.path.isfile(os.path.join(indir, f))]
    print("Processing ", len(all_files), " files in ", indir)
    for file in all_files:
        if not Path(file).name.endswith("url.txt"):
            print("Opening file: ", file)
            with open(os.path.join(indir, file), 'rb') as fin:
                html = fin.read()
                print("Processing file: ", file)
                ctr = process_chunk(html, fdb)
                filename = Path(file).name
                print("Writing url: ", url_map[filename])
                furl.write(url_map[filename] + '\n')


if __name__ == "__main__":
    dirs = [f for f in os.listdir(IN_DIR) if os.path.isdir(os.path.join(IN_DIR, f))]
    print(dirs)
    os.makedirs(os.path.dirname(DB_FILE), exist_ok=True)
    fdb = open(DB_FILE, 'wb')
    furl = open(URL_FILE, 'w')
    for d in dirs:
        print(os.path.join(IN_DIR, d))
        process_directory(os.path.join(IN_DIR, d), fdb, furl)
    fdb.close()
    furl.close()