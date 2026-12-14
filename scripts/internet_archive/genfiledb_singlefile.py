import re
import gzip
import os 
from pathlib import Path
import hashlib

# 5MB
MAX_LEN = 5242880

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
IN_DIR = os.path.join(SCRIPT_DIR, "data/hacker_news_100/")
DB_FILE = os.path.join(SCRIPT_DIR, "oram_input/hacker_news_html")
URL_FILE = os.path.join(SCRIPT_DIR, "oram_input/hacker_news_urls")


def process_chunk(html_bytes, fdb):
    #html_bytes = lines.encode('utf-8')
    if len(html_bytes) > MAX_LEN:
        print("html too long")
        # TODO: split into multiple chunks correctly
        html_bytes = html_bytes[:MAX_LEN]
    html_bytes = html_bytes.ljust(MAX_LEN, b'\x00')
    print("writing len: ", len(html_bytes))
    fdb.write(html_bytes)

def process_file(filename, fdb, furl):
    url = ""
    if os.path.getsize(os.path.join(IN_DIR, filename)) == 0:
        print("File is empty: ", filename)
        return 0
    with open(os.path.join(IN_DIR, filename), 'r') as fin:
        urlline = ""
        for i in range(3):
            urlline = fin.readline()
            print("urlline: ", urlline)
        match = re.search(r'url:\s*(https?://\S+)', urlline)
        if match:
            url = match.group(1)
            print("Parsed URL:", url)
        else:
             print("No URL found.")
             return 0
    with open(os.path.join(IN_DIR, filename), 'rb') as fin:
        html = fin.read()
        print("Processing file: ", filename)
        ctr = process_chunk(html, fdb)
        print("Writing url: ", url)
        furl.write(url + '\n')
    return 1

if __name__ == "__main__":
    files = [f for f in os.listdir(IN_DIR) if os.path.isfile(os.path.join(IN_DIR, f)) and not f.startswith('.')]
    print(files)
    os.makedirs(os.path.dirname(DB_FILE), exist_ok=True)
    fdb = open(DB_FILE, 'wb')
    furl = open(URL_FILE, 'w')
    ctr = 0
    for f in files:
        print(os.path.join(IN_DIR, f))
        ctr += process_file(f, fdb, furl)
    fdb.close()
    furl.close()
    print("Processed ", ctr, " files")