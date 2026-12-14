from waybackpy import WaybackMachineCDXServerAPI
import requests
import os
from urllib.parse import urlparse, quote
import time
from bs4 import BeautifulSoup
from urllib.parse import urljoin
from concurrent.futures import ThreadPoolExecutor
import hashlib
import subprocess
import argparse
user_agent = "Mozilla/5.0 (Windows NT 6.1; Win64; x64; rv:47.0) Gecko/20100101 Firefox/47.0"

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
save_dir = os.path.join(SCRIPT_DIR, "data/openwebtext_singlefile_100_archive/")

# Based on timing of openwebtext data
#timerange="&from=20180225&to=20190225"
timerange="&to=20190225"

# Set with --single-file-cli (e.g. the path to single-file-cli's `single-file`).
SINGLE_FILE_CLI = "docker run singlefile"

sleep_time = 10


"""
url_list = [
    "https://en.wikipedia.org/wiki/Cryptography",
    "https://www.yelp.com/biz/lamplighter-brewing-broadway-cambridge-2",
    "https://www.webmd.com/lung/understanding-tuberculosis-basics",
    "https://www.nytimes.com/2024/11/06/us/politics/trump-wins-presidency.html"
]
"""

# TODO save assets with hash of URL
# make file mapping URL (wayback URL?) -> hash of URL
# TODO concurrency

def url_to_path(url, base_dir):
    folder_name = hashlib.sha256(url.encode('utf-8')).hexdigest()
    #parsed = urlparse(url)
    #folder_name = parsed.netloc + quote(parsed.path.replace("/", "_"))
    return os.path.join(base_dir, str(folder_name))

def download_content(url, session, base_dir):
    try:
        print(f"Downloading base URL{url} to {base_dir}")
        index_query = "http://web.archive.org/cdx/search/cdx?url=" + url.strip() + "&output=json&limit=1"
        #index_query_200 = index_query + "&filter=statuscode:200"
        #index_query_301 = index_query + "&filter=statuscode:301"
        print("Index query: ", index_query)
        headers = {"User-Agent": user_agent}
        index_response = session.get(index_query, headers=headers)
        print("Index response status code: ", index_response.status_code)
        index_data = index_response.json()
        need_redirect = False
        print("Index data: ", index_data)
        #if len(index_data) == 0:
        #    time.sleep(5)
        #    index_response = session.get(index_query_301, headers=headers)
        #    index_data = index_response.json()
        #    need_redirect = True
        need_redirect = True
        if len(index_data) == 0:
            print(f"Failed to download {url}: no index data")
            time.sleep(sleep_time)
            return
        timestamp = index_data[1][1]
        cleaned_url = url.strip().replace("https://", "").replace("http://", "").replace("www.", "")
        archive_url = "http://web.archive.org/web/" + timestamp + "/" + cleaned_url
        #api = WaybackMachineCDXServerAPI(url, user_agent)
        #snapshot = api.newest()
        #snapshot = api.oldest()
        #archive_url = snapshot.archive_url
        print(f"Archived URL: {archive_url}")
        if need_redirect:
            response = session.get(archive_url, headers=headers, allow_redirects=True)
            archive_url = response.url
            print(f"Redirected URL: {archive_url}")
        time.sleep(sleep_time)

        #print(f"Oldest snapshot: {snapshot.timestamp}")
        #archive_url = url

        # Check for redirects
        #response = requests.get(url, allow_redirects=True)
        #archive_url = response.url
        #print(f"Redirected to: {archive_url}")

        subprocess.run(SINGLE_FILE_CLI + " \"" + archive_url + "\" > " + base_dir, shell=True, timeout=60)
        if os.path.getsize(base_dir) == 0:
            print(f"Failed to download {url}")
            os.remove(base_dir)
            time.sleep(sleep_time)

    except Exception as e:
        print(f"Failed to download {url}: {e}")
        os.remove(base_dir)
        # Don't overwhelm internet archive index
        time.sleep(sleep_time)


def process_url(url, session):
    try:
        base_dir = url_to_path(url, save_dir)
        download_content(url, session, base_dir)  
    except Exception as e:
        print(f"Failed to download {url}: {e}")
    session.close()

parser = argparse.ArgumentParser(description="Download Wayback Machine snapshots with SingleFile.")
parser.add_argument("url_file", help="text file with one URL per line (e.g. RS_2011-01.bz2.deduped.txt)")
parser.add_argument("--single-file-cli", default=SINGLE_FILE_CLI,
                    help="command that runs SingleFile (default: %(default)s)")
args = parser.parse_args()
SINGLE_FILE_CLI = args.single_file_cli

os.makedirs(save_dir, exist_ok=True)

with open(args.url_file, "r") as f:
    url_list = f.readlines()[0:100]

session = requests.Session()
session.headers.update({'User-Agent': user_agent})

with ThreadPoolExecutor(max_workers=1) as executor:
    executor.map(process_url, url_list, [session] * len(url_list))
