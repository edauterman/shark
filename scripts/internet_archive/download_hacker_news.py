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
import csv
import argparse

user_agent = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36"

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
save_dir = os.path.join(SCRIPT_DIR, "data/hacker_news_100/")

SINGLE_FILE_CLI = "docker run singlefile"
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
        #api = WaybackMachineCDXServerAPI(url, user_agent)
        #snapshot = api.newest()
        #snapshot = api.oldest()
        #archive_url = snapshot.archive_url
        #print(f"Archived URL: {archive_url}")
        #print(f"Oldest snapshot: {snapshot.timestamp}")
        archive_url = url

        # Check for redirects
        #response = requests.get(url, allow_redirects=True)
        #archive_url = response.url
        #print(f"Redirected to: {archive_url}")
        subprocess.run(SINGLE_FILE_CLI + " \"" + archive_url + "\" > " + base_dir, shell=True, timeout=60)
        if os.path.getsize(base_dir) == 0:
            print(f"Failed to download {url}")
            os.remove(base_dir)
    except Exception as e:
        print(f"Failed to download {url}: {e}")


def process_url(url):
    # Create a session object to reuse connections
    session = requests.Session()
    session.headers.update({'User-Agent': user_agent})
    try:
        base_dir = url_to_path(url, save_dir)
        download_content(url, session, base_dir)  
    except Exception as e:
        print(f"Failed to download {url}: {e}")
    session.close()

parser = argparse.ArgumentParser(description="Download Hacker News pages with SingleFile.")
parser.add_argument("url_file", help="CSV of Hacker News posts (URL in the third column)")
args = parser.parse_args()

os.makedirs(save_dir, exist_ok=True)

with open(args.url_file, "r") as f:
    reader = csv.reader(f)
    url_list = [row[2] for row in reader][1:201]
    print(url_list)

with ThreadPoolExecutor(max_workers=1) as executor:
    executor.map(process_url, url_list)