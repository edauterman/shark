from waybackpy import WaybackMachineCDXServerAPI
import requests
import os
from urllib.parse import urlparse, quote
import time
from bs4 import BeautifulSoup
from urllib.parse import urljoin
from concurrent.futures import ThreadPoolExecutor
import hashlib
import argparse

user_agent = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36"

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
save_dir = os.path.join(SCRIPT_DIR, "data/openwebtext_blobs/")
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
        api = WaybackMachineCDXServerAPI(url, user_agent)
        #snapshot = api.newest()
        snapshot = api.oldest()
        archive_url = snapshot.archive_url
        print(f"Archived URL: {archive_url}")
        print(f"Oldest snapshot: {snapshot.timestamp}")

        response = session.get(archive_url)
        url_dir = url_to_path(archive_url, base_dir)
        os.makedirs(base_dir, exist_ok=True)
        with open(url_dir, "w") as f:
            f.write(response.text)
        #time.sleep(1)
        asset_urls = get_assets_from_archive(response.text, archive_url, session, base_dir)
        with open(os.path.join(base_dir, "url.txt"), "w") as f:
            f.write(archive_url + "\n")
            for asset_url in asset_urls:
                f.write(asset_url + "\n")
    except Exception as e:
        print(f"Failed to download {url}: {e}")

def get_assets_from_archive(response_body, archive_url, session, base_dir):
    soup = BeautifulSoup(response_body, 'html.parser')
    
    # Find all assets: images, scripts, stylesheets
    asset_urls = []
    
    # Find all <img> tags (images)
    for img_tag in soup.find_all('img'):
        img_url = img_tag.get('src')
        if img_url:
            img_url = urljoin(archive_url, img_url)  # Absolute URL
            asset_urls.append(img_url)
    
    # Find all <link> tags (stylesheets)
    for link_tag in soup.find_all('link', {'rel': 'stylesheet'}):
        link_url = link_tag.get('href')
        if link_url:
            link_url = urljoin(archive_url, link_url)  # Absolute URL
            asset_urls.append(link_url)
    
    # Find all <script> tags (scripts)
    for script_tag in soup.find_all('script'):
        script_url = script_tag.get('src')
        if script_url:
            script_url = urljoin(archive_url, script_url)  # Absolute URL
            asset_urls.append(script_url)
    
    for asset_url in asset_urls:
        try:
            print(f"Downloading asset {asset_url}")
            response = session.get(asset_url)
            asset_path = url_to_path(asset_url, base_dir)
            with open(asset_path, "wb") as f:
                f.write(response.content)
            #time.sleep(1)
        except Exception as e:
            print(f"Failed to download asset {asset_url}: {e}")
    
    return asset_urls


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

parser = argparse.ArgumentParser(description="Download archived pages and their assets from the Wayback Machine.")
parser.add_argument("url_file", help="text file with one URL per line (e.g. RS_2011-01.bz2.deduped.txt)")
args = parser.parse_args()

os.makedirs(save_dir, exist_ok=True)

with open(args.url_file, "r") as f:
    url_list = f.readlines()[0:10]

with ThreadPoolExecutor(max_workers=5) as executor:
    executor.map(process_url, url_list)
