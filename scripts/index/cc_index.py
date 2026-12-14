import requests
import json
import sys
import time

# For parsing URLs:
from urllib.parse import quote_plus


# The URL of the Common Crawl Index server
SERVER = 'http://index.commoncrawl.org/'

# The Common Crawl index you want to query
INDEX_NAME = 'CC-MAIN-2025-08'      # Replace with the latest index name

myagent = 'lightweb-test/1.2'

# Function to search the Common Crawl Index
def search_cc_index(url):
    encoded_url = quote_plus(url)
    index_url = f'{SERVER}{INDEX_NAME}-index?url={encoded_url}&output=json'
    response = requests.get(index_url, headers={'user-agent': myagent})
    #print("Response from server:\r\n", response.text)
    if response.status_code == 200:
        return 1
        #records = response.text.strip().split('\n')
        #return [json.loads(record) for record in records]
    else:
        return 0
        #return None

if __name__ == "__main__":
    filename = sys.argv[1]
    urls_not_found = []
    with open(filename) as f:
        urls = f.readlines()
        unique_urls = list(set(urls))
        print(f"Starting with {len(unique_urls)} unique URLs")
        found = 0
        for i, url in enumerate(unique_urls):
            ret = search_cc_index(url.rstrip())
            time.sleep(0.1)
            if ret == 0:
                urls_not_found.append(url)
                print("Not found: " + url)
            else:
                found += 1
                #if i % 100 == 0:
                print(f"Found {found} out of {i+1} so far, {len(unique_urls)} total")
                print("New URL found: " + url)
            
        print("URLs not found:")
        for url in urls_not_found:
            print(url)
        
        print(f"\n-----------\nFound {found} out of {len(urls)}")
