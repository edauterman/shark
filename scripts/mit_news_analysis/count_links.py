from bs4 import BeautifulSoup
import glob
from concurrent.futures import ThreadPoolExecutor, as_completed
from tqdm import tqdm
import os
from urllib.parse import urlparse, urlunparse

def count_links(filename):
    try:
        soup = BeautifulSoup(open(filename), 'html.parser')
        counts = dict()
        """
        links = soup.find_all('a', href=True)
        for link in links:
            counts[link.get('href')] = counts.get(link.get('href'), 0) + 1
        """
        links = soup.find_all(src=True)
        for link in links:
            url = link.get('src')
            """
            parsed = urlparse(url)
            noquery_url = urlunparse(parsed._replace(query=''))
            counts[noquery_url] = counts.get(noquery_url, 0) + 1
            """
            counts[url] = 1
        links = soup.find_all('link', href=True)
        for link in links:
            url = link.get('href')
            """
            parsed = urlparse(url)
            noquery_url = urlunparse(parsed._replace(query=''))
            counts[noquery_url] = counts.get(noquery_url, 0) + 1
            """
            counts[url] = 1
        return counts
    except Exception as e:
        print(f'Error in {filename}: {e}')
        return dict()


final_counts = dict()
files = [f for f in glob.glob('www.nytimes.com/**/*', recursive=True) if (os.path.isfile(f) and not f.endswith('.jpg') and not f.endswith('.png'))]
print(f'Found {len(files)} files')
with ThreadPoolExecutor(max_workers=10) as executor:
    futures = [executor.submit(count_links, f) for f in files]
    for future in tqdm(as_completed(futures), total=len(futures)):
        counts = future.result()
        for k,v in counts.items():
            final_counts[k] = final_counts.get(k, 0) + v

with open('final_counts_nytimes.json', 'w') as f:
    for k,v in sorted(final_counts.items(), key=lambda x: x[1], reverse=True):
        f.write(f'{k} {v}\n')
