from playwright.sync_api import sync_playwright
import hashlib
import json
import os

def strip_url(url):
    return url.removeprefix("https://").removeprefix("http://")

def get_hash(url):
    return hashlib.sha256(strip_url(url).encode('utf-8')).hexdigest()

# TODO make sure that shared assets are same node with multiple edges

with sync_playwright() as p:
    print("Launching browser...")
    browser = p.chromium.launch()
    page = browser.new_page()

    all_urls = []

    dep_graph = {}

    if not os.path.exists("crawl_data/blobs"):
        os.makedirs("crawl_data/blobs")

    def handle_request(request):
        initiator = request.headers.get('referer', strip_url(page.url))
        dep_graph.setdefault(initiator, []).append(strip_url(request.url))

    def handle_response(response):
        try:
            content = response.body()
            hash = get_hash(response.url)
            with open(f"crawl_data/blobs/{hash}", "wb") as f:
                f.write(content)
            print(f"Saved: {response.url} → {hash}")
            all_urls.append(strip_url(response.url))
        except Exception as e:
            print(f"Failed to save {response.url}: {e}")

    page.on("request", handle_request)
    page.on("response", handle_response)
    with open("crawl_urls.txt", "r") as f:
        for line in f:
            line = line.strip()
            print(f"Fetching {line}")
            page.goto(line, wait_until="networkidle")

    deps = dict()
    for src, targets in dep_graph.items():
        if strip_url(src) not in all_urls:
            print(f"Warning: {src} not in all_urls")
            continue
        targets_in_all_urls = [t for t in targets if strip_url(t) in all_urls]
        deps[get_hash(src)] = [get_hash(t) for t in targets_in_all_urls]
        print(f"{src} →")
        for t in targets_in_all_urls:
            print(f"    {t}")
    
    with open("crawl_data/all_urls.txt", "w") as f:
        for url in all_urls:
            f.write(url + "\n")
    
    with open("crawl_data/deps.json", "w") as f:
        json.dump(deps, f)

    browser.close()