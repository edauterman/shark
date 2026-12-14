# request_tree.py
from mitmproxy import http
from collections import defaultdict
import json
import asyncio
from mitmproxy import ctx
# Tracks parent → list of children
ctr = 0
buffer = [[], []]
buffer_idx = 0
started = False
tree_sizes = dict()


async def send_all():
    global tree_sizes
    curr_tree = []
    curr_url = ""
    while True:
        await asyncio.sleep(1)
        global buffer
        global buffer_idx
        send_buffer_idx = buffer_idx
        buffer_idx = (buffer_idx + 1) % 2
        urls = set()
        for flow in buffer[send_buffer_idx]:
            if flow.request.pretty_url not in urls:
                print("URL: ", flow.request.pretty_url)
                urls.add(flow.request.pretty_url)
                try:
                    flow.resume()
                except Exception as e:
                    print("Error sending request: %s" % e)
                if len(curr_tree) == 0:
                    curr_url = flow.request.pretty_url
        if len(urls) > 0:
            curr_tree.append(len(urls))
        else:
            if len(curr_tree) > 0:
                tree_sizes[curr_url] = curr_tree
                curr_tree = []
                print("Tree sizes: ", tree_sizes)
        buffer[send_buffer_idx].clear()


def request(flow: http.HTTPFlow):
    if flow.request.scheme != "https" and flow.request.scheme != "http" and flow.request.method != "GET":
            return  # only buffer HTTPS requests
    flow.intercept()
    global buffer
    global buffer_idx
    global started
    buffer[buffer_idx].append(flow)

    if not started:
        started = True
        asyncio.create_task(send_all())
    
    
def done():
    with open("request_tree.json", "w") as f:
        json.dump(tree_sizes, f, indent=2)