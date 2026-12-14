from lxml import etree
from urllib import request
import gzip
import os
import sys
import concurrent
from concurrent import futures
import threading
import bz2
import xml.etree.ElementTree as ET
import re

PROCESSED_PATH = "../processed_data_2048_chunks"
DOWNLOAD_PATH = "../download_data"
CHUNK_SIZE = 2048  # break into approx 1MB chunks of data
BLOCK_SIZE = 104857600 # 100MB
TITLES_IN_BLOCK = int(BLOCK_SIZE/CHUNK_SIZE)

def clean_text(text):
    # Remove stuff in {{ }}
    cleaned = re.sub(r"\{\{.*?\}\}", "", text, flags=re.DOTALL)
    # Remove XML tags
    cleaned = re.sub(r"<.*?>", "", cleaned, flags=re.DOTALL)
    # Remove comment lines
    cleaned = "\n".join(line for line in cleaned.splitlines() if not line.startswith("::::::"))
    # Remove stuff in {| |}
    cleaned = re.sub(r"\{\|.*?\|\}", "", cleaned, flags=re.DOTALL) # didn't affect
    # Remove [link] (not [[link]]) that links outside wikipedia
    #cleaned = re.sub(r"\[[^\[\]]+\]", '', cleaned)
    # Remove [[Category:xyz] # didn't affect
    cleaned = re.sub(r'\[\[Category:.*?\]\]', '', cleaned)
    # Remove [[User:xyz]]
    cleaned = re.sub(r'\[\[User:.*?\]\]', '', cleaned)
    # Remove [[File:xyz]]
    cleaned = re.sub(r'\[\[File:.*?\]\]', '', cleaned)
    # Remove lines with 1 dangling character 
    # cleaned = "\n".join(line for line in cleaned.splitlines() if not len(line) == 1)
    # Remove lines with just * and optionally } or ] 
    cleaned = re.sub(r'\*\s*\}*\s*\]*\s*\n', '', cleaned)
    # Remove lines with just }  
    cleaned = re.sub(r'\}+\s*\n', '', cleaned)
    # Remove lines with just ]
    cleaned = re.sub(r'\]+\s*\n', '', cleaned)
    # Remove lines with | from weird wikitable parsing (could accidentally remove real text potentially)
    cleaned = re.sub(r'^\s*\|.*\n', '', cleaned, flags=re.MULTILINE) # can mess up things because | in link tags -- need start with |
    # Remove multiple empty consecutive lines from filtering
    cleaned = re.sub(r'\n\s*\n+', '\n', cleaned)
    return cleaned

def process(title, text, partition_idx, curr_idx, data, locs, redirs):
    redir_pattern = r"#REDIRECT\s*\[\[(.*?)\]\]"
    match = re.search(redir_pattern, text)
    if match:
        target = match.group(1)
        redirs[title] = "%s_%s" % (target, "{:03}".format(0))
        return 0
    else:
        text = clean_text(text)
        return break_into_chunks(title, text, partition_idx, curr_idx, data, locs)

def break_into_chunks(title, text, partition_idx, curr_idx, data, locs):
    try:
        chunk_size = CHUNK_SIZE - len("\nNext page: [[%s_100]]" % (title))
 
        chunks = [text[i:i+chunk_size] for i in range(0, len(text), chunk_size)]
        if len(chunks) >= 1000:
            return 0     # will mess up encoding size
        for i in range(len(chunks) - 1):
            chunks[i] = (chunks[i] + "\nNext page: [[%s_%s]]" % (title, "{:03}".format(i+1)))
        for i, chunk in enumerate(chunks):
            locs["%s_%s" % (title, "{:03}".format(i))] = curr_idx + i
            #locs["%s_%s" % (title, "{:03}".format(i))] = (partition_idx, curr_idx + i)
            curr_data = chunks[i].encode('ascii', errors='replace') + bytes(CHUNK_SIZE - len(chunks[i])) # replace non-ascii characters with ?
            if len(curr_data) != CHUNK_SIZE:
                print("ERROR bad chunk size: ", len(curr_data))
            data.extend(curr_data)
        return len(chunks)
    
    except Exception as e:
        print("Error while processing ", title, ": ", e)
    
    return 0



def parse_file(filename, partition_idx):

    titles = set()
    redirs = dict()
    locs = dict()
    data = bytearray()
    curr_idx = 0

    print(filename)

    tree = ET.parse(filename)
    root = tree.getroot()

    for event, elem in ET.iterparse(filename, events=("start", "end")):
        sys.stdout.flush()
        if event == "end" and 'page' in elem.tag:
            title = elem.findtext('{http://www.mediawiki.org/xml/export-0.11/}title')
            title = title.replace('/', r'_')[:250].encode('utf-8').decode('utf-8')
            text = None

            # For some reason findtext not working for text tag...
            for subelem in elem.iter():
                if subelem.tag == '{http://www.mediawiki.org/xml/export-0.11/}text':
                    text = subelem.text

            if text is not None:
                titles.add(title)
                curr_idx += process(title, text, partition_idx, curr_idx, data, locs, redirs)

            elem.clear()

    num_blocks = int(len(data) / BLOCK_SIZE) + (1 if (len(data) % BLOCK_SIZE > 0) else 0)
    for i in range(num_blocks):

        with open("%s/data_%d_%d.txt" % (PROCESSED_PATH, partition_idx,i), 'wb') as f:
            f.write(data[i * BLOCK_SIZE : (i + 1) * BLOCK_SIZE])

        
        with open("%s/locs_%d_%d.txt" % (PROCESSED_PATH, partition_idx,i), 'w') as f:
            # items returns key values in order inserted
            f.writelines(title + " : " + str(loc) + "\n" for (title, loc) in list(locs.items())[i*TITLES_IN_BLOCK:(i+1)*TITLES_IN_BLOCK])

    with open("%s/redirs_%d.txt" % (PROCESSED_PATH, partition_idx), 'w') as f:
        f.writelines(title + " : " + redir + "\n" for (title, redir) in redirs.items())


def process_url(url, index):
    compressed_file = "%s/chunk_%d.bz2" % (DOWNLOAD_PATH, index)
    uncompressed_file = "%s/chunk_%d.txt" % (DOWNLOAD_PATH, index)
    if not os.path.isfile(compressed_file):
        request.urlretrieve(url, compressed_file)
    
    if not os.path.isfile(uncompressed_file):
        with bz2.open(compressed_file, 'rb') as f_in:
            with open(uncompressed_file, 'wb') as f_out:
                f_out.write(f_in.read())

    #size, locs, redirs = parse_file(uncompressed_file, index)
    parse_file(uncompressed_file, index)

    """
    if os.path.exists(uncompressed_file):
        os.remove(uncompressed_file)
    if os.path.exists(compressed_file):
        os.remove(compressed_file)
    """

    #return index, size, locs, redirs

def process_all_urls(urls):
    ctr = 0
    #locs = dict()
    #redirs = dict()
    #partition_sizes = dict()
    #final_locs = dict()
    """
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
        future_to_assignment = [executor.submit(process_url, url, i) for i,url in enumerate(urls)]
        for j, future in enumerate(concurrent.futures.as_completed(future_to_assignment)):
            print("Finished %d" % ctr, file=sys.stderr)
            sys.stderr.flush()
            ctr += 1

            (partition_idx, curr_size, curr_locs, curr_redirs) = future.result()
            """
    for i,url in enumerate(urls[:1]):
        process_url(url, i)
        """
        partition_idx, curr_size, curr_locs, curr_redirs = process_url(url, i)
        redirs.update(curr_redirs)
        locs.update(curr_locs)
        #partition_data[partition_idx] = curr_data
        partition_sizes[partition_idx] = curr_size
        """
        print("Finished %d" % i, file=sys.stderr)
        sys.stderr.flush()

    """
    partition_offsets = dict()
    for i in range(len(urls)):
        if i == 0:
            partition_offsets[i] = 0
        partition_offsets[i] = partition_sizes[i - 1] + partition_offsets[i - 1]
    for (chunk, (partition, loc)) in locs.items():
        final_locs[chunk] = partition_offsets[partition] + loc

    #for i in range(len(urls)):
    #    data.extend(partition_data[i])

    #with open("%s/data.txt" % PROCESSED_PATH, 'wb') as f:
    #    f.write(data)

    with open("%s/locs.txt" % PROCESSED_PATH, 'w') as f:
        f.writelines(title + " : " + loc + "\n" for (title, loc) in final_locs.items())

    with open("%s/redirs.txt" % PROCESSED_PATH, 'w') as f:
        f.writelines(title + " : " + redir + "\n" for (title, redir) in redirs.items())
    """

def main():
    try:
        os.makedirs(PROCESSED_PATH)
        print("Made directory %s" % PROCESSED_PATH, file=sys.stderr)
        sys.stderr.flush()
    except FileExistsError:
        print("Directory %s already present" % PROCESSED_PATH, file=sys.stderr)
        sys.stderr.flush()
    try:
        os.makedirs(DOWNLOAD_PATH)
        print("Made directory %s" % DOWNLOAD_PATH, file=sys.stderr)
        sys.stderr.flush()
    except FileExistsError:
        print("Directory %s already present" % DOWNLOAD_PATH, file=sys.stderr)
        sys.stderr.flush()

    with open('wiki_links_out.txt') as f:
        urls = f.readlines()
        process_all_urls(urls)

if __name__ == "__main__":
    main()


