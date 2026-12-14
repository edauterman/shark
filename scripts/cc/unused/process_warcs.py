#import ray
import boto3
from warcio.archiveiterator import ArchiveIterator
from io import BytesIO
import html2text
import gzip
import traceback
import statistics

#ray.init(address="auto")
s3_client = boto3.client("s3")

SRC_BUCKET = "commoncrawl"
SRC_PREFIX = "crawl-data/CC-MAIN-2024-46"
DST_BUCKET = "cc-cleaned"
CHUNK_SIZE = 2048

def url_for_chunk(url, idx):
    return "%s_%s" % (url, "{:03}".format(idx))

#@ray.remote
def process_file(src_key):
    try:
        # Download file
        obj = s3_client.get_object(Bucket=SRC_BUCKET, Key=src_key)
        stream = BytesIO(obj["Body"].read())
        print("Downloaded")

        # Initialize html2text object
        h = html2text.HTML2Text()
        h.ignore_links = False  # Preserve links
        h.ignore_images = True

        # chunk size

        # Parse WARC file
        data_map = dict()
        file_sizes = list()
        for record in ArchiveIterator(stream):
            if record.rec_type == "response" and record.http_headers:
                url = record.rec_headers.get_header("WARC-Target-URI")
                content_type = record.http_headers.get_header("Content-Type")

                if content_type and "text/html" in content_type:
                    html_content = record.content_stream().read().decode('utf-8', errors='ignore')
                    if len(file_sizes) > 10000:
                        print("Mean cleaned webpage size (B): ", statistics.mean(file_sizes))
                        print("Median cleaned webpage size (B): ", statistics.median(file_sizes))
                        print("Variance cleaned webpage size (B): ", statistics.variance(file_sizes))
                        print(sum(file_sizes)/len(file_sizes))
                        exit
                    
                    # HTML to markdown
                    try:
                        cleaned_content = h.handle(html_content)
                        file_sizes.append(len(cleaned_content))
                        print("Normal clean: ", len(cleaned_content), len(file_sizes))

                        chunk_size = CHUNK_SIZE - len("\n[Continue](%s)" % url_for_chunk(url, 1))
                        chunks = [cleaned_content[i:i+chunk_size] for i in range(0, len(cleaned_content), chunk_size)]
                        for i in range(len(chunks) - 1):
                            chunks[i] = (chunks[i] + "\n[Continue](%s)" % url_for_chunk(url, i + 1))
                            if i == 0:
                                data_map[url] = chunks[i]
                            else:
                                data_map[url_for_chunk(url,i)] = chunks[i]
                    except Exception as e:
                        print (e)
                        traceback.print_exc()
                        print("Error cleaning / processing record")


        print("Going to uplaod data map")
        #print(data_map)
        # Upload both HTMLs and cleaned webpages to original src_key
        output_buf = io.BytesIO()
        with gzip.GzipFile(fileobj=output_buf, mode='wt', encoding='utf-8') as f:
            json.dump(data_map, f)
        s3_client.uploadfileobj(output_buf, DST_BUCKET, src_key)

        print("Going to uplaod URLs")
        # Upload just URLs to s3
        url_key = re.sub(r"crawl-data", "crawl-urls", src_key)
        urls = list(data_map.keys())
        output_buf2 = io.BytesIO()
        with gzip.GzipFile(fileobj=output_buf2, mode='wt', encoding='utf-8') as f:
            for url in urls:
                f.write(url + "\n")
        s3_client.uploadfileobj(output_buf2, DST_BUCKET, url_key)

        return "Successfully processed %s" % (src_key)
    except Exception as e:
        print(e)
        traceback.print_exc()
        return "Error processing %s: " % (src_key)

def get_all_keys():
    compressed_data = s3_client.get_object(Bucket=SRC_BUCKET, Key="%s/warc.paths.gz" % (SRC_PREFIX))['Body'].read()
    with gzip.GzipFile(fileobj=BytesIO(compressed_data)) as gz:
        lines = gz.read().decode('utf-8')

    return lines.splitlines()

if __name__ == "__main__":
    all_keys = get_all_keys()
    print(all_keys)
    results = [process_file(src_key) for src_key in all_keys[:1]]
    #results = ray.get([process_file.remote(src_key) for src_key in all_keys])

    for res in results:
        print(res)

