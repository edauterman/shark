#import ray
import boto3
from io import BytesIO
import gzip
import traceback
import statistics
import os
from tqdm import tqdm
from process import process_file_with_filename
import multiprocessing
from multiprocessing import Pool
import argparse

s3_client = boto3.client("s3")

SRC_BUCKET = "commoncrawl"
SRC_PREFIX = "crawl-data/CC-MAIN-2025-08"
DST_BUCKET = "cc-cleaned"

def url_for_chunk(url, idx):
    return "%s_%s" % (url, "{:03}".format(idx))

def process_file(src_key):
    try:
        # Download file
        src_file = "download/" + src_key.replace("/", "_")
        # Get file size
        if not os.path.exists(src_file):
            file_info = s3_client.head_object(Bucket=SRC_BUCKET, Key=src_key)
            file_size = file_info['ContentLength']
            with tqdm(total=file_size, unit='B', unit_scale=True, desc=src_file) as pbar:
                s3_client.download_file(SRC_BUCKET, src_key, src_file, Callback=lambda bytes_transferred: pbar.update(bytes_transferred))
       
        print("Starting to process file")
        dst_file = src_file.replace("download/", "upload/")
        dst_file = dst_file.replace(".warc.gz", "_cleaned.warc.gz")
        process_file_with_filename(src_file, dst_file)

        print("Done processing file, uploading to s3")
        # Get file size
        file_size = os.path.getsize(dst_file)

        """
        # Upload with progress
        with tqdm(total=file_size, unit='B', unit_scale=True, desc=dst_file) as pbar:
            s3_client.upload_file(dst_file, DST_BUCKET, src_key, Callback=lambda bytes_transferred: pbar.update(bytes_transferred))

        os.remove(src_file)
        os.remove(dst_file)
        """

        print("Completely done with %s" % (src_key))

    except Exception as e:
        print(e)
        traceback.print_exc()

def get_all_keys():
    compressed_data = s3_client.get_object(Bucket=SRC_BUCKET, Key="%s/warc.paths.gz" % (SRC_PREFIX))['Body'].read()
    with gzip.GzipFile(fileobj=BytesIO(compressed_data)) as gz:
        lines = gz.read().decode('utf-8')

    return lines.splitlines()

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--idx", type=int, required=True)
    parser.add_argument("--chunk_size", type=int, required=True)
    args = parser.parse_args()
    idx = args.idx
    chunk_size = args.chunk_size

    all_keys = get_all_keys()
    print(len(all_keys))

    with Pool(processes=multiprocessing.cpu_count()) as pool:
        results = list(tqdm(pool.imap(process_file, all_keys[idx*chunk_size:(idx+1)*chunk_size]), total=len(all_keys[idx*chunk_size:(idx+1)*chunk_size])))

    print(results)
