import boto3
import glob
import re
import shutil
import concurrent
import os
from concurrent import futures

def process_path(folder_name, path):
    client = boto3.client("s3")
    src = path
    """
    if "txt" not in directory:
        src = directory + ".zip"
        shutil.make_archive(src, 'zip', directory)
    """
    paths = glob.glob(src + "**/*") + glob.glob(src + "*")
    paths = [f for f in paths if os.path.isfile(f)]
    print(paths)
    print(src + "**")
    for path in paths:
        dst = re.sub(src, folder_name, path)
        client.upload_file(path, "lightwebdata", dst)
        print("Uploaded %s to %s" % (path, dst))

ctr = 0 
process_path("5_shards_hint_mitnews/", "/home/ubuntu/shark/processed_data_mitnews_5/")
