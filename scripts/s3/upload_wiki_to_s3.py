import boto3
import glob
import re
import shutil
import concurrent
from concurrent import futures

def process_path(path):
    client = boto3.client("s3")
    src = path
    """
    if "txt" not in directory:
        src = directory + ".zip"
        shutil.make_archive(src, 'zip', directory)
    """
    dst = re.sub(r'\.\./data', 'wiki', src)
    client.upload_file(src, "lightweb-wiki", dst)
    print("Uploaded %s to %s" % (src, dst))

directory = glob.glob("../data_2048/*")
ctr = 0 

"""
for path in directory:
    process_path(path)
    print("Uploaded ", path)

"""

with concurrent.futures.ThreadPoolExecutor(max_workers=32) as executor:
    future_to_assignment = [executor.submit(process_path, path) for path in directory]
    for j, future in enumerate(concurrent.futures.as_completed(future_to_assignment)):
        future.result()
        ctr += 1
        print("Completed %d/%d" % (ctr, len(directory)), file=sys.stderr)
        sys.stderr.flush()
