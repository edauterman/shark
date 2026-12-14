import boto3
import glob
import re
import os
import sys
import string
import multiprocessing

# Make sure AWS credentials in ~/.aws/credentials first

DEST_DIR = "/fasttmp0/"

# Adapted from Tiptoe

# make a per process s3 client
s3_bucket = None
def initialize():
    global s3_bucket
    s3_bucket = resource.Bucket('lightwebdata')

# fetch from s3
def download(job):
    src_file, dst_file = job
    s3_bucket.download_file(src_file, dst_file)

client = boto3.client("s3")
resource = boto3.resource("s3")

if not os.path.exists(DEST_DIR):
    os.mkdir(DEST_DIR)
if not os.path.exists(DEST_DIR + "/shard_files/"):
    os.mkdir(DEST_DIR + "/shard_files/")
bucket = resource.Bucket('lightwebdata')

files = []
initialize()
#for obj in bucket.objects.filter(Prefix='webmd'):
#for obj in bucket.objects.filter(Prefix='mitnews'):
prefix = os.sys.argv[1]
for obj in bucket.objects.filter(Prefix=prefix):
    file = obj.Object().key
    dst = re.sub(r'%s' % prefix, DEST_DIR, file)
    #files.append((file, dst))
    download((file, dst))

"""
pool = multiprocessing.Pool(multiprocessing.cpu_count(), initialize)
pool.map(download, files)
pool.close()
pool.join()
"""

