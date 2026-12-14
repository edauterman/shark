#!/bin/bash

# Ensure all child processes are killed on script exit
trap "echo 'Stopping all servers...'; kill 0" EXIT

# cs350s.stanford.edu
ENTRY_LEN=32768
NUM_ENTRIES=1633 # entries per shard
HASH_TABLE_BUCKET_SIZE=1024
NUM_HASH_BUCKETS=653 # NUM_ENTRIES / 0.75
NUM_SHARDS=2
DATA_DIR="processed_data_cs350s"

# news.mit.edu NO HINTS
#ENTRY_LEN=32768
#NUM_ENTRIES=306428 # entries per shard
#HASH_TABLE_BUCKET_SIZE=4096
#NUM_HASH_BUCKETS=97578 # NUM_ENTRIES / 0.75
#NUM_SHARDS=2
#DATA_DIR="processed_data"

# news.mit.edu 5
#ENTRY_LEN=32768#
#NUM_ENTRIES=122572 # entries per shard
#HASH_TABLE_BUCKET_SIZE=1024
#NUM_HASH_BUCKETS=122571 # NUM_ENTRIES / 0.75
#NUM_SHARDS=5
#DATA_DIR="processed_data_mitnews_5"

# news.mit.edu
#ENTRY_LEN=32768
#NUM_ENTRIES=306428 # entries per shard
#HASH_TABLE_BUCKET_SIZE=1024
#NUM_HASH_BUCKETS=122571 # NUM_ENTRIES / 0.75
#NUM_SHARDS=2
#DATA_DIR="processed_data_mitnews"

# webmd
#ENTRY_LEN=32768
#NUM_ENTRIES=584755 # entries per shard
#HASH_TABLE_BUCKET_SIZE=1024
#NUM_HASH_BUCKETS=157704 # NUM_ENTRIES / 0.75
#NUM_SHARDS=2
#DATA_DIR="processed_data_webmd"


killall -q webleader
killall -q webfollower

# Start all data servers (just 1 shard for now)
for i in $(seq 0 $(($NUM_SHARDS - 1))); do
    go run webcmd/webleader/webleader.go -numentries=$NUM_ENTRIES -entrylen=$ENTRY_LEN -maxstashlen=1024 -html=$DATA_DIR/shard_files/data_blocks_$i -db_idx=$i &
    go run webcmd/webfollower/webfollower.go -numentries=$NUM_ENTRIES -entrylen=$ENTRY_LEN -maxstashlen=1024 -idx=1 -db_idx=$i &
    go run webcmd/webfollower/webfollower.go -numentries=$NUM_ENTRIES -entrylen=$ENTRY_LEN -maxstashlen=1024 -idx=2 -db_idx=$i &
done
# Start hash table servers
go run webcmd/webleader/webleader.go -numentries=$NUM_HASH_BUCKETS -entrylen=$HASH_TABLE_BUCKET_SIZE -maxstashlen=1024 -html=$DATA_DIR/metadata -db_idx=$NUM_SHARDS &
go run webcmd/webfollower/webfollower.go -numentries=$NUM_HASH_BUCKETS -entrylen=$HASH_TABLE_BUCKET_SIZE -maxstashlen=1024 -db_idx=$NUM_SHARDS -idx=1 &
go run webcmd/webfollower/webfollower.go -numentries=$NUM_HASH_BUCKETS -entrylen=$HASH_TABLE_BUCKET_SIZE -maxstashlen=1024 -db_idx=$NUM_SHARDS -idx=2 &

# Might need to make this longer for longer setups with more data
#sleep 10
#go run cmd/proxy/proxy.go &

# Wait forever (until killed)
wait
