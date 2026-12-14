from util.ssh_util import *
from util.prop_util import *
from util.ec2_util import *
from util.math_util import *
from multiprocessing import Pool
from tqdm import tqdm
import multiprocessing
import math

PROJECT="shark"
USERNAME="ubuntu"

EC2_PROPERTIES_FILE="config/ec2.json"
MACHINES_FILE="config/machines.json"
USE_WAN=True
SHARDS=0

LEADER = "shark-leader"
FOLLOWER_1 = "shark-follower-1"
FOLLOWER_2 = "shark-follower-2"

# Data GB to stash MB
optimal_stash_file = "optimal-stash.dat"

def getStashMBFromDataGB(data_gb, entry_bytes):
    with open(optimal_stash_file, 'r') as f:
        lines = f.readlines()
        for line in lines:
            elems = line.split(":")
            db_entries = int(elems[0])
            stash_entries = int(elems[1])
            curr_gb = db_entries * entry_bytes / 1024 / 1024 / 1024
            if curr_gb == data_gb:
                return stash_entries * entry_bytes / 1024 / 1024
    return 128 
    #raise RuntimeError("No stash MB for given data GB")

def getHostName(ip_addr):
    return f"{USERNAME}@{ip_addr}"
 

def provision():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    # Start the leader and follower instances
    start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["leader_instance_type"], properties["security"], properties["disk_size"], properties["placement"], properties["keyname"], LEADER)
    start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["follower_instance_type"], properties["security"], properties["disk_size"], properties["placement"], properties["keyname"], FOLLOWER_1)
    start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["follower_instance_type"], properties["security"], properties["disk_size"], properties["placement"], properties["keyname"], FOLLOWER_2)

def get_ips():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    machines['leader_ip_addr'], machines['leader_private_ip_addr'] = wait_for_initialized_ip_address(properties["region"], LEADER)
    machines['follower_1_ip_addr'], machines['follower_1_private_ip_addr'] = wait_for_initialized_ip_address(properties["region"], FOLLOWER_1)
    machines['follower_2_ip_addr'], machines['follower_2_private_ip_addr'] = wait_for_initialized_ip_address(properties["region"], FOLLOWER_2)

    if SHARDS > 0:
        with Pool(processes=SHARDS) as pool:
            leader_ips = pool.starmap(wait_for_initialized_ip_address, [(properties["region"], "leader-shard-%d" % (i)) for i in range(SHARDS)])
   
        with Pool(processes=SHARDS) as pool:
            follower_ips = pool.starmap(wait_for_initialized_ip_address, [(properties["region"], "follower-shard-%d" % (i)) for i in range(SHARDS)])
    
        for i in range(SHARDS):
            machines['leader-shard-%d_ip_addr' % (i)], machines['leader-shard-%d_private_ip_addr' % i] = leader_ips[i]
            machines['follower-shard-%d_ip_addr' % (i)], machines['follower-shard-%d_private_ip_addr' % i] = follower_ips[i]
    
    with open(MACHINES_FILE, 'w') as f:
        json.dump(machines, f)


def setup_machine(ip_addr, is_x86):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)

    executeRemoteCommand(getHostName(ip_addr), "ssh-keyscan github.com >> ~/.ssh/known_hosts; git clone git@github.com:edauterman/shark.git", key=properties["secret_key_path"], flags="-A")
    if is_x86:
        executeRemoteCommand(getHostName(ip_addr), "cd shark/scripts; ./setup_aws_x86.sh; source /home/ubuntu/.profile", key=properties["secret_key_path"], flags="-A")
    else:
        executeRemoteCommand(getHostName(ip_addr), "cd shark/scripts; ./setup_aws_arm64.sh; source /home/ubuntu/.profile", key=properties["secret_key_path"], flags="-A")
    if USE_WAN:
        executeRemoteCommand(getHostName(ip_addr), "cd shark/scripts; ./network/wan.sh; ", key=properties["secret_key_path"], flags="-A")

def setup_network(ip_addr):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    executeRemoteCommand(getHostName(ip_addr), "cd shark/scripts; ./network/wan.sh; ", key=properties["secret_key_path"], flags="-A")

def setup_network_all():
    machines = loadPropertyFile(MACHINES_FILE)
    main_ips = [machines['leader_private_ip_addr'], machines['follower_1_private_ip_addr'], machines['follower_2_private_ip_addr']]
    for ip in main_ips:
        setup_network(ip)

def setup_disk(ip_addr):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    executeRemoteCommand(getHostName(ip_addr), "cd shark/scripts; sudo python3 clean_disk.py", key=properties["secret_key_path"], flags="-A")

def cleanup_disk(ip_addr):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    executeRemoteCommand(getHostName(ip_addr), "cd shark/scripts; sudo python3 clean_disk.py > /dev/null 2> /dev/null", key=properties["secret_key_path"], flags="-A")

def git_pull(ip_addr):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    executeRemoteCommand(getHostName(ip_addr), "cd shark; git pull", key=properties["secret_key_path"], flags="-A")

def setup_all():
    machines = loadPropertyFile(MACHINES_FILE)
    # TODO: Make this parallel
    main_ips = [machines['leader_private_ip_addr'], machines['follower_1_private_ip_addr'], machines['follower_2_private_ip_addr']]
    shard_ips = []
    for i in range(SHARDS):
        shard_ips.append(machines['leader-shard-%d_private_ip_addr' % (i)])
        shard_ips.append(machines['follower-shard-%d_private_ip_addr' % (i)])

    if SHARDS > 0:
        with Pool(processes=len(shard_ips)) as pool:
            args = [(shard_ips[i], True) for i in range(len(shard_ips))]
            results = list(tqdm(pool.starmap(setup_machine, args)))
    with Pool(processes=len(main_ips)) as pool:
        args = [(main_ips[i], True) for i in range(len(main_ips))]
        results = list(tqdm(pool.starmap(setup_machine, args)))

    if SHARDS > 0:
        with Pool(processes=len(shard_ips)) as pool:
            results = list(tqdm(pool.imap(setup_disk, shard_ips)))
    else:
        with Pool(processes=len(main_ips)) as pool:
            results = list(tqdm(pool.imap(setup_disk, main_ips)))
    print("Done setting up all machines")

def update_all():
    machines = loadPropertyFile(MACHINES_FILE)
    # TODO: Make this parallel
    all_ips = [machines['leader_private_ip_addr'], machines['follower_1_private_ip_addr'], machines['follower_2_private_ip_addr']]

    with Pool(processes=len(all_ips)) as pool:
        results = list(tqdm(pool.imap(git_pull, all_ips)))

    print("Done updating all machines")

def cleanup_all_disks():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    all_ips = [machines['leader_private_ip_addr'], machines['follower_1_private_ip_addr'], machines['follower_2_private_ip_addr']]

    with Pool(processes=len(all_ips)) as pool:
        results = list(tqdm(pool.imap(cleanup_disk, all_ips)))
 
def stop():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    stop_ec2_instance(properties["region"], LEADER)
    stop_ec2_instance(properties["region"], FOLLOWER_1)
    stop_ec2_instance(properties["region"], FOLLOWER_2)

def teardown():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    terminate_ec2_instance(properties["region"], LEADER)
    terminate_ec2_instance(properties["region"], FOLLOWER_1)
    terminate_ec2_instance(properties["region"], FOLLOWER_2)


def runIteration(stashmb, dbgb, entrybytes, pad_to_gb=0):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    follower_shard_ips = ""
    for i in range(SHARDS):
        follower_shard_ips += machines['follower-shard-%d_private_ip_addr' % (i)]
        if i != SHARDS - 1:
            follower_shard_ips += ","
    leader_shard_ips = ""
    for i in range(SHARDS):
        leader_shard_ips += machines['leader-shard-%d_private_ip_addr' % (i)]
        if i != SHARDS - 1:
            leader_shard_ips += ","
    #executeRemoteCommand(getHostName(machines['follower_1_private_ip_addr']), "source /home/ubuntu/.profile; cd shark; if pgrep follower; then sudo pkill follower; fi; sudo nohup /usr/local/go/bin/go run logcmd/follower/follower.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -idx=1 -dbentries=%d -entrybytes=%d> out_%d 2>&1 &" % (machines["leader_private_ip_addr"], machines["follower_1_private_ip_addr"], machines["follower_2_private_ip_addr"], dbentries, entrybytes, dbgb), key=properties["secret_key_path"], flags="-A")
    executeRemoteCommand(getHostName(machines['follower_1_private_ip_addr']), "source /home/ubuntu/.profile; cd shark; if pgrep follower; then sudo pkill follower; fi; sudo nohup /usr/local/go/bin/go run cmd/follower/follower.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -idx=1 -dbgb=%d -stashmb=%d -shardIPs=%s -entrybytes=%d -pad_to_gb=%d> out_%d 2>&1 &" % (machines["leader_private_ip_addr"], machines["follower_1_private_ip_addr"], machines["follower_2_private_ip_addr"], dbgb, stashmb, follower_shard_ips, entrybytes, pad_to_gb, dbgb), key=properties["secret_key_path"], flags="-A")
    #executeRemoteCommand(getHostName(machines['follower_2_private_ip_addr']), "source /home/ubuntu/.profile; cd shark; if pgrep follower; then sudo pkill follower; fi; sudo nohup /usr/local/go/bin/go run logcmd/follower/follower.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -idx=2 -dbentries=%d -entrybytes=%d> out_%d 2>&1 &" % (machines["leader_private_ip_addr"], machines["follower_1_private_ip_addr"], machines["follower_2_private_ip_addr"], dbentries, entrybytes, dbgb), key=properties["secret_key_path"], flags="-A")
    executeRemoteCommand(getHostName(machines['follower_2_private_ip_addr']), "source /home/ubuntu/.profile; cd shark; if pgrep follower; then sudo pkill follower; fi; sudo nohup /usr/local/go/bin/go run cmd/follower/follower.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -idx=2 -dbgb=%d -stashmb=%d -shardIPs=%s -entrybytes=%d -pad_to_gb=%d> out_%d 2>&1 &" % (machines["leader_private_ip_addr"], machines["follower_1_private_ip_addr"], machines["follower_2_private_ip_addr"], dbgb, stashmb, follower_shard_ips, entrybytes, pad_to_gb, dbgb), key=properties["secret_key_path"], flags="-A")

    #executeRemoteCommand(getHostName(machines['leader_private_ip_addr']), "source /home/ubuntu/.profile; cd shark; if pgrep leader; then sudo pkill leader; fi; sudo /usr/local/go/bin/go run logcmd/leader/leader.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -dbentries=%d -entrybytes=%d" % (machines["leader_private_ip_addr"], machines["follower_1_private_ip_addr"], machines["follower_2_private_ip_addr"], dbentries, entrybytes), key=properties["secret_key_path"], flags="-A")
    executeRemoteCommand(getHostName(machines['leader_private_ip_addr']), "source /home/ubuntu/.profile; cd shark; if pgrep leader; then sudo pkill leader; fi; sudo /usr/local/go/bin/go run cmd/leader/leader.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -dbgb=%d -stashmb=%d -shardIPs=%s -entrybytes=%d -pad_to_gb=%d" % (machines["leader_private_ip_addr"], machines["follower_1_private_ip_addr"], machines["follower_2_private_ip_addr"], dbgb, stashmb, leader_shard_ips, entrybytes, pad_to_gb), key=properties["secret_key_path"], flags="-A")
    # Copy each follower's per-query bytes (printed to out_<dbgb> on the follower)
    # into this log as "Follower <i> per-query bytes: N", so online comm can be
    # measured instead of using the constants in paper_figs/parse.py.  Waits up to
    # 5 min for the follower to print it after the leader finishes.
    for idx in (1, 2):
        executeRemoteCommand(getHostName(machines['follower_%d_private_ip_addr' % idx]), "cd shark; timeout 300 sh -c 'until grep -q sent.per.query out_%d; do sleep 2; done'; grep sent.per.query out_%d | sed 's/.*sent per query: /Follower %d per-query bytes: /'" % (dbgb, dbgb, idx), key=properties["secret_key_path"], flags="-A")
    sys.stdout.flush()

def benchDummyTags(stash_entries, reps=1):
    # Time only the dummy stash tag generation that Setup has done since commit
    # f4ff312 (cmd/dummytags), for each stash size in entries.  No DB is built.
    # The leader prints "Dummy tags: entries=<m> leader=<t> total=<t>" per run.
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)
    sizes = ",".join(str(int(m)) for m in stash_entries)
    ips = "-leaderIP=%s -follower1IP=%s -follower2IP=%s" % (machines["leader_private_ip_addr"], machines["follower_1_private_ip_addr"], machines["follower_2_private_ip_addr"])
    for idx in (1, 2):
        executeRemoteCommand(getHostName(machines['follower_%d_private_ip_addr' % idx]), "source /home/ubuntu/.profile; cd shark; if pgrep follower; then sudo pkill follower; fi; if pgrep dummytags; then sudo pkill dummytags; fi; sudo nohup /usr/local/go/bin/go run cmd/dummytags/dummytags.go %s -idx=%d -stashentries=%s -reps=%d > out_dummytags 2>&1 &" % (ips, idx, sizes, reps), key=properties["secret_key_path"], flags="-A")
    print("Dummy tags: stash entries %s" % sizes)
    executeRemoteCommand(getHostName(machines['leader_private_ip_addr']), "source /home/ubuntu/.profile; cd shark; if pgrep leader; then sudo pkill leader; fi; if pgrep dummytags; then sudo pkill dummytags; fi; sudo /usr/local/go/bin/go run cmd/dummytags/dummytags.go %s -idx=0 -stashentries=%s -reps=%d" % (ips, sizes, reps), key=properties["secret_key_path"], flags="-A")
    sys.stdout.flush()

def benchStashSizesPaddedVaried(offsets=None):
    # Stash sizes 10*sqrt(n) * (1 + i/4) for each i in offsets, on 50 TB.
    # Default: i = 0..7, then -1, -2, -3.
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    entrybytes = 1 << 15

    dbgb = 50*1024
    db_entries = dbgb * 1024 * 1024 * 1024 / entrybytes
    stash_entries = math.sqrt(db_entries) * 10
    stash_entries_delta = stash_entries / 4
    if offsets is None:
        offsets = list(range(0, 8)) + [-1, -2, -3]
    cleanup_all_disks()
    for i in offsets:
        curr_stash_entries = stash_entries + i * stash_entries_delta
        stash_mb = curr_stash_entries * entrybytes / 1024 / 1024
        cleanup_all_disks()
        runIteration(stash_mb, 1, entrybytes, pad_to_gb=dbgb)

def benchStashSizesPadded1KB(dbgb=8745):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    entrybytes = 1 << 10

    db_entries = dbgb * 1024 * 1024 * 1024 / entrybytes
    stash_entries = math.sqrt(db_entries) * 10
    stash_mb = stash_entries * entrybytes / 1024 / 1024
    cleanup_all_disks()
    runIteration(stash_mb, 1, entrybytes, pad_to_gb=dbgb)

def benchStashSizesPadded(dbgb_list=None):
    # Default: 2 GB, 4 GB, ..., 32 TB, then 50 TB (stash = 10*sqrt(n) entries,
    # measured on a 1 GB DB padded to dbgb).
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    entrybytes = 1 << 15

    if dbgb_list is None:
        dbgb_list = [1 << p for p in range(1, 16, 1)] + [50*1024]
    for dbgb in dbgb_list:
        db_entries = dbgb * 1024 * 1024 * 1024 / entrybytes
        stash_entries = math.sqrt(db_entries) * 10
        stash_mb = stash_entries * entrybytes / 1024 / 1024
        cleanup_all_disks()
        runIteration(stash_mb, 1, entrybytes, pad_to_gb=dbgb)


def benchStashSizes():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    dbgb = 1 
    #entrybytes = 1 << 10
    entrybytes = 1 << 15
    #entry_start = 150000
    #entry_start = 5000
    entry_start = 409600
    entry_end = 409600
    #entry_end = 300000
    entry_interval = 5000
    """
    entry_start = 5000
    entry_end = 500000
    entry_interval = 20000
    """
    entry_start_mb = int(entry_start * entrybytes / 1024 / 1024)
    entry_end_mb = int(entry_end * entrybytes / 1024 / 1024)
    entry_interval_mb = int(entry_interval * entrybytes / 1024 / 1024)

    for stashmb in range(entry_start_mb, entry_end_mb + 1, entry_interval_mb):
        cleanup_all_disks()
        runIteration(stashmb, dbgb, entrybytes)

def benchDBSizes(entrybytes_list=None, dbgb_list=None):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    #entrybytes = 1 << 17
    #entrybytes = 1 << 10
    #entrybytes = 1 << 16    # 64KB

    #for logdb in range(0,16):
    #for dbtb in range(10, 51, 10):
    #for dbtb in range(2, 21, 2):
    #entrybytes_list = [1<<17, 1<<16, 1<<15, 1<<14, 1<<13, 1<<12]
    #entrybytes_list = [1<<15]
    if entrybytes_list is None:
        entrybytes_list = [1<<10]
    if dbgb_list is None:
        dbgb_list = [8745]
    #entrybytes_list = [1<<12, 1<<13, 1<<14, 1<<15]
    for entrybytes in entrybytes_list:
        for dbgb in dbgb_list:
            #for dbtb in range(20,21,1):
            #for dbgb_pow in range(1,14,1):
            #dbgb = 1 << dbgb_pow
            #dbgb = dbtb * 1024
            #dbgb = dbgb / 128 # added to scale for small records (1KB vs 128KB) 
            #dbgb = 2 ** logdb
            #stashmb = 100
            stashmb = getStashMBFromDataGB(dbgb, entrybytes)
            cleanup_all_disks()
            runIteration(stashmb, dbgb, entrybytes)

def runExperiment():
    provision()
    #get_ips()
    setup_all()

    #update_all()
    #setup_network_all()
    #benchDBSizes()
    benchStashSizesPadded1KB()

    #print(out)
    stop()
    #teardown()

if __name__ == "__main__":
    runExperiment()
        
