from util.ssh_util import *
from util.prop_util import *
from util.ec2_util import *
from util.math_util import *
from multiprocessing import Pool
from tqdm import tqdm
import multiprocessing

PROJECT="shark"
USERNAME="ubuntu"

EC2_PROPERTIES_FILE="config/ec2.json"
MACHINES_FILE="config/machines.json"
DATA_CONFIG_FILE="config/data_webmd_5.json"
USE_WAN=True
SHARDS=5
METADATA_SHARDS=3

def getHostName(ip_addr):
    return f"{USERNAME}@{ip_addr}"
 

def provision():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)
    az = properties["placement"]
    if az == "default":
        az = None


    # Start the leader and follower instances
    for i in range(METADATA_SHARDS):
        start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["leader_instance_type"], properties["security"], properties["disk_size"], az, properties["keyname"], "leader-metadata-%d" % (i))
        start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["follower_instance_type"], properties["security"], properties["disk_size"], az, properties["keyname"], "follower1-metadata-%d" % (i))
        start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["follower_instance_type"], properties["security"], properties["disk_size"], az, properties["keyname"], "follower2-metadata-%d" % (i))
    for i in range(SHARDS):
        start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["leader_instance_type"], properties["security"], properties["disk_size"], az, properties["keyname"], "leader-%d" % (i))
        start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["follower_instance_type"], properties["security"], properties["disk_size"], az, properties["keyname"], "follower1-%d" % (i))
        start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["follower_instance_type"], properties["security"], properties["disk_size"], az, properties["keyname"], "follower2-%d" % (i))

def get_ips():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    for i in range(METADATA_SHARDS):
        machines['leader-metadata-%d_ip_addr' % (i)], machines['leader-metadata-%d_private_ip_addr' % (i)] = wait_for_initialized_ip_address(properties["region"], "leader-metadata-%d" % (i))
        machines['follower1-metadata-%d_ip_addr' % (i)], machines['follower1-metadata-%d_private_ip_addr' % (i)] = wait_for_initialized_ip_address(properties["region"], "follower1-metadata-%d" % (i))
        machines['follower2-metadata-%d_ip_addr' % (i)], machines['follower2-metadata-%d_private_ip_addr' % (i)] = wait_for_initialized_ip_address(properties["region"], "follower2-metadata-%d" % (i))

    if SHARDS > 0:
        with Pool(processes=SHARDS) as pool:
            leader_ips = pool.starmap(wait_for_initialized_ip_address, [(properties["region"], "leader-%d" % (i)) for i in range(SHARDS)])
   
        with Pool(processes=SHARDS) as pool:
            follower1_ips = pool.starmap(wait_for_initialized_ip_address, [(properties["region"], "follower1-%d" % (i)) for i in range(SHARDS)])

        with Pool(processes=SHARDS) as pool:
            follower2_ips = pool.starmap(wait_for_initialized_ip_address, [(properties["region"], "follower2-%d" % (i)) for i in range(SHARDS)])
    
        for i in range(SHARDS):
            machines['leader-%d_ip_addr' % (i)], machines['leader-%d_private_ip_addr' % i] = leader_ips[i]
            machines['follower1-%d_ip_addr' % (i)], machines['follower1-%d_private_ip_addr' % i] = follower1_ips[i]
            machines['follower2-%d_ip_addr' % (i)], machines['follower2-%d_private_ip_addr' % i] = follower2_ips[i]
    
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
    shard_ips = []
    for i in range(METADATA_SHARDS):
        shard_ips.append(machines['leader-metadata-%d_private_ip_addr' % (i)])
        shard_ips.append(machines['follower1-metadata-%d_private_ip_addr' % (i)])
        shard_ips.append(machines['follower2-metadata-%d_private_ip_addr' % (i)])
    for i in range(SHARDS):
        shard_ips.append(machines['leader-%d_private_ip_addr' % (i)])
        shard_ips.append(machines['follower1-%d_private_ip_addr' % (i)])
        shard_ips.append(machines['follower2-%d_private_ip_addr' % (i)])

    with Pool(processes=len(shard_ips)) as pool:
        args = [(shard_ips[i], True) for i in range(len(shard_ips))]
        results = list(tqdm(pool.starmap(setup_machine, args)))

    with Pool(processes=len(shard_ips)) as pool:
        results = list(tqdm(pool.imap(setup_disk, shard_ips)))
    print("Done setting up all machines")

def update_all():
    machines = loadPropertyFile(MACHINES_FILE)
    # TODO: Make this parallel
    all_ips = []
    for i in range(METADATA_SHARDS):
        all_ips.append(machines['leader-metadata-%d_private_ip_addr' % (i)])
        all_ips.append(machines['follower1-metadata-%d_private_ip_addr' % (i)])
        all_ips.append(machines['follower2-metadata-%d_private_ip_addr' % (i)])
    for i in range(SHARDS):
        all_ips.append(machines['leader-%d_private_ip_addr' % (i)])
        all_ips.append(machines['follower1-%d_private_ip_addr' % (i)])
        all_ips.append(machines['follower2-%d_private_ip_addr' % (i)])

    with Pool(processes=len(all_ips)) as pool:
        results = list(tqdm(pool.imap(git_pull, all_ips)))

    print("Done updating all machines")

def cleanup_all_disks():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    all_ips = []
    for i in range(METADATA_SHARDS):
        all_ips.append(machines['leader-metadata-%d_private_ip_addr' % (i)])
        all_ips.append(machines['follower1-metadata-%d_private_ip_addr' % (i)])
        all_ips.append(machines['follower2-metadata-%d_private_ip_addr' % (i)])
    for i in range(SHARDS):
        all_ips.append(machines['leader-%d_private_ip_addr' % (i)])
        all_ips.append(machines['follower1-%d_private_ip_addr' % (i)])
        all_ips.append(machines['follower2-%d_private_ip_addr' % (i)])

    with Pool(processes=len(all_ips)) as pool:
        results = list(tqdm(pool.imap(cleanup_disk, all_ips)))
 

def download_to_leader(ip_addr):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    data_config = loadPropertyFile(DATA_CONFIG_FILE)
    executeRemoteCommand(getHostName(ip_addr), "cd shark/scripts/s3; sudo -E python3 download_from_s3.py %s" % (data_config["s3_prefix"]), key=properties["secret_key_path"], flags="-A")

def download_to_leaders():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)
    for i in range(METADATA_SHARDS):
        executeRemoteCommand(getHostName(machines['leader-metadata-%d_private_ip_addr' % (i)]), "mkdir ~/.aws", key=properties["secret_key_path"], flags="-A")
        sendFile('~/.aws/credentials', getHostName(machines['leader-metadata-%d_private_ip_addr' % (i)]), "~/.aws/", key=properties["secret_key_path"])
    for i in range(SHARDS):
        executeRemoteCommand(getHostName(machines['leader-%d_private_ip_addr' % (i)]), "mkdir ~/.aws", key=properties["secret_key_path"], flags="-A")
        sendFile('~/.aws/credentials', getHostName(machines['leader-%d_private_ip_addr' % (i)]), "~/.aws/", key=properties["secret_key_path"])
    ips = [machines['leader-%d_private_ip_addr' % (i)] for i in range(SHARDS)]
    ips.extend(machines['leader-metadata-%d_private_ip_addr' % (i)] for i in range(METADATA_SHARDS))
    with Pool(processes=len(ips)) as pool:
        results = list(tqdm(pool.imap(download_to_leader, ips)))

def stop():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    for i in range(SHARDS):
        stop_ec2_instance(properties["region"], "leader-%d" % (i))
        stop_ec2_instance(properties["region"], "follower1-%d" % (i))
        stop_ec2_instance(properties["region"], "follower2-%d" % (i))
    for i in range(METADATA_SHARDS):
        stop_ec2_instance(properties["region"], "leader-metadata-%d" % (i))
        stop_ec2_instance(properties["region"], "follower1-metadata-%d" % (i))
        stop_ec2_instance(properties["region"], "follower2-metadata-%d" % (i))

def teardown():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    for i in range(SHARDS):
        terminate_ec2_instance(properties["region"], "leader-%d" % (i))
        terminate_ec2_instance(properties["region"], "follower1-%d" % (i))
        terminate_ec2_instance(properties["region"], "follower2-%d" % (i))
    for i in range(METADATA_SHARDS):
        terminate_ec2_instance(properties["region"], "leader-metadata-%d" % (i))
        terminate_ec2_instance(properties["region"], "follower1-metadata-%d" % (i))
        terminate_ec2_instance(properties["region"], "follower2-metadata-%d" % (i))

def start_all_web_servers():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)
    data_config = loadPropertyFile(DATA_CONFIG_FILE)
    for i in range(SHARDS):
        executeRemoteCommand(getHostName(machines['follower1-%d_private_ip_addr' % (i)]), "source /home/ubuntu/.profile; cd shark; if pgrep webfollower; then sudo pkill webfollower; fi; sudo nohup /usr/local/go/bin/go run webcmd/webfollower/webfollower.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -idx=1 -numentries=%d -entrylen=%d -maxstashlen=%d -db_idx=%d -pad_to_gb=%d -half_fill_stash=%s > out_%d 2>&1 &" % (machines["leader-%d_private_ip_addr" % (i)], machines["follower1-%d_private_ip_addr" % (i)], machines["follower2-%d_private_ip_addr" % (i)], data_config["numentries"], data_config["entrylen"], data_config["maxstashlen"], i, data_config["pad_to_gb"], data_config["half_fill_stash"], i), key=properties["secret_key_path"], flags="-A")
        executeRemoteCommand(getHostName(machines['follower2-%d_private_ip_addr' % (i)]), "source /home/ubuntu/.profile; cd shark; if pgrep webfollower; then sudo pkill webfollower; fi; sudo nohup /usr/local/go/bin/go run webcmd/webfollower/webfollower.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -idx=2 -numentries=%d -entrylen=%d -maxstashlen=%d -db_idx=%d -pad_to_gb=%d -half_fill_stash=%s > out_%d 2>&1 &" % (machines["leader-%d_private_ip_addr" % (i)], machines["follower1-%d_private_ip_addr" % (i)], machines["follower2-%d_private_ip_addr" % (i)], data_config["numentries"], data_config["entrylen"], data_config["maxstashlen"], i, data_config["pad_to_gb"], data_config["half_fill_stash"], i), key=properties["secret_key_path"], flags="-A")
        executeRemoteCommand(getHostName(machines['leader-%d_private_ip_addr' % (i)]), "source /home/ubuntu/.profile; cd shark; if pgrep webleader; then sudo pkill webleader; fi; sudo nohup /usr/local/go/bin/go run webcmd/webleader/webleader.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -numentries=%d -entrylen=%d -maxstashlen=%d -db_idx=%d -html=%s -pad_to_gb=%d -half_fill_stash=%s > out_%d 2>&1 &" % (machines["leader-%d_private_ip_addr" % (i)], machines["follower1-%d_private_ip_addr" % (i)], machines["follower2-%d_private_ip_addr" % (i)], data_config["numentries"], data_config["entrylen"], data_config["maxstashlen"], i, data_config["htmlfiles"][i], data_config["pad_to_gb"], data_config["half_fill_stash"], i), key=properties["secret_key_path"], flags="-A")
    # Start metadata servers
    for i in range(METADATA_SHARDS):
        executeRemoteCommand(getHostName(machines['follower1-metadata-%d_private_ip_addr' % (i)]), "source /home/ubuntu/.profile; cd shark; if pgrep webfollower; then sudo pkill webfollower; fi; sudo nohup /usr/local/go/bin/go run webcmd/webfollower/webfollower.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -idx=1 -numentries=%d -entrylen=%d -maxstashlen=%d -db_idx=%d -pad_to_gb=%d -half_fill_stash=%s > out_%d 2>&1 &" % (machines["leader-metadata-%d_private_ip_addr" % (i)], machines["follower1-metadata-%d_private_ip_addr" % (i)], machines["follower2-metadata-%d_private_ip_addr" % (i)], data_config["metadata_numentries"], data_config["metadata_entrylen"], data_config["metadata_maxstashlen"], SHARDS, data_config["metadata_pad_to_gb"], data_config["half_fill_stash"], SHARDS), key=properties["secret_key_path"], flags="-A")
        executeRemoteCommand(getHostName(machines['follower2-metadata-%d_private_ip_addr' % (i)]), "source /home/ubuntu/.profile; cd shark; if pgrep webfollower; then sudo pkill webfollower; fi; sudo nohup /usr/local/go/bin/go run webcmd/webfollower/webfollower.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -idx=2 -numentries=%d -entrylen=%d -maxstashlen=%d -db_idx=%d -pad_to_gb=%d -half_fill_stash=%s > out_%d 2>&1 &" % (machines["leader-metadata-%d_private_ip_addr" % (i)], machines["follower1-metadata-%d_private_ip_addr" % (i)], machines["follower2-metadata-%d_private_ip_addr" % (i)], data_config["metadata_numentries"], data_config["metadata_entrylen"], data_config["metadata_maxstashlen"], SHARDS, data_config["metadata_pad_to_gb"], data_config["half_fill_stash"], SHARDS), key=properties["secret_key_path"], flags="-A")
        executeRemoteCommand(getHostName(machines['leader-metadata-%d_private_ip_addr' % (i)]), "source /home/ubuntu/.profile; cd shark; if pgrep webleader; then sudo pkill webleader; fi; sudo nohup /usr/local/go/bin/go run webcmd/webleader/webleader.go -leaderIP=%s -follower1IP=%s -follower2IP=%s -numentries=%d -entrylen=%d -maxstashlen=%d -db_idx=%d -html=%s -pad_to_gb=%d -half_fill_stash=%s > out_%d 2>&1 &" % (machines["leader-metadata-%d_private_ip_addr" % (i)], machines["follower1-metadata-%d_private_ip_addr" % (i)], machines["follower2-metadata-%d_private_ip_addr" % (i)], data_config["metadata_numentries"], data_config["metadata_entrylen"], data_config["metadata_maxstashlen"], SHARDS, data_config["metadata_htmlfile"], data_config["metadata_pad_to_gb"], data_config["half_fill_stash"], i), key=properties["secret_key_path"], flags="-A")
    sys.stdout.flush()

def startAll():
    #provision()
    
    ##get_ips()
    #setup_all()
    #update_all()

    download_to_leaders()
    
    #update_all()
    start_all_web_servers()

    #print(out)
    #stop()
    #teardown()

if __name__ == "__main__":
    startAll()
