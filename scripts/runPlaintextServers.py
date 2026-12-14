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
USE_WAN=True
SHARDS=5

DBDIR="/fasttmp0/compressed_data_mitnews"
# EC2 Name prefix for the baseline instances.  The default ("") keeps the
# original names leader-<i>, which collide with runWebServers.py's data
# leaders; scripts/web_deploy.py sets "baseline-" and its own MACHINES_FILE.
INSTANCE_PREFIX=""
S3PREFIX="raw_data/"

def getHostName(ip_addr):
    return f"{USERNAME}@{ip_addr}"
 

def provision():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)
    az = properties["placement"]
    if az == "default":
        az = None

    for i in range(SHARDS):
        start_ec2_instance(properties["region"], properties["ami_id_x86"], properties["leader_instance_type"], properties["security"], properties["disk_size"], az, properties["keyname"], INSTANCE_PREFIX + "leader-%d" % (i))
    
def get_ips():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    if SHARDS > 0:
        with Pool(processes=SHARDS) as pool:
            ips = pool.starmap(wait_for_initialized_ip_address, [(properties["region"], INSTANCE_PREFIX + "leader-%d" % (i)) for i in range(SHARDS)])
        for i in range(SHARDS):
            machines['leader-%d_ip_addr' % (i)], machines['leader-%d_private_ip_addr' % i] = ips[i]
    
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
    for i in range(SHARDS):
        shard_ips.append(machines['leader-%d_private_ip_addr' % (i)])

    if SHARDS > 0:
        with Pool(processes=len(shard_ips)) as pool:
            args = [(shard_ips[i], True) for i in range(len(shard_ips))]
            results = list(tqdm(pool.starmap(setup_machine, args)))

    if SHARDS > 0:
        with Pool(processes=len(shard_ips)) as pool:
            results = list(tqdm(pool.imap(setup_disk, shard_ips)))
    print("Done setting up all machines")

def update_all():
    machines = loadPropertyFile(MACHINES_FILE)
    all_ips = []
    # TODO: Make this parallel
    for i in range(SHARDS):
        all_ips.append(machines['leader-%d_private_ip_addr' % (i)])

    with Pool(processes=len(all_ips)) as pool:
        results = list(tqdm(pool.imap(git_pull, all_ips)))

    print("Done updating all machines")

def cleanup_all_disks():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)
    all_ips = []

    for i in range(SHARDS):
        all_ips.append(machines['leader-%d_private_ip_addr' % (i)])

    with Pool(processes=len(all_ips)) as pool:
        results = list(tqdm(pool.imap(cleanup_disk, all_ips)))
 

def download_to_leader(ip_addr):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    executeRemoteCommand(getHostName(ip_addr), "mkdir ~/.aws", key=properties["secret_key_path"], flags="-A")
    sendFile('~/.aws/credentials', getHostName(ip_addr), "~/.aws/", key=properties["secret_key_path"])
    executeRemoteCommand(getHostName(ip_addr), "sudo apt-get install -y zip; cd shark/scripts/s3; sudo -E python3 download_from_s3.py %s; sudo unzip %s -d /fasttmp0 > /dev/null" % (S3PREFIX, DBDIR + ".zip"), key=properties["secret_key_path"], flags="-A")

def download_to_leaders():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)
    for i in range(SHARDS):
        ips = [machines['leader-%d_private_ip_addr' % (i)] for i in range(SHARDS)]
    with Pool(processes=len(ips)) as pool:
        results = list(tqdm(pool.imap(download_to_leader, ips)))

def stop():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    for i in range(SHARDS):
        stop_ec2_instance(properties["region"], INSTANCE_PREFIX + "leader-%d" % (i))

def teardown():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    for i in range(SHARDS):
        terminate_ec2_instance(properties["region"], INSTANCE_PREFIX + "leader-%d" % (i))

def start_all_web_servers():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)
    for i in range(SHARDS):
        executeRemoteCommand(getHostName(machines['leader-%d_private_ip_addr' % (i)]), "source /home/ubuntu/.profile; cd shark; if pgrep webbaseline; then sudo pkill webbaseline; fi; sudo nohup /usr/local/go/bin/go run webcmd/webbaseline/webbaseline.go -port=%d -dbDirectory=%s > out_%d 2>&1 &" % (9990+i, DBDIR, i), key=properties["secret_key_path"], flags="-A")
    # Start metadata servers
    sys.stdout.flush()

def startAll():
    #provision()
    #get_ips()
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
