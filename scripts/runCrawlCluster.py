from util.ssh_util import *
from util.prop_util import *
from util.ec2_util import *
from util.math_util import *
import multiprocessing
from tqdm import tqdm
from multiprocessing import Pool

PROJECT="shark"
USERNAME="ubuntu"

EC2_PROPERTIES_FILE="cc_config/ec2.json"
MACHINES_FILE="cc_config/machines.json"

NUM_WORKERS = 100
CHUNK_SIZE = 100
def getHostName(ip_addr):
    return f"{USERNAME}@{ip_addr}"
 

def provision():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    # Start the leader and follower instances
    for i in range(NUM_WORKERS):
        start_ec2_instance(properties["region"], properties["ami_id"], properties["instance_type"], properties["security"], properties["disk_size"], properties["keyname"], "worker-%d" % (i))

def get_ips():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    with Pool(processes=NUM_WORKERS) as pool:
        ips = pool.starmap(wait_for_initialized_ip_address, [(properties["region"], "worker-%d" % (i)) for i in range(NUM_WORKERS)])
    
    for i in range(NUM_WORKERS):
        machines['worker-%d_ip_addr' % (i)] = ips[i]

    with open(MACHINES_FILE, 'w') as f:
        json.dump(machines, f)

def setup_machine(ip_addr):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    executeRemoteCommand(getHostName(ip_addr), "ssh-keyscan github.com >> ~/.ssh/known_hosts; sudo apt-get update; sudo apt-get install -y python3-venv; mkdir /home/ubuntu/.aws; git clone git@github.com:edauterman/shark.git; cd shark/scripts/cc/datafiltering; python3 -m venv venv; source venv/bin/activate; pip3 install -r requirements.txt; mkdir download; mkdir upload", key=properties["secret_key_path"], flags="-A")
    sendFile("~/.aws/credentials", getHostName(ip_addr), "/home/ubuntu/.aws/credentials", key=properties["secret_key_path"])

def setup_all():
    machines = loadPropertyFile(MACHINES_FILE)
    # TODO: Make this parallel
    
    with Pool(processes=NUM_WORKERS) as pool:
        results = list(tqdm(pool.imap(setup_machine, [machines['worker-%d_ip_addr' % (i)] for i in range(NUM_WORKERS)])))
    print(results)

def teardown():
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    with Pool(processes=NUM_WORKERS) as pool:
        pool.starmap(terminate_ec2_instance, [(properties["region"], "worker-%d" % (i)) for i in range(NUM_WORKERS)])

def run_worker(ip_addr, idx):
    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    out =  executeRemoteCommandWithOutputReturn(getHostName(ip_addr), "cd shark/scripts/cc/datafiltering; source venv/bin/activate; python3 main.py --idx=%d --chunk_size=%d" % (idx, CHUNK_SIZE), key=properties["secret_key_path"], flags="-A")
    print(out)

def runExperiment():
    provision()
    get_ips()
    setup_all()

    properties = loadPropertyFile(EC2_PROPERTIES_FILE)
    machines = loadPropertyFile(MACHINES_FILE)

    with Pool(processes=NUM_WORKERS) as pool:
        results = pool.starmap(run_worker, [(machines['worker-%d_ip_addr' % (i)], i) for i in range(NUM_WORKERS)])

    with open("config/cc_results.txt", "w") as f:
        for result in results:
            if result is not None:
                f.write(result)

    teardown()

runExperiment()
    
