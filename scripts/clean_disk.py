import os
import subprocess
import fcntl
import struct
from concurrent.futures import ThreadPoolExecutor
def get_filesystem_capacity(path):
    if not os.path.exists(path):
        return 0
    BLKGETSIZE64 = 0x80081272  # ioctl request code for size in bytes
    with open(path, 'rb') as fd:
        size = fcntl.ioctl(fd, BLKGETSIZE64, b' ' * 8)
    bytes = struct.unpack('Q', size)[0]
    print(f"Path: {path}")
    print(f"Bytes: {bytes}")
    return bytes

def clean_and_init_path(path, alloc_path):
    if os.path.exists(alloc_path):
        subprocess.run(f"sudo umount {path}", shell=True, text=True)
        subprocess.run(f"sudo blkdiscard -f {path}", shell=True, text=True)
    subprocess.run(f"sudo mkfs.ext4 {path}", shell=True, text=True)
    subprocess.run(f"sudo mkdir -p {alloc_path}", shell=True, text=True)
    subprocess.run(f"sudo mount {path} {alloc_path}", shell=True, text=True)

potential_paths = ["/dev/nvme0n1", "/dev/nvme1n1", "/dev/nvme2n1", "/dev/nvme3n1", "/dev/nvme4n1", "/dev/nvme5n1", "/dev/nvme6n1", "/dev/nvme7n1", "/dev/nvme8n1", "/dev/nvme9n1", "/dev/nvme10n1", "/dev/nvme11n1", "/dev/nvme12n1", "/dev/nvme13n1", "/dev/nvme14n1", "/dev/nvme15n1", "/dev/nvme16n1", "/dev/nvme17n1", "/dev/nvme18n1", "/dev/nvme19n1", "/dev/nvme20n1"]
alloc_paths = ["/fasttmp0", "/fasttmp1", "/fasttmp2", "/fasttmp3", "/fasttmp4", "/fasttmp5", "/fasttmp6", "/fasttmp7", "/fasttmp8", "/fasttmp9", "/fasttmp10", "/fasttmp11", "/fasttmp12", "/fasttmp13", "/fasttmp14", "/fasttmp15", "/fasttmp16", "/fasttmp17", "/fasttmp18", "/fasttmp19", "/fasttmp20"]
num_allocated = 0

subprocess.run(["sudo", "pkill", "-f", "leader"])
subprocess.run(["sudo", "pkill", "-f", "follower"])

path_pairs = []


for path in potential_paths:
    if num_allocated == len(alloc_paths):
        break
    if get_filesystem_capacity(path) > 1024 * 1024 * 1024 * 1024:
        path_pairs.append((path, alloc_paths[num_allocated]))
        num_allocated += 1
        print(f"Allocated {path}")
        subprocess.run(f"sudo sh -c 'echo 0 > /sys/block/{path}/queue/read_ahead_kb'", shell=True, text=True)

futures = []
with ThreadPoolExecutor(max_workers=len(path_pairs)) as executor:
    for path, alloc_path in path_pairs:
        futures.append(executor.submit(clean_and_init_path, path, alloc_path))

for future in futures:
    future.result()

