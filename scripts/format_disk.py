import os
import subprocess
import fcntl
import struct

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

def init_path(path, alloc_path):
    subprocess.run(f"sudo mkfs.ext4 {path}", shell=True, text=True)
    subprocess.run(f"sudo mkdir -p {alloc_path}", shell=True, text=True)
    subprocess.run(f"sudo mount {path} {alloc_path}", shell=True, text=True)

potential_paths = ["/dev/nvme0n1", "/dev/nvme1n1", "/dev/nvme2n1", "/dev/nvme3n1", "/dev/nvme4n1", "/dev/nvme5n1", "/dev/nvme6n1", "/dev/nvme7n1", "/dev/nvme8n1", "/dev/nvme9n1", "/dev/nvme10n1"]
alloc_paths = ["/fasttmp0", "/fasttmp1", "/fasttmp2", "/fasttmp3", "/fasttmp4", "/fasttmp5", "/fasttmp6", "/fasttmp7"]
num_allocated = 0

for path in potential_paths:
    if num_allocated == len(alloc_paths):
        break
    if get_filesystem_capacity(path) > 1024 * 1024 * 1024 * 1024:
        init_path(path, alloc_paths[num_allocated])
        num_allocated += 1
        print(f"Allocated {path}")

print(f"Number of allocated disks: {num_allocated}")
