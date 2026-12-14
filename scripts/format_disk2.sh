if [ -e "/dev/nvme1n1" ] && [ $(df --output=avail /dev/nvme1n1 | tail -n 1) -ge 1048576 ]; then
    sudo mkfs.ext4 /dev/nvme1n1
    sudo mkdir -p /fasttmp0
    sudo mount /dev/nvme1n1 /fasttmp0
elif [ -e "/dev/nvme0n1" ] && [ $(df --output=avail /dev/nvme0n1 | tail -n 1) -ge 1048576 ]; then
    sudo mkfs.ext4 /dev/nvme0n1
    sudo mkdir -p /fasttmp0
    sudo mount /dev/nvme0n1 /fasttmp0
fi

if [ -e "/dev/nvme2n1" ] && [ $(df --output=avail /dev/nvme2n1 | tail -n 1) -ge 1048576 ]; then
    sudo mkfs.ext4 /dev/nvme2n1
    sudo mkdir -p /fasttmp1
    sudo mount /dev/nvme2n1 /fasttmp1
fi