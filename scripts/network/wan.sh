bwlimit=10GBps
delay=2.5ms

sudo tc qdisc del dev ens5 root
sudo tc qdisc add dev ens5 root netem rate $bwlimit delay $delay

echo rate $bwlimit delay $delay
