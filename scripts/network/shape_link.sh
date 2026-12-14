#!/bin/bash
# Shape egress traffic on IFACE to each PEER_IP with its own netem queue
# (ONE_WAY_DELAY, RATE); all other traffic goes to a default queue.
#
#   shape_link.sh IFACE ONE_WAY_DELAY RATE DEFAULT PEER_IP...
#
# DEFAULT is "none" (plain fq_codel) or netem arguments for everything else,
# e.g. "rate 10GBps delay 2.5ms" to keep network/wan.sh's setting between
# servers.  Run it on both ends of a link with half the RTT each, e.g. for a
# 50 ms RTT / 100 Mbps client link:
#   servers: shape_link.sh ens5 25ms 100mbit "rate 10GBps delay 2.5ms" <proxy public IP>
#   proxy:   shape_link.sh <iface> 25ms 100mbit none <server IP> ...
# Each peer gets its own queue, so each proxy<->server pair is its own
# 100 Mbps link.  "shape_link.sh IFACE clear" removes the shaping.
set -e
IF=$1
if [ "$2" = clear ]; then
    sudo tc qdisc del dev "$IF" root 2>/dev/null || true
    exit 0
fi
D=$2; R=$3; DEF=$4; shift 4
N=$#
if [ "$N" -lt 1 ] || [ "$N" -gt 15 ]; then
    echo "need 1-15 peer IPs" >&2; exit 1
fi
BANDS=$((N + 1))
PRIOMAP=$(for _ in $(seq 16); do printf "%d " "$N"; done)   # every TOS -> default band
sudo tc qdisc del dev "$IF" root 2>/dev/null || true
sudo tc qdisc add dev "$IF" root handle 1: prio bands "$BANDS" priomap $PRIOMAP
# tc reads class minors and qdisc handles as hex: band 10 is 1:a.
i=1
for ip in "$@"; do
    c=$(printf %x "$i")
    sudo tc qdisc add dev "$IF" parent 1:$c handle $((i * 10)): netem delay "$D" rate "$R" limit 100000
    sudo tc filter add dev "$IF" parent 1: protocol ip prio 1 u32 match ip dst "$ip"/32 flowid 1:$c
    i=$((i + 1))
done
if [ "$DEF" = none ]; then
    sudo tc qdisc add dev "$IF" parent 1:$(printf %x "$BANDS") handle 999: fq_codel
else
    sudo tc qdisc add dev "$IF" parent 1:$(printf %x "$BANDS") handle 999: netem $DEF
fi
echo "$IF: $N peer(s) at delay $D rate $R; default: $DEF"
