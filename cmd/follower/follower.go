package main

import (
	"flag"
	"fmt"
	"lightweb/filedb"
	"lightweb/net"
	"lightweb/oram"
	"lightweb/utils"
	"strings"
)

func benchAccess(idx int, numentries int, padded_numentries int, maxstashlen int, entrylen int, numqueries int, leaderIP string, follower1IP string, follower2IP string, shardIPs []string, numShards int) {
	ports := utils.GetLeaderFollowerPorts(oram.MAX_TOTAL_WORKERS)
	config := &net.NetworkConfig{
		Ports:   ports,
		IPAddrs: []string{leaderIP, follower1IP, follower2IP},
	}
	network := net.NewTCPNetwork(idx, config)

	f := oram.NewFollower(uint32(idx), network, nil, numentries, maxstashlen, entrylen, numShards)
	f.Setup()
	setupBytes := network.AllBytesSent()
	fmt.Printf("Setup bytes sent: %d\n", setupBytes)
	if padded_numentries > numentries {
		f.PadEntries(padded_numentries)
	}
	f.FillStash(maxstashlen / 2)
	for i := 0; i < numqueries; i++ {
		f.Query()
	}
	queryBytes := network.AllBytesSent() - setupBytes
	fmt.Printf("Total query bytes sent: %d\n", queryBytes)
	fmt.Printf("Bytes sent per query: %d\n", queryBytes/int64(numqueries))
	f.Destroy()
	filedb.ClearTmp()
}

func main() {
	leaderIP := flag.String("leaderIP", "127.0.0.1", "IP address of leader")
	follower1IP := flag.String("follower1IP", "127.0.0.1", "IP address of follower 1")
	follower2IP := flag.String("follower2IP", "127.0.0.1", "IP address of follower 2")
	idx := flag.Int("idx", 1, "index of follower (1 or 2)")
	dbsize_gb := flag.Int("dbgb", 8, "Database size in GB")
	stashsize_mb := flag.Int("stashmb", 1024, "Stash size in MB")
	shardIPs := flag.String("shardIPs", "", "IP addresses of shards (comma separated, send to both followers 1 and 2)")
	numShards := flag.Int("numShards", 0, "Number of shards")
	entrybytes := flag.Int("entrybytes", 1<<16, "Entry length in bytes")
	pad_to_gb := flag.Int("pad_to_gb", 0, "pad to gb")
	flag.Parse()
	dbsize_bytes := *dbsize_gb * (1 << 30)
	padded_bytes := *pad_to_gb * (1 << 30)
	stashsize_bytes := *stashsize_mb * (1 << 20)
	entrylen := *entrybytes
	dbsize_entries := dbsize_bytes / entrylen
	padded_entries := padded_bytes / entrylen
	stashsize_entries := stashsize_bytes / entrylen
	shardIPsList := strings.Split(*shardIPs, ",")

	// set num queries to fill up stash once
	numqueries := 100
	//numqueries := (1 << logstashsize) - 1
	fmt.Printf("----- DB of size = %d GB, stash size = %d MB, entrylen = %d B------\n", *dbsize_gb, *stashsize_mb, entrylen)
	benchAccess(*idx, dbsize_entries, padded_entries, stashsize_entries, entrylen, numqueries, *leaderIP, *follower1IP, *follower2IP, shardIPsList, *numShards)
}
