package main

import (
	"bufio"
	"flag"
	"fmt"
	"lightweb/filedb"
	"lightweb/net"
	"lightweb/oram"
	"lightweb/utils"
	"log"
	"os"
	"strings"
	"time"
)

func benchAccess(numentries int, padded_numentries int, maxstashlen int, entrylen int, numqueries int, leaderIP string, follower1IP string, follower2IP string, shardIPs []string, numShards int) {
	ports := utils.GetLeaderFollowerPorts(oram.MAX_TOTAL_WORKERS)
	config := &net.NetworkConfig{
		Ports:   ports,
		IPAddrs: []string{leaderIP, follower1IP, follower2IP},
	}
	network := net.NewTCPNetwork(0, config)
	startAddr := 0
	queries := utils.MakeTestQueries(numentries, numqueries)

	var dbFiles []string
	if numShards == 0 {
		dbFiles = filedb.CreateRandom(numentries, entrylen)
		for _, file := range dbFiles {
			defer os.Remove(file)
		}
		log.Printf("DB files created: %v\n", dbFiles)
	} else {
		dbFiles = nil
	}

	/*dbFiles := [8]string{"/fasttmp0/filedb_2969209102", "/fasttmp1/filedb_2047674672",
	"/fasttmp2/filedb_1790082816", "/fasttmp3/filedb_3887026760", "/fasttmp4/filedb_2200298376",
	"/fasttmp5/filedb_349473070", "/fasttmp6/filedb_2647041668", "/fasttmp7/filedb_168921510"}*/

	var leaderSetup time.Duration
	querytimes := make([][]time.Duration, 3)

	results := make([][]byte, numqueries)
	c := oram.NewClient()
	log.Printf("Starting setup")
	start := time.Now()
	l := oram.NewLeader(dbFiles[:], startAddr, network, nil, numentries, maxstashlen, entrylen, numShards)
	l.Setup()
	leaderSetup = time.Since(start)
	setupBytes := network.AllBytesSent()
	fmt.Printf("Setup time: %s\n", leaderSetup)
	fmt.Printf("Setup bytes sent: %d\n", setupBytes)
	bufio.NewWriter(os.Stdout).Flush()
	if padded_numentries > numentries {
		l.PadEntries(padded_numentries)
		fmt.Printf("Finished padding\n")
	}
	l.FillStash(maxstashlen / 2)

	for i := 0; i < numqueries; i++ {
		qstart := time.Now()
		args := c.PrepQuery(uint64(queries[i]))
		r1, r2 := l.Query(args.Addr0, args.Addr1)
		results[i] = c.DecodeReply(&oram.ReadReply{Data0: r1, Data1: r2})
		querytimes[1] = append(querytimes[1], time.Since(qstart))
	}
	mean, median, total := utils.DurationStats(querytimes[1])
	fmt.Printf("Mean query time (over middle %d queries): %s\n", numqueries, mean)
	fmt.Printf("Median query time (over middle %d queries): %s\n", numqueries, median)
	fmt.Printf("Total query time (to run all middle %d queries): %s\n", numqueries, total)

	queryBytes := network.AllBytesSent() - setupBytes
	fmt.Printf("Total query bytes sent: %d\n", queryBytes)
	fmt.Printf("Bytes sent per query: %d\n", queryBytes/int64(numqueries))

	bufio.NewWriter(os.Stdout).Flush()
	filedb.ClearTmp()
	// TODO clean up network
}

func main() {
	leaderIP := flag.String("leaderIP", "127.0.0.1", "IP address of leader")
	follower1IP := flag.String("follower1IP", "127.0.0.1", "IP address of follower 1")
	follower2IP := flag.String("follower2IP", "127.0.0.1", "IP address of follower 2")
	dbsize_gb := flag.Int("dbgb", 8, "Database size in GB")
	stashsize_mb := flag.Int("stashmb", 1024, "Stash size in MB")
	shardIPs := flag.String("shardIPs", "", "IP addresses of shards (comma separated)")
	numShards := flag.Int("numShards", 0, "Number of shards")
	entrybytes := flag.Int("entrybytes", 1<<16, "Entry length in bytes")
	pad_to_gb := flag.Int("pad_to_gb", 0, "pad to gb")
	flag.Parse()
	dbsize_bytes := *dbsize_gb * (1 << 30)
	padded_bytes := *pad_to_gb * (1 << 30)
	stashsize_bytes := *stashsize_mb * (1 << 20)
	entrylen := *entrybytes
	dbsize_entries := dbsize_bytes / entrylen
	padded_numentries := padded_bytes / entrylen
	stashsize_entries := stashsize_bytes / entrylen
	shardIPsList := strings.Split(*shardIPs, ",")
	fmt.Printf("--------------------------------\n")
	fmt.Printf("Data size (GB): %d\n", *dbsize_gb)
	fmt.Printf("Stash size (MB): %d\n", *stashsize_mb)
	fmt.Printf("Entry length (B): %d\n", entrylen)
	// set num queries to fill up stash once
	numqueries := 100
	//numqueries := (1 << logstashsize) - 1
	benchAccess(dbsize_entries, padded_numentries, stashsize_entries, entrylen, numqueries, *leaderIP, *follower1IP, *follower2IP, shardIPsList, *numShards)
}
