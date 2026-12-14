package main

import (
	"flag"
	"fmt"
	"lightweb/net"
	"lightweb/oram"
	"lightweb/params"
)

func main() {
	leaderIP := flag.String("leaderIP", "127.0.0.1", "IP address of leader")
	follower1IP := flag.String("follower1IP", "127.0.0.1", "IP address of follower 1")
	follower2IP := flag.String("follower2IP", "127.0.0.1", "IP address of follower 2")
	idx := flag.Int("idx", 1, "index of follower (1 or 2)")
	numentries := flag.Int("numentries", 1024, "number of entries")
	maxstashlen := flag.Int("maxstashlen", 32, "max stash length")
	entrylen := flag.Int("entrylen", 1<<16, "entry length")
	db_idx := flag.Int("db_idx", 0, "index of db")
	pad_to_gb := flag.Int("pad_to_gb", 0, "pad to gb")
	half_fill_stash := flag.Bool("half_fill_stash", false, "half fill stash")
	flag.Parse()

	startPort := 8880 + (*db_idx * params.PortOffset)
	currPort := startPort
	ports := make([][][]string, 3)
	for i := 0; i < 3; i++ {
		ports[i] = make([][]string, 3)
		for j := 0; j < 3; j++ {
			ports[i][j] = make([]string, oram.MAX_TOTAL_WORKERS)
			for k := 0; k < oram.MAX_TOTAL_WORKERS; k++ {
				ports[i][j][k] = fmt.Sprintf(":%d", currPort)
				currPort++
			}
		}
	}
	padded_numentries := *numentries
	if *pad_to_gb > 0 {
		padded_numentries = *pad_to_gb * (1 << 30) / *entrylen
	}
	config := &net.NetworkConfig{
		Ports:   ports,
		IPAddrs: []string{*leaderIP, *follower1IP, *follower2IP},
	}
	net := net.NewTCPNetwork(*idx, config)

	f := oram.NewFollower(uint32(*idx), net, nil, *numentries, *maxstashlen, *entrylen, 0)
	f.Setup()
	if *pad_to_gb > 0 {
		f.PadEntries(padded_numentries)
	}
	if *half_fill_stash {
		f.FillStash(*maxstashlen / 2)
	}
	for {
		f.Query()
	}
}
