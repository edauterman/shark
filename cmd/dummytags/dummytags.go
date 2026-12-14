// Command dummytags times only the dummy stash tag generation that Setup does
// since commit f4ff312: one batched Legendre Gold PRF evaluation per stash slot
// (oram.Leader.Setup -> mpc.LegPRFGoldLeaderBatch, oram.Follower.Setup ->
// mpc.LegPRFGoldFollower{1,2}Batch), plus allocating the maxstashlen-sized
// multiplier that Setup uses for it.
//
// Older Refresh measurements predate this step.  Adding the time this command
// reports to them gives an upper bound on Refresh with the current code: it
// assumes the step never overlaps with the rest of Setup.
//
// Run one process per party (followers first, then the leader), with the same
// flags as cmd/leader and cmd/follower:
//
//	dummytags -idx=1 -leaderIP=... -follower1IP=... -follower2IP=... -stashentries=2560,409600
//	dummytags -idx=2 ...
//	dummytags -idx=0 ...
//
// For each stash size the leader prints
//
//	Dummy tags: entries=409600 leader=1m2.3s total=1m45.6s
//
// where leader is the time until the leader's part of Setup returns (what
// cmd/leader's "Setup time" would include) and total is the time until both
// followers have finished their share of the work (the full cost).
package main

import (
	"flag"
	"fmt"
	"lightweb/mpc"
	"lightweb/net"
	"lightweb/oram"
	"lightweb/rand"
	"lightweb/utils"
	"log"
	"math/big"
	"os"
	"strconv"
	"strings"
	"time"
)

func leader(network *net.Network, m int) (time.Duration, time.Duration) {
	start := time.Now()
	prg := rand.RandomPRG()
	prgs := make([]*rand.PRGReader, oram.MAX_TOTAL_WORKERS)
	for i := range prgs {
		prgs[i] = rand.RandomPRG()
	}
	// As in oram.NewLeader (mulBigSetupLeader) and oram.Leader.Setup.
	l := mpc.NewMultiplyBigLeader(network, prgs, m, mpc.LegModulusGold, 1)
	mpc.LegPRFGoldLeaderBatch(l, network, prg, m)
	leaderDone := time.Since(start)
	var done int64
	network.RecvInt(1, &done)
	network.RecvInt(2, &done)
	return leaderDone, time.Since(start)
}

func follower(network *net.Network, idx int, m int) {
	// As in oram.NewFollower (mulBigSetupFollower) and oram.Follower.Setup.
	prg := rand.RandomPRG()
	f := mpc.NewMultiplyBigFollower(network, m, mpc.LegModulusGold, 1)
	zeroKeys := make([]*big.Int, m)
	rShares := make([]*big.Int, m)
	for i := range rShares {
		zeroKeys[i] = big.NewInt(0)
		rShares[i] = prg.Int(mpc.LegModulusGold)
	}
	batchFn := mpc.LegPRFGoldFollower1Batch
	if idx == 2 {
		batchFn = mpc.LegPRFGoldFollower2Batch
	}
	tags := batchFn(f, network, zeroKeys, rShares)
	if len(tags) != m {
		log.Fatalf("got %d tags, want %d", len(tags), m)
	}
	network.SendInt(0, 1)
}

func main() {
	leaderIP := flag.String("leaderIP", "127.0.0.1", "IP address of leader")
	follower1IP := flag.String("follower1IP", "127.0.0.1", "IP address of follower 1")
	follower2IP := flag.String("follower2IP", "127.0.0.1", "IP address of follower 2")
	idx := flag.Int("idx", 0, "party: 0 = leader, 1 or 2 = follower")
	entriesFlag := flag.String("stashentries", "", "comma-separated stash sizes in entries (maxstashlen)")
	reps := flag.Int("reps", 1, "repetitions per stash size")
	flag.Parse()

	var sizes []int
	for _, s := range strings.Split(*entriesFlag, ",") {
		if s = strings.TrimSpace(s); s == "" {
			continue
		}
		m, err := strconv.Atoi(s)
		if err != nil || m <= 0 {
			log.Fatalf("bad -stashentries value %q", s)
		}
		sizes = append(sizes, m)
	}
	if len(sizes) == 0 {
		fmt.Fprintln(os.Stderr, "-stashentries is required")
		os.Exit(2)
	}

	config := &net.NetworkConfig{
		Ports:   utils.GetLeaderFollowerPorts(oram.MAX_TOTAL_WORKERS),
		IPAddrs: []string{*leaderIP, *follower1IP, *follower2IP},
	}
	network := net.NewTCPNetwork(*idx, config)
	for _, m := range sizes {
		for r := 0; r < *reps; r++ {
			if *idx == 0 {
				ld, total := leader(network, m)
				fmt.Printf("Dummy tags: entries=%d leader=%s total=%s\n", m, ld, total)
			} else {
				follower(network, *idx, m)
			}
		}
	}
	if *idx == 0 {
		fmt.Println("Dummy tags: done")
	}
}
