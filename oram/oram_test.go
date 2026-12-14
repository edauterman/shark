package oram

import (
	"bufio"
	"fmt"
	"lightweb/filedb"
	"lightweb/mpc"
	"lightweb/net"
	"lightweb/utils"
	"math/big"
	"os"
	"runtime"
	"runtime/pprof"
	"testing"
	"time"
)

// isStashTagForm reports whether tag lies in the order-2^128 subgroup of Z_p^*,
// where all Legendre Gold PRF outputs (k+x)^g live. A uniformly random element
// of Z_p passes this check with probability ~2^-256.
func isStashTagForm(tag *big.Int) bool {
	exp := new(big.Int).Lsh(big.NewInt(1), 128)
	return new(big.Int).Exp(tag, exp, mpc.LegModulusGold).Cmp(big.NewInt(1)) == 0
}

func TestAccess(t *testing.T) {
	nets := net.NewTestNetwork(3, MAX_TOTAL_WORKERS)

	log_numentries := 11
	entrylen := 8
	// make numqueries large enough to test redoing setup
	numqueries := 100
	queries := utils.MakeTestQueries(1<<log_numentries, numqueries)

	done := make(chan bool)
	dbFiles := filedb.CreateRandom(1<<log_numentries, entrylen)
	for _, file := range dbFiles {
		defer os.Remove(file)
	}
	startAddr := 0

	results := make([][]byte, numqueries)
	go func() {
		c := NewClient()
		l := NewLeader(dbFiles, startAddr, nets[0], nil, 1<<log_numentries, 1<<(log_numentries/2+log_numentries%2), entrylen, 0)
		l.Setup()
		l.FillStash(10)
		for _, tag := range l.stashtags {
			if !isStashTagForm(tag) {
				t.Errorf("filler stash tag not in order-2^128 subgroup")
			}
		}
		for i := 0; i < numqueries; i++ {
			args := c.PrepQuery(uint64(queries[i]))
			r1, r2 := l.Query(args.Addr0, args.Addr1)
			results[i] = c.DecodeReply(&ReadReply{Data0: r1, Data1: r2})
			// Every revealed stash tag (real or dummy) must look like a PRF output.
			// (The stash is empty right after a Setup rerun.)
			if n := len(l.stashtags); n > 0 && !isStashTagForm(l.stashtags[n-1]) {
				t.Errorf("stash tag from query %d (addr %d) not in order-2^128 subgroup", i, queries[i])
			}
			// A repeated query must hit the stash and add a dummy tag, so no tag
			// may appear twice in the stash. A duplicate means the stash lookup
			// missed (results stay correct, since items also remain in the DB).
			if n := len(l.stashtags); n > 0 {
				for j := 0; j < n-1; j++ {
					if l.stashtags[j].Cmp(l.stashtags[n-1]) == 0 {
						t.Errorf("query %d (addr %d) missed the stash: duplicate stash tag", i, queries[i])
						break
					}
				}
			}
		}
		done <- true
	}()

	go func() {
		f := NewFollower(1, nets[1], nil, 1<<log_numentries, 1<<(log_numentries/2+log_numentries%2), entrylen, 0)
		f.Setup()
		f.FillStash(10)
		for i := 0; i < numqueries; i++ {
			f.Query()
		}
		f.Destroy()
		done <- true
	}()

	go func() {
		f := NewFollower(2, nets[2], nil, 1<<log_numentries, 1<<(log_numentries/2+log_numentries%2), entrylen, 0)
		f.Setup()
		f.FillStash(10)
		for i := 0; i < numqueries; i++ {
			f.Query()
		}
		f.Destroy()
		done <- true
	}()

	for i := 0; i < 3; i++ {
		<-done
	}

	db := filedb.Open(dbFiles, 1<<log_numentries, entrylen)
	for i := 0; i < numqueries; i++ {
		got := results[i]
		expected := make([]byte, entrylen)
		db.Get(queries[i], expected)
		if len(got) != len(expected) {
			t.Errorf("Length mismatch: expected %d, got %d", len(expected), len(got))
		}
		for j := 0; j < len(got); j++ {
			if got[j] != expected[j] {
				t.Errorf("Byte mismatch at index %d for query %d at %d: expected %d, got %d", j, i, queries[i], expected[j], got[j])
			}
		}
	}
}

func benchAccess(log_numentries int, entrylen int, numqueries int, t *testing.T) {
	nets := net.NewTestNetwork(3, MAX_TOTAL_WORKERS)
	queries := utils.MakeTestQueries(1<<log_numentries, numqueries)

	done := make(chan bool)
	dbFiles := filedb.CreateRandom(1<<log_numentries, entrylen)
	for _, file := range dbFiles {
		defer os.Remove(file)
	}

	start := time.Now()
	var leaderSetup time.Duration
	var querytimes []time.Duration

	startAddr := 0

	results := make([][]byte, numqueries)
	go func() {
		c := NewClient()
		l := NewLeader(dbFiles, startAddr, nets[0], nil, 1<<log_numentries, 1<<(log_numentries/2+log_numentries%2), entrylen, 0)
		l.Setup()
		leaderSetup = time.Since(start)
		for i := 0; i < numqueries; i++ {
			qstart := time.Now()
			args := c.PrepQuery(uint64(queries[i]))
			r1, r2 := l.Query(args.Addr0, args.Addr1)
			results[i] = c.DecodeReply(&ReadReply{Data0: r1, Data1: r2})
			querytimes = append(querytimes, time.Since(qstart))
		}
		done <- true
	}()

	go func() {
		f := NewFollower(1, nets[1], nil, 1<<log_numentries, 1<<(log_numentries/2+log_numentries%2), entrylen, 0)
		f.Setup()
		for i := 0; i < numqueries; i++ {
			f.Query()
		}
		f.Destroy()
		done <- true
	}()

	go func() {
		f := NewFollower(2, nets[2], nil, 1<<log_numentries, 1<<(log_numentries/2+log_numentries%2), entrylen, 0)
		f.Setup()
		for i := 0; i < numqueries; i++ {
			f.Query()
		}
		f.Destroy()
		done <- true
	}()

	for i := 0; i < 3; i++ {
		<-done
	}

	fmt.Printf("Setup time: %s\n", leaderSetup)
	mean, median, total := utils.DurationStats(querytimes)
	fmt.Printf("Mean query time (over %d queries): %s\n", numqueries, mean)
	fmt.Printf("Median query time (over %d queries): %s\n", numqueries, median)
	fmt.Printf("Total query time (to run all %d queries): %s\n", numqueries, total)
	bufio.NewWriter(os.Stdout).Flush()
}

func TestScalingLocal(t *testing.T) {
	maxdbsize_bytes := 16 * (1 << 30)
	for i := 18; i <= 22; i += 1 {
		for j := 16; j <= 16; j += 2 {
			entrylen := 1 << j
			dbsize := float32(entrylen*(1<<i)) / float32(1<<30)
			if entrylen*(1<<i) > maxdbsize_bytes {
				// Avoid running out of disk space
				continue
			}
			f1, _ := os.Create(fmt.Sprintf("cpu_%d_%d.prf", i, j))
			f2, _ := os.Create(fmt.Sprintf("mem_%d_%d.prf", i, j))
			pprof.StartCPUProfile(f1)

			// set num queries to fill up stash once
			logstashsize := (i/2 + i%2)
			//numqueries := 1
			numqueries := 2 //(1 << logstashsize) + 1
			fmt.Printf("----- DB of size = 2^%d, stash size = 2^%d, entrylen = %d (total %f GB)------\n", i, logstashsize, entrylen, dbsize)
			benchAccess(i, entrylen, numqueries, t)
			runtime.GC()
			pprof.StopCPUProfile()
			pprof.WriteHeapProfile(f2)
			f1.Close()
			f2.Close()
		}
	}
}
