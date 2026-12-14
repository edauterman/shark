// Command mapmem measures the heap memory of the follower's tag-to-index map
// (oram.Follower.addrMap, a map[uint64]int filled one entry at a time with no
// size hint in recvStreamingFiles) and reports bytes per entry.
//
// Go map memory depends on the entry count relative to its power-of-two bucket
// count, so a map with entries/2^k entries has the same bytes per entry as the
// full-size one.  -scale k measures at that size, which fits in a small
// machine's memory:
//
//	mapmem -entries=1678131200 -scale=7,8,9
//
// prints one line per k plus the extrapolated full-size total.  Run it with the
// same Go version as the experiments (go.mod / scripts/setup_aws_x86.sh).
package main

import (
	"flag"
	"fmt"
	"log"
	"math/rand"
	"runtime"
	"strconv"
	"strings"
)

func heap() uint64 {
	runtime.GC()
	runtime.GC()
	var ms runtime.MemStats
	runtime.ReadMemStats(&ms)
	return ms.HeapAlloc
}

func main() {
	entries := flag.Int("entries", 0, "full-size entry count (n + m)")
	scales := flag.String("scale", "7", "comma-separated k: measure at entries/2^k")
	flag.Parse()
	if *entries <= 0 {
		log.Fatal("-entries is required")
	}
	fmt.Printf("Go %s, full size %d entries\n", runtime.Version(), *entries)
	for _, s := range strings.Split(*scales, ",") {
		k, err := strconv.Atoi(strings.TrimSpace(s))
		if err != nil || k < 0 {
			log.Fatalf("bad -scale value %q", s)
		}
		n := *entries >> k
		before := heap()
		m := make(map[uint64]int) // no size hint, as in oram.Follower.Setup
		r := rand.New(rand.NewSource(1))
		for i := 0; i < n; i++ {
			m[r.Uint64()] = i // keys are PRF outputs: uniformly random 64-bit tags
		}
		used := heap() - before
		per := float64(used) / float64(n)
		fmt.Printf("addrMap: scale=%d entries=%d bytes=%d bytes_per_entry=%.2f full_size_GiB=%.2f\n",
			k, n, used, per, per*float64(*entries)/(1<<30))
		runtime.KeepAlive(m)
	}
}
