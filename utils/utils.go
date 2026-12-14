package utils

import (
	"fmt"
	"sort"
	"time"
)

func MakeTestQueries(numentries int, numqueries int) []int {
	queries := make([]int, numqueries)
	for i := 0; i < numqueries; i++ {
		// Make sure that there are some repeated queries so we test stash
		queries[i] = (i % (numqueries / 10)) % numentries
		//queries[i] = (i / 10) % numentries
		//queries[i] = i % numentries
	}
	return queries
}

func DurationStats(durations []time.Duration) (time.Duration, time.Duration, time.Duration) {
	var sum time.Duration
	for _, d := range durations {
		sum += d
	}

	mean := sum / time.Duration(len(durations))

	var median time.Duration

	// Sort the slice
	sort.Slice(durations, func(i, j int) bool {
		return durations[i] < durations[j]
	})

	n := len(durations)
	if n%2 == 1 {
		// Odd length: return the middle element
		median = durations[n/2]
	}
	// Even length: return the average of the two middle elements
	mid1 := durations[n/2-1]
	mid2 := durations[n/2]
	median = (mid1 + mid2) / 2

	return mean, median, sum
}

func AllDurationStats(durations []time.Duration) (time.Duration, time.Duration, time.Duration, time.Duration, time.Duration) {
	mean, median, sum := DurationStats(durations)
	max := durations[0]
	min := durations[0]
	for _, d := range durations {
		if d > max {
			max = d
		}
		if d < min {
			min = d
		}
	}
	return mean, median, max, min, sum
}

func GetShardPorts(numShards int, maxWorkers int, startPort int) [][][]string {
	currPort := startPort
	shardPorts := make([][][]string, 2)
	for i := 0; i < 2; i++ {
		shardPorts[i] = make([][]string, numShards)
		for j := 0; j < numShards; j++ {
			shardPorts[i][j] = make([]string, maxWorkers)
			for k := 0; k < maxWorkers; k++ {
				shardPorts[i][j][k] = fmt.Sprintf(":%d", currPort)
				currPort++
			}
		}
	}
	return shardPorts
}

func GetLeaderFollowerPorts(maxWorkers int) [][][]string {
	startPort := 7000
	currPort := startPort
	ports := make([][][]string, 3)
	for i := 0; i < 3; i++ {
		ports[i] = make([][]string, 3)
		for j := 0; j < 3; j++ {
			ports[i][j] = make([]string, maxWorkers)
			for k := 0; k < maxWorkers; k++ {
				ports[i][j][k] = fmt.Sprintf(":%d", currPort)
				currPort++
			}
		}
	}
	return ports
}
