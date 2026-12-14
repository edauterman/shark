// Command clientbytes measures the client's upload and download per block
// request with the real encodings: the upload is oram.Client.PrepQuery's two
// encrypted address shares, and the download is two follower replies, each
// wrap.Encrypt of a []share.Share of the block (as in oram.Follower.Query).
// Reply shares are uniformly random, so gob's variable-length uint64 encoding
// makes each reply about 9/8 of the block size.
//
//	clientbytes -entrybytes=1024,32768 -samples=200
//
// prints, per block size, the mean bytes over the samples:
//
//	Client bytes: entrybytes=32768 upload=208.0 download=73828.1
package main

import (
	"flag"
	"fmt"
	"lightweb/oram"
	"lightweb/rand"
	"lightweb/share"
	"lightweb/wrap"
	"log"
	"strconv"
	"strings"
)

func main() {
	sizes := flag.String("entrybytes", "1024,32768", "comma-separated block sizes in bytes")
	samples := flag.Int("samples", 200, "requests to average over")
	flag.Parse()
	c := oram.NewClient()
	prg := rand.RandomPRG()
	for _, s := range strings.Split(*sizes, ",") {
		eb, err := strconv.Atoi(strings.TrimSpace(s))
		if err != nil || eb <= 0 || eb%8 != 0 {
			log.Fatalf("bad -entrybytes value %q (must be a positive multiple of 8)", s)
		}
		var up, down int
		for i := 0; i < *samples; i++ {
			args := c.PrepQuery(uint64(i) * 7919)
			up += len(args.Addr0) + len(args.Addr1)
			for party := 1; party <= 2; party++ {
				res := make([]share.Share, eb/8)
				for j := range res {
					res[j] = share.Share(prg.Uint64())
				}
				down += len(wrap.Encrypt(res, party, 0))
			}
		}
		fmt.Printf("Client bytes: entrybytes=%d upload=%.1f download=%.1f\n",
			eb, float64(up)/float64(*samples), float64(down)/float64(*samples))
	}
}
