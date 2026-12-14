// Based on: https://medium.com/@mlowicki/http-s-proxy-in-golang-in-less-than-100-lines-of-code-6a51c2f2c38c

package main

import (
	"flag"
	"fmt"
	"log"
	"net/http"
	"net/rpc"

	"lightweb/codec"
	"lightweb/filedb"
	"lightweb/net"
	"lightweb/oram"
	"lightweb/params"
	"os"
)

func handleHTTP(w http.ResponseWriter, req *http.Request) {
	fmt.Println(req)
	fmt.Println(req.URL)
	fmt.Println(req.Body)
	codec := codec.NewServerCodec(w, req)
	rpc.ServeRequest(codec)
}

func main() {
	port := flag.Int("port", 9990, "server port")
	leaderIP := flag.String("leaderIP", "127.0.0.1", "IP address of leader")
	follower1IP := flag.String("follower1IP", "127.0.0.1", "IP address of follower 1")
	follower2IP := flag.String("follower2IP", "127.0.0.1", "IP address of follower 2")
	numentries := flag.Int("numentries", 1024, "number of entries")
	maxstashlen := flag.Int("maxstashlen", 32, "max stash length")
	entrylen := flag.Int("entrylen", 65536, "entry length")
	htmlfile := flag.String("html", "", "path to file db")
	db_idx := flag.Int("db_idx", 0, "index of db")
	pad_to_gb := flag.Int("pad_to_gb", 0, "pad to gb")
	startAddr := flag.Int("startaddr", 0, "start address")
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
	config := &net.NetworkConfig{
		Ports:   ports,
		IPAddrs: []string{*leaderIP, *follower1IP, *follower2IP},
	}
	net := net.NewTCPNetwork(0, config)

	/*
		var addrs []string
		if *urlfile == "" {
			addrs = makeTestURLs(*numentries)
		} else {
			addrs = getURLsFromFile(*urlfile)
		}*/
	// TODO: make sure that this doesn't break anything with URLs

	entries_to_submit := *numentries
	/*if *pad_to_gb > 0 {
		total_entries := *pad_to_gb * 1024 * 1024 * 1024 / *entrylen
		if total_entries > *numentries {
			in_file, err := os.OpenFile(*htmlfile, os.O_RDWR, 0666)
			if err != nil {
				panic(err)
			}
			defer in_file.Close()
			dbFiles = filedb.CreateRandom(total_entries, *entrylen)
			for _, file := range dbFiles {
				defer os.Remove(file)
			}
			db := filedb.Open(dbFiles, total_entries, *entrylen)
			buf := make([]byte, *entrylen)
			for i := 0; i < *numentries; i++ {
				if i%10000 == 0 {
					fmt.Printf("Processed %d/%d entries\n", i, *numentries)
				}
				in_file.ReadAt(buf, int64(i**entrylen))
				db.Put(i, buf)
			}
			db.Close()
			defer db.Destroy()
			entries_to_submit = total_entries
		}
	}*/
	in_file, err := os.OpenFile(*htmlfile, os.O_RDWR, 0666)
	if err != nil {
		panic(err)
	}
	defer in_file.Close()
	dbFiles := filedb.CreateTmp(*numentries, *entrylen)
	db := filedb.Open(dbFiles, *numentries, *entrylen)
	for _, file := range dbFiles {
		defer os.Remove(file)
	}
	buf := make([]byte, *entrylen)
	for i := 0; i < *numentries; i++ {
		in_file.ReadAt(buf, int64(i**entrylen))
		db.Put(i, buf)
	}
	if *pad_to_gb > 0 {
		entries_to_submit = *pad_to_gb * 1024 * 1024 * 1024 / *entrylen
	}
	fmt.Printf("Num entries: %d, max stash len: %d, entry len: %d, start addr: %d\n", entries_to_submit, *maxstashlen, *entrylen, *startAddr)
	lightweb := oram.NewLeaderServer(net, dbFiles, entries_to_submit, *maxstashlen, *entrylen, *startAddr, *numentries, *half_fill_stash)
	rpc.Register(lightweb)

	//l.Query(5)
	server := &http.Server{
		Addr: fmt.Sprintf(":%v", *port+*db_idx),
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			handleHTTP(w, r)
		}),
	}

	log.Printf("Starting web server on port %v", *port+*db_idx)
	log.Fatal(server.ListenAndServe())
}
