package main

import (
	"flag"
	"fmt"
	"log"
	"net/http"
	"net/rpc"

	"lightweb/codec"
	"lightweb/plaintext_baseline"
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
	dbDirectory := flag.String("dbDirectory", "", "directory containing db")
	flag.Parse()
	plaintextServer := plaintext_baseline.NewLeaderServer(*dbDirectory)
	rpc.Register(plaintextServer)

	server := &http.Server{
		Addr: fmt.Sprintf(":%v", *port),
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			handleHTTP(w, r)
		}),
	}

	log.Printf("Starting web server on port %v", *port)
	log.Fatal(server.ListenAndServe())
}
