// Based on: https://medium.com/@mlowicki/http-s-proxy-in-golang-in-less-than-100-lines-of-code-6a51c2f2c38c

package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"lightweb/codec"
	"log"
	"mime"
	"net/http"
	"net/rpc"
	"net/url"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"time"

	"lightweb/plaintext_baseline"
	"lightweb/webstats"

	"github.com/klauspost/compress/zstd"
)

// Default baseline server addresses (all on this machine). To reach a
// deployment, pass -servers with a file written by scripts/web_deploy.py.
var PLAINTEXT_SERVER_IPS = []string{
	"http://localhost:9990",
	"http://localhost:9991",
	"http://localhost:9992",
	"http://localhost:9993",
	"http://localhost:9994",
}

var balanceIndex = 0

var NUM_SERVERS = len(PLAINTEXT_SERVER_IPS)

const TELEMETRY_SECONDS = 10
const COMPRESS_DATA = true

var idxLock sync.Mutex

var totalBytesDownloaded = 0
var totalBytesUploaded = 0
var telemetryLock sync.Mutex

var clients []*rpc.Client

// Per-page counters for measurement scripts (-stats-addr; see lightweb/webstats).
var stats = webstats.New("baseline")

func getPlaintextServerIP(index int) string {
	//return "http://localhost:9990"
	return PLAINTEXT_SERVER_IPS[index]
}

func stripQuery(query string) string {
	stripped_query := strings.TrimPrefix(query, "https://")
	stripped_query = strings.TrimPrefix(stripped_query, "http://")
	if stripped_query[len(stripped_query)-1] == '/' {
		stripped_query = stripped_query + "index.html"
	}
	return stripped_query
}

func printTelemetry() {
	ticker := time.NewTicker(TELEMETRY_SECONDS * time.Second)
	defer ticker.Stop()
	for {
		select {
		case <-ticker.C:
			telemetryLock.Lock()
			fmt.Printf("Total bytes uploaded: %d\n", totalBytesUploaded)
			fmt.Printf("Total bytes downloaded: %d\n", totalBytesDownloaded)
			telemetryLock.Unlock()
		}
	}
}

func handleHTTP(w http.ResponseWriter, req *http.Request) {
	reqID := stats.RequestStart(req.URL.String())
	respBytes := 0 // stays 0 if the resource isn't found
	defer func() { stats.RequestEnd(reqID, respBytes) }()
	idxLock.Lock()
	currIdx := balanceIndex
	balanceIndex = (balanceIndex + 1) % NUM_SERVERS
	idxLock.Unlock()
	var resp plaintext_baseline.PlaintextReadReply
	query := stripQuery(req.URL.String()) + ".zst"
	telemetryLock.Lock()
	totalBytesUploaded += len(query)
	telemetryLock.Unlock()
	stats.AddBytes(int64(len(query)), 0)
	err := clients[currIdx].Call("LeaderServer.PlaintextRead", &plaintext_baseline.PlaintextReadArgs{Query: query}, &resp)
	if err != nil {
		log.Printf("Failed to do query for URL %s: %s", req.URL.String(), err)
		return
	}
	result := resp.Data
	telemetryLock.Lock()
	totalBytesDownloaded += len(result)
	telemetryLock.Unlock()
	stats.AddBytes(0, int64(len(result)))
	// Copy response back to client
	//for k, vv := range req.Header {
	//	for _, v := range vv {
	//		w.Header().Add(k, v)
	//	}
	//}

	// Get MIME type from extension
	// Strip query string

	if COMPRESS_DATA {
		decoder, err := zstd.NewReader(nil)
		if err != nil {
			panic("Error creating ZSTD decoder: " + err.Error())
		}
		defer decoder.Close()

		decodedData, err := decoder.DecodeAll([]byte(result), nil)
		if err != nil {
			panic("Error decoding ZSTD data: " + err.Error())
		}
		result = string(decodedData)
	}

	u, err := url.Parse(req.URL.String())
	if err != nil {
		panic(err)
	}
	ext := filepath.Ext(u.Path)           // get ".css"
	mimeType := mime.TypeByExtension(ext) // e.g., ".css", ".js", etc.
	if mimeType == "" {
		mimeType = "text/html" // fallback
	}

	// Set Content-Type header
	w.Header().Set("Content-Type", mimeType)
	w.Header().Del("X-Content-Type-Options") // Make sure 'nosniff' is not set
	w.WriteHeader(200)                       // write OK
	io.WriteString(w, result)
	respBytes = len(result)
}

func main() {
	servers := flag.String("servers", "", "JSON file with server addresses (\"baseline\": [\"http://host:port\", ...], written by scripts/web_deploy.py); default: the compiled-in list")
	statsAddr := flag.String("stats-addr", "127.0.0.1:8889", "address for the per-page stats endpoint (GET /stats, POST /reset); empty disables it")
	flag.Parse()
	if *servers != "" {
		f, err := os.ReadFile(*servers)
		if err != nil {
			log.Fatalf("reading -servers %s: %v", *servers, err)
		}
		var s webstats.Servers
		if err := json.Unmarshal(f, &s); err != nil || len(s.Baseline) == 0 {
			log.Fatalf("-servers %s: need a non-empty \"baseline\" list (%v)", *servers, err)
		}
		PLAINTEXT_SERVER_IPS = s.Baseline
	}
	NUM_SERVERS = len(PLAINTEXT_SERVER_IPS)
	clients = make([]*rpc.Client, NUM_SERVERS)
	stats.Serve(*statsAddr)
	go printTelemetry()

	for i := 0; i < len(PLAINTEXT_SERVER_IPS); i++ {
		var c *codec.ClientCodec
		fmt.Printf("Initializing client for server %d\n", i)
		c = codec.NewClientCodec(getPlaintextServerIP(i))
		fmt.Printf("Plaintext server IP: %s\n", getPlaintextServerIP(i))
		client := rpc.NewClientWithCodec(c)
		clients[i] = client
		defer client.Close()
	}

	log.Println("Initialized client")

	server := &http.Server{
		Addr: ":8888",
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			if r.Method == http.MethodConnect {
				// Skip HTTPS CONNECT requests
				//fmt.Println("CONNECT not supported")
				http.Error(w, "CONNECT not supported", http.StatusMethodNotAllowed)
				return
			}
			handleHTTP(w, r)
		}),
		// Disable HTTP/2.
		// TLSNextProto: make(map[string]func(*http.Server, *tls.Conn, http.Handler)),
	}
	log.Fatal(server.ListenAndServe())
}
