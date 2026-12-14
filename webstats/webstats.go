// Package webstats exposes a client proxy's traffic counters over HTTP so a
// measurement script can reset them before loading a page and read them after.
//
//	GET  /stats  -> JSON Snapshot
//	POST /reset  -> zero the counters (in-progress requests keep counting)
//
// The private proxy (cmd/proxy) records one Batch per R-round browsing batch;
// the baseline proxy (cmd/plaintext_proxy) only counts requests and bytes.
package webstats

import (
	"encoding/json"
	"log"
	"net/http"
	"sync"
	"time"
)

func nowMs() float64 { return float64(time.Now().UnixNano()) / 1e6 }

// Batch is one fixed-schedule browsing batch of the private proxy.
type Batch struct {
	Rounds                int       `json:"rounds"`
	MetadataQueries       int       `json:"metadata_queries"`
	UsefulMetadataQueries int       `json:"useful_metadata_queries"`
	DataQueries           int       `json:"data_queries"`
	UsefulDataQueries     int       `json:"useful_data_queries"`
	BytesUp               int64     `json:"bytes_up"`
	BytesDown             int64     `json:"bytes_down"`
	ElapsedS              float64   `json:"elapsed_s"`
	StartMs               float64   `json:"start_ms"` // Unix time, ms
	EndMs                 float64   `json:"end_ms"`
	RoundEndMs            []float64 `json:"round_end_ms"` // Unix time, ms, at the end of each round
}

// Request is one browser request through the proxy.  Times are Unix ms, so a
// script on the same machine can line them up with the browser's
// performance.timeOrigin.  EndMs is 0 while the request is pending.
type Request struct {
	URL       string  `json:"url"`
	StartMs   float64 `json:"start_ms"`
	EndMs     float64 `json:"end_ms"`
	RespBytes int     `json:"resp_bytes"` // bytes returned to the browser (0: not found)
}

type Snapshot struct {
	Mode         string    `json:"mode"`          // "private" or "baseline"
	Ready        bool      `json:"ready"`         // connected to the servers and able to serve pages
	Requests     int       `json:"requests"`      // browser requests finished since reset
	InFlight     int       `json:"in_flight"`     // browser requests not yet answered
	BytesUp      int64     `json:"bytes_up"`      // client -> servers since reset
	BytesDown    int64     `json:"bytes_down"`    // servers -> client since reset
	BatchRunning bool      `json:"batch_running"` // private: a browsing batch is in progress
	Batches      []Batch   `json:"batches"`       // private: batches finished since reset
	Log          []Request `json:"log"`           // browser requests started since reset
}

type Recorder struct {
	mu         sync.Mutex
	s          Snapshot
	batchStart float64
	nextID     int
	open       map[int]int // request id -> index in s.Log (requests started since reset)
}

func New(mode string) *Recorder {
	return &Recorder{s: Snapshot{Mode: mode, Batches: []Batch{}, Log: []Request{}}, open: map[int]int{}}
}

// RequestStart records a browser request and returns its id for RequestEnd.
func (r *Recorder) RequestStart(url string) int {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.s.InFlight++
	r.nextID++
	r.open[r.nextID] = len(r.s.Log)
	r.s.Log = append(r.s.Log, Request{URL: url, StartMs: nowMs()})
	return r.nextID
}

// RequestEnd marks request id answered with respBytes bytes of content.
func (r *Recorder) RequestEnd(id int, respBytes int) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.s.InFlight--
	r.s.Requests++
	if i, ok := r.open[id]; ok { // not reset since it started
		r.s.Log[i].EndMs = nowMs()
		r.s.Log[i].RespBytes = respBytes
		delete(r.open, id)
	}
}

func (r *Recorder) AddBytes(up, down int64) {
	r.mu.Lock()
	r.s.BytesUp += up
	r.s.BytesDown += down
	r.mu.Unlock()
}

// SetReady marks the proxy as connected and able to serve pages.
func (r *Recorder) SetReady() {
	r.mu.Lock()
	r.s.Ready = true
	r.mu.Unlock()
}

func (r *Recorder) SetBatchRunning(running bool) {
	r.mu.Lock()
	r.s.BatchRunning = running
	if running {
		r.batchStart = nowMs()
	}
	r.mu.Unlock()
}

func (r *Recorder) AddBatch(b Batch) {
	r.mu.Lock()
	b.StartMs, b.EndMs = r.batchStart, nowMs()
	r.s.Batches = append(r.s.Batches, b)
	r.s.BatchRunning = false
	r.mu.Unlock()
}

func (r *Recorder) Snapshot() Snapshot {
	r.mu.Lock()
	defer r.mu.Unlock()
	s := r.s
	s.Batches = append([]Batch{}, r.s.Batches...)
	s.Log = append([]Request{}, r.s.Log...)
	return s
}

func (r *Recorder) Reset() {
	r.mu.Lock()
	r.s.Requests, r.s.BytesUp, r.s.BytesDown = 0, 0, 0
	r.s.Batches = []Batch{}
	r.s.Log = []Request{}
	r.open = map[int]int{}
	r.mu.Unlock()
}

// Serve starts the stats endpoint on addr (e.g. "127.0.0.1:8889") in the
// background.  An empty addr disables it.
func (r *Recorder) Serve(addr string) {
	if addr == "" {
		return
	}
	mux := http.NewServeMux()
	mux.HandleFunc("/stats", func(w http.ResponseWriter, _ *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		json.NewEncoder(w).Encode(r.Snapshot())
	})
	mux.HandleFunc("/reset", func(w http.ResponseWriter, req *http.Request) {
		if req.Method != http.MethodPost {
			http.Error(w, "POST only", http.StatusMethodNotAllowed)
			return
		}
		r.Reset()
		w.WriteHeader(http.StatusNoContent)
	})
	go func() { log.Fatal(http.ListenAndServe(addr, mux)) }()
	log.Printf("Stats endpoint on http://%s/stats", addr)
}

// Servers is the JSON file the proxies read with -servers, written by
// scripts/web_deploy.py.  Private: "data" (5) and "metadata" (3) as
// "http://host" (the proxy adds the ports).  Baseline: "baseline" (5) as
// "http://host:port".
type Servers struct {
	Data     []string `json:"data"`
	Metadata []string `json:"metadata"`
	Baseline []string `json:"baseline"`
}
