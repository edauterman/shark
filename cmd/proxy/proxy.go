// Based on: https://medium.com/@mlowicki/http-s-proxy-in-golang-in-less-than-100-lines-of-code-6a51c2f2c38c

package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"lightweb/codec"
	"lightweb/oram"
	"lightweb/params"
	"lightweb/webstats"
	"log"
	"math/big"
	"mime"
	"net/http"
	"net/rpc"
	"net/url"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"time"

	"github.com/klauspost/compress/zstd"
)

type PrivateQueryTask struct {
	query             string
	nextMetadataBlock int
	locations         map[uint16]DataLocation
	responses         map[uint16]string
	resultChan        chan string
}

type Result struct {
	block_id int
	result   string
}

type DataJob struct {
	queryDigest string
	block_id    int
	location    DataLocation
	resultChan  chan Result
	isHint      bool
}

type MetadataJob struct {
	query             string
	nextMetadataBlock int
	resultChan        chan Result
	numResults        chan int
}

type proxyState struct {
	mutex          sync.Mutex
	oramClient     *oram.Client
	numHashBuckets int
}

type DataLocation struct {
	shard_id  int
	bucket_id int
}

type Hint struct {
	block_id  int
	shard_id  int
	bucket_id int
}

const DUMMY_QUERY = "http://example.com/dummy"
const HINT_QUERY = "http://example.com/hint"

const CHANNEL_BUFFER_SIZE = 1000
const SHARDS = 5
const TELEMETRY_SECONDS = 10
const VERBOSE = false
const COMPRESS_DATA = true
const NUM_REQ_ROUNDS = 1
const NUM_METADATA_REQS_PER_ROUND = 3
const NUM_DATA_REQS_PER_ROUND = 1
const METADATA_SHARDS = 3

// Rounds per browsing batch; -rounds overrides it (the "medium" template is 17).
var numReqRounds = NUM_REQ_ROUNDS

// Batches per proxy run; 0 = unlimited (a new batch whenever a request
// arrives while idle).  With -max-batches 1 and a fresh proxy per page load,
// a page view gets exactly one batch; requests still pending when it ends,
// and any later ones, are answered with no content.
var maxBatches = 0
var batchesDone = 0
var batchesExhausted = make(chan struct{})

// Per-page counters for measurement scripts (-stats-addr; see lightweb/webstats).
var stats = webstats.New("private")

var telemetryLock sync.Mutex
var totalBytesDownloaded = 0
var totalBytesUploaded = 0
var cachedDataLock sync.Mutex
var cachedData = make([]map[int][]byte, SHARDS) // map of shards to blocks to strings
var inFlightResponses = make([]map[int]*sync.Cond, SHARDS)
var startBrowsingCond *sync.Cond
var startBrowsing = false
var startBrowsingLock sync.Mutex

var dataClients = make([]*rpc.Client, SHARDS)
var hashTableClients = make([]*rpc.Client, METADATA_SHARDS)

func getHashDigest(query string) string {
	/*url, err := url.Parse(query)
	if err != nil {
		log.Fatal("Error parsing URL:", err)
	}
	url.RawQuery = ""
	query = url.String()*/
	stripped_query := strings.TrimPrefix(query, "https://")
	stripped_query = strings.TrimPrefix(stripped_query, "http://")
	if stripped_query[len(stripped_query)-1] == '/' {
		stripped_query = stripped_query + "index.html"
	}
	hash_bytes := sha256.Sum256([]byte(stripped_query))
	return hex.EncodeToString(hash_bytes[:])
}

func getDataServerIP(shard_id int) string {
	return fmt.Sprintf("%s:%d", params.DataServerAddrs[shard_id], params.ServerPort+shard_id)
}

func getHashTableServerIP(shard_id int) string {
	return fmt.Sprintf("%s:%d", params.MetadataServerAddrs[shard_id], params.ServerPort+params.NumShards)
}

func rewriteHTTPStoHTTP(query string) string {
	return strings.ReplaceAll(query, "https://", "http://")
}

func tryGetMetadataJob(metadataJobChan chan MetadataJob) (MetadataJob, bool) {
	select {
	case job := <-metadataJobChan:
		return job, true
	default:
		return MetadataJob{}, false
	}
}

func tryGetDataJob(dataJobChan chan DataJob) (DataJob, bool) {
	select {
	case job := <-dataJobChan:
		return job, true
	default:
		return DataJob{}, false
	}
}

func browsePage(metadataJobChan chan MetadataJob, dataJobChans []chan DataJob, hintJobChans []chan DataJob) {
	usefulHashTableQueries := 0
	totalHashTableQueries := 0
	totalDataQueries := 0
	usefulDataQueries := 0
	st := make([]*proxyState, SHARDS+1)
	for i := 0; i < SHARDS+1; i++ {
		st[i] = new(proxyState)
		st[i].oramClient = oram.NewClient()
		st[i].numHashBuckets = getNumHashBuckets()
	}
	stats.SetReady()
	for {
		startBrowsingLock.Lock()
		for !startBrowsing {
			startBrowsingCond.Wait()
		}
		startBrowsingLock.Unlock()
		fmt.Println("Starting browsing")
		start := time.Now()
		stats.SetBatchRunning(true)
		telemetryLock.Lock()
		prevMeta, prevUsefulMeta, prevData, prevUsefulData := totalHashTableQueries, usefulHashTableQueries, totalDataQueries, usefulDataQueries
		prevUp, prevDown := totalBytesUploaded, totalBytesDownloaded
		telemetryLock.Unlock()
		roundEnds := make([]float64, 0, numReqRounds)
		for i := 0; i < numReqRounds; i++ {
			fmt.Printf("Round %d/%d\n", i+1, numReqRounds)
			doneMetadata := make(chan bool)
			for j := 0; j < NUM_METADATA_REQS_PER_ROUND; j++ {
				go func(idx int) {
					metadataJob := MetadataJob{query: DUMMY_QUERY, nextMetadataBlock: 0, resultChan: make(chan Result, CHANNEL_BUFFER_SIZE)}
					res, ok := tryGetMetadataJob(metadataJobChan)
					if ok {
						metadataJob = res
					}
					block_locations, next_metadata_block := runHashTableQuery(idx%METADATA_SHARDS, st[idx%METADATA_SHARDS], dataJobChans, metadataJob.query, metadataJob.nextMetadataBlock)
					for i := range block_locations {
						dataJob := DataJob{getHashDigest(metadataJob.query), int(i), block_locations[uint16(i)], metadataJob.resultChan, false}
						dataJobChans[block_locations[uint16(i)].shard_id] <- dataJob
					}
					//metadataJob.locationsChan <- block_locations
					//metadataJob.nextMetadataBlockChan <- next_metadata_block
					if next_metadata_block > 0 {
						newJob := MetadataJob{query: metadataJob.query, nextMetadataBlock: next_metadata_block, resultChan: metadataJob.resultChan, numResults: make(chan int)}
						metadataJobChan <- newJob
						go func() {
							metadataJob.numResults <- (len(block_locations) + <-newJob.numResults)
						}()
					} else if metadataJob.query != DUMMY_QUERY {
						telemetryLock.Lock()
						usefulHashTableQueries++
						telemetryLock.Unlock()
						metadataJob.numResults <- len(block_locations)
					}
					telemetryLock.Lock()
					totalHashTableQueries++
					telemetryLock.Unlock()
					doneMetadata <- true
				}(j)
			}
			if i == 0 {
				for j := 0; j < NUM_METADATA_REQS_PER_ROUND; j++ {
					<-doneMetadata
				}
			}
			doneData := make(chan bool)
			for j := 0; j < NUM_DATA_REQS_PER_ROUND; j++ {
				go func() {
					numRealJobs := 0
					dataJobs := make([]DataJob, len(dataJobChans))
					for i := range len(dataJobChans) {
						//time.Sleep(100 * time.Millisecond)
						foundJob := false
						job := DataJob{}
						var jobToAdd bool
						for {
							job, jobToAdd = tryGetDataJob(dataJobChans[i])
							if !jobToAdd {
								job, jobToAdd = tryGetDataJob(hintJobChans[i])
							}
							if !jobToAdd {
								break
							}
							if jobToAdd {
								cachedEntry, exists := cachedData[i][job.location.bucket_id]
								if exists && !job.isHint {
									extractedEntry, didExtract := extractFromResult(cachedEntry, job.queryDigest)
									if didExtract {
										job.resultChan <- Result{block_id: job.block_id, result: extractedEntry}
										jobToAdd = false
									} else {
										panic("Did not extract from cached entry")
									}
								}
							}
							if jobToAdd {
								foundJob = true
								break
							}
						}

						if foundJob {
							dataJobs[i] = job
							numRealJobs++
						} else {
							dataJobs[i] = DataJob{queryDigest: DUMMY_QUERY, location: DataLocation{shard_id: i, bucket_id: 0}}
						}
					}
					// Make queries
					done := make(chan bool)
					for i := range len(dataJobs) {
						if dataJobs[i].queryDigest != DUMMY_QUERY {
							go func(job DataJob) {
								result := runDataQuery(st[job.location.shard_id], job.queryDigest, job.location.shard_id, job.location.bucket_id)
								if !job.isHint {
									resString, didExtract := extractFromResult(result, job.queryDigest)
									if didExtract {
										job.resultChan <- Result{block_id: job.block_id, result: resString}
									} else {
										panic("Did not extract from result")
									}
								}
								cachedDataLock.Lock()
								cachedData[job.location.shard_id][job.location.bucket_id] = result
								cachedDataLock.Unlock()
								done <- true
							}(dataJobs[i])
							telemetryLock.Lock()
							usefulDataQueries++
							totalDataQueries++
							telemetryLock.Unlock()
						} else {
							go func(shard int) {
								runDataQuery(st[shard], DUMMY_QUERY, shard, 0)
								done <- true
							}(dataJobs[i].location.shard_id)
							telemetryLock.Lock()
							totalDataQueries++
							telemetryLock.Unlock()
						}
					}
					for i := 0; i < SHARDS; i++ {
						<-done
					}
					doneData <- true
				}()
			}
			if i > 0 {
				for j := 0; j < NUM_METADATA_REQS_PER_ROUND; j++ {
					<-doneMetadata
				}
			}
			for j := 0; j < NUM_DATA_REQS_PER_ROUND; j++ {
				<-doneData
			}
			roundEnds = append(roundEnds, float64(time.Now().UnixNano())/1e6)
		}
		fmt.Printf("Round of requests complete\n")
		fmt.Printf("Hash table queries: %d\n", totalHashTableQueries)
		fmt.Printf("Useful hash table queries: %d\n", usefulHashTableQueries)
		fmt.Printf("Data queries: %d\n", totalDataQueries)
		fmt.Printf("Useful data queries: %d\n", usefulDataQueries)
		telemetryLock.Lock()
		fmt.Printf("Total bytes uploaded: %d\n", totalBytesUploaded)
		fmt.Printf("Total bytes downloaded: %d\n", totalBytesDownloaded)
		telemetryLock.Unlock()
		elapsed := time.Since(start)
		fmt.Printf("Time taken: %s\n", elapsed)
		telemetryLock.Lock()
		stats.AddBatch(webstats.Batch{
			Rounds:                numReqRounds,
			MetadataQueries:       totalHashTableQueries - prevMeta,
			UsefulMetadataQueries: usefulHashTableQueries - prevUsefulMeta,
			DataQueries:           totalDataQueries - prevData,
			UsefulDataQueries:     usefulDataQueries - prevUsefulData,
			BytesUp:               int64(totalBytesUploaded - prevUp),
			BytesDown:             int64(totalBytesDownloaded - prevDown),
			ElapsedS:              elapsed.Seconds(),
			RoundEndMs:            roundEnds,
		})
		telemetryLock.Unlock()
		startBrowsingLock.Lock()
		startBrowsing = false
		startBrowsingLock.Unlock()
		batchesDone++
		if maxBatches > 0 && batchesDone >= maxBatches {
			// Page view's batch budget is spent: answer everything still
			// pending, and every later request, with "not available".
			fmt.Printf("Batch budget (%d) spent; remaining requests get no content\n", maxBatches)
			close(batchesExhausted)
			return
		}
	}
}

func orchestrateQuery(query PrivateQueryTask, metadataJobChan chan MetadataJob, dataJobChans []chan DataJob) {
	nextMetadataBlock := 0
	//fmt.Printf("Orchestrating query: %s\n", query.query)
	metadataJob := MetadataJob{query.query, nextMetadataBlock, make(chan Result, CHANNEL_BUFFER_SIZE), make(chan int)}
	metadataJobChan <- metadataJob
	startBrowsingLock.Lock()
	if !startBrowsing {
		startBrowsing = true
		startBrowsingCond.Broadcast()
	}
	startBrowsingLock.Unlock()
	results := make(map[int]string)
	result := ""
	numResults := <-metadataJob.numResults
	for i := 0; i < numResults; i++ {
		curr := <-metadataJob.resultChan
		results[curr.block_id] = curr.result
	}
	for i := 0; i < numResults; i++ {
		result += results[i]
	}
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
	query.resultChan <- result
}

func routeQueries(queryChan chan PrivateQueryTask, metadataJobChan chan MetadataJob, dataJobChans []chan DataJob) {
	for query := range queryChan {
		go orchestrateQuery(query, metadataJobChan, dataJobChans)
	}
}

func submitAndWaitForQuery(query string, queryChan chan PrivateQueryTask) string {
	select {
	case <-batchesExhausted:
		return ""
	default:
	}
	task := PrivateQueryTask{query, 0, make(map[uint16]DataLocation), make(map[uint16]string), make(chan string, 1)}
	queryChan <- task
	select {
	case result := <-task.resultChan:
		return rewriteHTTPStoHTTP(result)
	case <-batchesExhausted:
		return ""
	}
}

// Return -1 if not present, otherwise return shard ID
func runHashTableQuery(idx int, st *proxyState, hintJobChans []chan DataJob, query string, next_metadata_block int) (map[uint16]DataLocation, int) {
	// TODO different mutex for hash table and data server
	st.mutex.Lock()
	defer st.mutex.Unlock()
	// Compute hash table bucket
	query_digest := getHashDigest(query)
	query_bigint, ok := new(big.Int).SetString(query_digest, 16)
	if !ok {
		log.Fatal("Error converting query digest to big int:", query_digest)
	}
	hash_bucket := query_bigint.Mod(query_bigint, big.NewInt(int64(st.numHashBuckets))).Uint64()
	if next_metadata_block != 0 {
		hash_bucket = uint64(next_metadata_block)
	}
	// Query hash table bucket

	req := st.oramClient.PrepQuery(uint64(hash_bucket))
	if req == nil {
		log.Printf("Bad link, could not generate request for URL %s", query)
		return nil, 0
	}
	var resp oram.ReadReply

	telemetryLock.Lock()
	totalBytesUploaded += len(req.Addr0) + len(req.Addr1)
	stats.AddBytes(int64(len(req.Addr0)+len(req.Addr1)), 0)
	telemetryLock.Unlock()

	err := hashTableClients[idx].Call("LeaderServer.ORAMRead", req, &resp)
	telemetryLock.Lock()
	totalBytesDownloaded += len(resp.Data0) + len(resp.Data1)
	stats.AddBytes(0, int64(len(resp.Data0)+len(resp.Data1)))
	telemetryLock.Unlock()

	if err != nil {
		log.Printf("Failed to do query for URL %s: %s", query, err)
		return nil, 0
	}

	result := st.oramClient.DecodeReply(&resp)
	result_bytes := []byte(result)

	query_bytes, _ := hex.DecodeString(query_digest)
	//fmt.Printf("Query digest: %v\n", query_bytes)
	// Map of block ID to data location
	results := make(map[uint16]DataLocation)
	null_bytes := make([]byte, 8)
	for i := 0; i < 8; i++ {
		null_bytes[i] = 0xff
	}
	entries := (len(result_bytes) - 8) / params.HashTableEntryLen
	bytesRead := 0
	for i := 0; i < entries; i++ {
		idx := i * params.HashTableEntryLen
		allOnes := true
		for j := 0; j < 32; j++ {
			if result_bytes[idx+j] != byte(0xff) {
				allOnes = false
				break
			}
		}
		if allOnes {
			bytesRead += 32
			break
		}
		if string(result_bytes[idx:idx+32]) == string(query_bytes) {
			block_id := binary.BigEndian.Uint16(result_bytes[idx+32 : idx+34])
			shard_id := int(result_bytes[idx+34])
			bucket_id := int(binary.BigEndian.Uint32(result_bytes[idx+35 : idx+39]))
			results[block_id] = DataLocation{shard_id, bucket_id}
		}
		bytesRead += params.HashTableEntryLen
	}
	//hintEntries := (len(result_bytes)-bytesRead)/params.HintEntryLen - 1 // Subtract 2 for last pointer to next hash table
	hintEntries := (len(result_bytes) - bytesRead - 8) / params.HintEntryLen // Subtract 8 for last pointer to next hash table
	for i := 0; i < hintEntries; i++ {
		idx := bytesRead + i*params.HintEntryLen
		hint_byte := result_bytes[idx+7]
		if hint_byte == 1 {
			block_id := binary.BigEndian.Uint16(result_bytes[idx : idx+2])
			shard_id := int(result_bytes[idx+2])
			bucket_id := int(binary.BigEndian.Uint32(result_bytes[idx+3 : idx+7]))
			hintJobChans[shard_id] <- DataJob{getHashDigest(HINT_QUERY), int(block_id), DataLocation{shard_id, bucket_id}, nil, true}
		}
	}
	bytesRead += hintEntries * params.HintEntryLen
	if len(result_bytes)-bytesRead >= 8 && bytes.Compare(result_bytes[len(result_bytes)-8:], null_bytes) != 0 {
		next_metadata_block := binary.BigEndian.Uint64(result_bytes[len(result_bytes)-8:])
		return results, int(next_metadata_block)
	}
	return results, 0
}

func extractFromResult(result []byte, query_digest string) (string, bool) {
	query_bytes, _ := hex.DecodeString(query_digest)
	result_str := hex.EncodeToString(result)
	if !strings.Contains(result_str, query_digest) {
		log.Printf("Did not find %s in result", query_digest)
		return "", false
	}
	index_start := bytes.Index(result, query_bytes)
	index_end := bytes.Index(result[index_start+len(query_bytes):], query_bytes) + index_start + len(query_bytes)
	data := result[index_start+len(query_bytes) : index_end]
	return string(data), true
}

func runDataQuery(st *proxyState, query_digest string, shard_id int, bucket_id int) []byte {
	st.mutex.Lock()
	defer st.mutex.Unlock()

	req := st.oramClient.PrepQuery(uint64(bucket_id))
	if req == nil {
		log.Printf("Bad link, could not generate request for digest %s", query_digest)
		return nil
	}
	var resp oram.ReadReply

	telemetryLock.Lock()
	totalBytesUploaded += len(req.Addr0) + len(req.Addr1)
	stats.AddBytes(int64(len(req.Addr0)+len(req.Addr1)), 0)
	telemetryLock.Unlock()

	err := dataClients[shard_id].Call("LeaderServer.ORAMRead", req, &resp)
	telemetryLock.Lock()
	totalBytesDownloaded += len(resp.Data0) + len(resp.Data1)
	stats.AddBytes(0, int64(len(resp.Data0)+len(resp.Data1)))
	telemetryLock.Unlock()
	if query_digest == DUMMY_QUERY {
		return nil
	}

	if err != nil {
		log.Printf("Failed to do query for digest %s: %v", query_digest, err)
		return nil
	}

	result := st.oramClient.DecodeReply(&resp)

	return result
}

func getNumHashBuckets() int {
	var resp oram.NumEntriesReply
	err := hashTableClients[0].Call("LeaderServer.GetNumEntries", 0, &resp)
	if err != nil {
		log.Fatal("Error getting number of hash buckets:", err)
	}
	fmt.Printf("Number of hash buckets: %d\n", resp.NumEntries)
	return resp.NumEntries
}

func handleHTTP(queryChan chan PrivateQueryTask, w http.ResponseWriter, req *http.Request) {
	reqID := stats.RequestStart(req.URL.String())
	respBytes := 0 // stays 0 if the resource isn't found
	defer func() { stats.RequestEnd(reqID, respBytes) }()
	result := submitAndWaitForQuery(req.URL.String(), queryChan)
	// Copy response back to client
	//for k, vv := range req.Header {
	//	for _, v := range vv {
	//		w.Header().Add(k, v)
	//	}
	//}

	// Get MIME type from extension
	// Strip query string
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

// loadServers overrides params.DataServerAddrs / MetadataServerAddrs from a
// JSON file (webstats.Servers, written by scripts/web_deploy.py).
func loadServers(path string) {
	f, err := os.ReadFile(path)
	if err != nil {
		log.Fatalf("reading -servers %s: %v", path, err)
	}
	var s webstats.Servers
	if err := json.Unmarshal(f, &s); err != nil {
		log.Fatalf("parsing -servers %s: %v", path, err)
	}
	if len(s.Data) != SHARDS || len(s.Metadata) != METADATA_SHARDS {
		log.Fatalf("-servers %s: need %d data and %d metadata servers, got %d and %d",
			path, SHARDS, METADATA_SHARDS, len(s.Data), len(s.Metadata))
	}
	copy(params.DataServerAddrs[:], s.Data)
	copy(params.MetadataServerAddrs[:], s.Metadata)
	log.Printf("Servers from %s: data %v, metadata %v", path, s.Data, s.Metadata)
}

func main() {
	rounds := flag.Int("rounds", NUM_REQ_ROUNDS, "request rounds per page (3 metadata + 5 data requests each); the paper's medium template is 17")
	servers := flag.String("servers", "", "JSON file with server addresses (default: the ones compiled into lightweb/params)")
	flag.IntVar(&maxBatches, "max-batches", 0, "batches before the proxy stops fetching (0: unlimited); the page-load measurements use 1 with a fresh proxy per page load")
	statsAddr := flag.String("stats-addr", "127.0.0.1:8889", "address for the per-page stats endpoint (GET /stats, POST /reset); empty disables it")
	flag.Parse()
	numReqRounds = *rounds
	if *servers != "" {
		loadServers(*servers)
	}
	stats.Serve(*statsAddr)
	log.Printf("%d rounds per page: %d metadata + %d data block requests", numReqRounds,
		numReqRounds*NUM_METADATA_REQS_PER_ROUND, numReqRounds*NUM_DATA_REQS_PER_ROUND*SHARDS)
	for i := 0; i < SHARDS; i++ {
		var c *codec.ClientCodec
		c = codec.NewClientCodec(getDataServerIP(i))
		dataClients[i] = rpc.NewClientWithCodec(c)
		defer dataClients[i].Close()
	}
	for i := 0; i < METADATA_SHARDS; i++ {
		var c *codec.ClientCodec
		c = codec.NewClientCodec(getHashTableServerIP(i))
		hashTableClients[i] = rpc.NewClientWithCodec(c)
		defer hashTableClients[i].Close()
	}
	queryChan := make(chan PrivateQueryTask, CHANNEL_BUFFER_SIZE)
	metadataJobChan := make(chan MetadataJob, CHANNEL_BUFFER_SIZE)
	dataJobChans := make([]chan DataJob, SHARDS)
	hintJobChans := make([]chan DataJob, SHARDS)
	startBrowsingCond = sync.NewCond(&startBrowsingLock)
	for i := 0; i < SHARDS; i++ {
		dataJobChans[i] = make(chan DataJob, CHANNEL_BUFFER_SIZE)
		hintJobChans[i] = make(chan DataJob, CHANNEL_BUFFER_SIZE)
		cachedData[i] = make(map[int][]byte)
		inFlightResponses[i] = make(map[int]*sync.Cond)
	}
	go browsePage(metadataJobChan, dataJobChans, hintJobChans)
	go routeQueries(queryChan, metadataJobChan, dataJobChans)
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
			handleHTTP(queryChan, w, r)
		}),
		// Disable HTTP/2.
		// TLSNextProto: make(map[string]func(*http.Server, *tls.Conn, http.Handler)),
	}
	log.Fatal(server.ListenAndServe())
}
