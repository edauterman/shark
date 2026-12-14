package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	"lightweb/codec"
	"lightweb/oram"
	"lightweb/params"
	"log"
	"math/big"
	"mime"
	"net/http"
	"net/rpc"
	"net/url"
	"path/filepath"
	"strconv"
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

type DataJob struct {
	queryDigest string
	block_id    int
	location    DataLocation
	resultChan  chan string
	isHint      bool
}

type MetadataJob struct {
	query                 string
	nextMetadataBlock     int
	locationsChan         chan map[uint16]DataLocation
	nextMetadataBlockChan chan int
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

const METADATA_WORKERS = 10

// const METADATA_WORKERS = 10
const DATA_WORKERS = 5

// const DATA_WORKERS = 5
const CHANNEL_BUFFER_SIZE = 1000
const SHARDS = 2
const MAXIMIZE_GOODPUT = false
const GOODPUT_NUMBER_OF_SHARDS = 3
const TELEMETRY_SECONDS = 10
const VERBOSE = false
const COMPRESS_DATA = true

var telemetryLock sync.Mutex
var totalDataQueries = make([]int, DATA_WORKERS)
var totalHashTableQueries = make([]int, METADATA_WORKERS)
var usefulDataQueries = make([]int, DATA_WORKERS)
var totalBytesDownloaded = 0
var cachedDataLock sync.Mutex
var cachedData = make([]map[int][]byte, SHARDS) // map of shards to blocks to strings
var inFlightResponses = make([]map[int]*sync.Cond, SHARDS)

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

func getHashTableServerIP() string {
	return fmt.Sprintf("%s:%d", params.MetadataServerAddr, params.ServerPort+params.NumShards)
}

func rewriteHTTPStoHTTP(query string) string {
	return strings.ReplaceAll(query, "https://", "http://")
}

func metadataWorker(metadataJobChan chan MetadataJob, dataJobChans []chan DataJob, workerIdx int) {
	st := new(proxyState)
	st.oramClient = oram.NewClient()
	st.numHashBuckets = getNumHashBuckets()
	for metadataJob := range metadataJobChan {
		block_locations, next_metadata_block := runHashTableQuery(st, dataJobChans, metadataJob.query, metadataJob.nextMetadataBlock)
		metadataJob.locationsChan <- block_locations
		metadataJob.nextMetadataBlockChan <- next_metadata_block
		totalHashTableQueries[workerIdx]++
		if VERBOSE {
			fmt.Printf("Processed metadata block: %d\n", totalHashTableQueries[workerIdx])
		}
	}
}

func tryGetJob(dataJobChan chan DataJob) (DataJob, bool) {
	select {
	case job := <-dataJobChan:
		return job, true
	default:
		return DataJob{}, false
	}
}

func dataWorker(dataJobChans []chan DataJob, hintJobChans []chan DataJob, metadataJobChan chan MetadataJob, queueCheckLock *sync.Mutex, workerIdx int) {
	st := make([]*proxyState, SHARDS)
	for i := 0; i < SHARDS; i++ {
		st[i] = new(proxyState)
		st[i].oramClient = oram.NewClient()
		st[i].numHashBuckets = getNumHashBuckets()
	}
	jobs := make([]DataJob, len(dataJobChans))
	for {
		numRealJobs := 0
		queueCheckLock.Lock()
		cachedDataLock.Lock()
		moreMetadataJobs := len(metadataJobChan) > 0
		maxJobChanLen := 0
		for i := range len(dataJobChans) {
			foundJob := false
			job := DataJob{}
			for {
				var jobToAdd bool
				job, jobToAdd = tryGetJob(dataJobChans[i])
				if !jobToAdd {
					job, jobToAdd = tryGetJob(hintJobChans[i])
				}
				if !jobToAdd {
					foundJob = false
					break
				}
				if i != job.location.shard_id {
					panic("Job shard ID does not match data job channel index -- job shard ID: " + strconv.Itoa(job.location.shard_id) + ", data job channel index: " + strconv.Itoa(i))
				}
				maxJobChanLen = max(maxJobChanLen, len(dataJobChans[i]))
				if jobToAdd {
					cachedEntry, exists := cachedData[i][job.location.bucket_id]
					if exists && !job.isHint {
						extractedEntry, didExtract := extractFromResult(cachedEntry, job.queryDigest)
						if didExtract {
							job.resultChan <- extractedEntry
							jobToAdd = false
						} else {
							panic("Did not extract from cached entry")
						}
					}
				}
				if jobToAdd {
					cv, exists := inFlightResponses[job.location.shard_id][job.location.bucket_id]
					if exists {
						go func(cv *sync.Cond, job DataJob) {
							cachedDataLock.Lock()
							cv.Wait()
							data, exists := cachedData[job.location.shard_id][job.location.bucket_id]
							cachedDataLock.Unlock()
							if exists {
								extractedEntry, _ := extractFromResult(data, job.queryDigest)
								job.resultChan <- extractedEntry
							} else {
								panic("Data should have been cached now")
							}
						}(cv, job)
						jobToAdd = false
					}
				}
				if jobToAdd {
					foundJob = true
					break
				}
			}

			if foundJob {
				jobs[i] = job
				numRealJobs++
			} else {
				jobs[i] = DataJob{queryDigest: DUMMY_QUERY, location: DataLocation{shard_id: i, bucket_id: 0}}
			}
		}

		if MAXIMIZE_GOODPUT && numRealJobs < GOODPUT_NUMBER_OF_SHARDS && (moreMetadataJobs || workerIdx > maxJobChanLen) {
			// Reinsert jobs if not fully saturated
			for i := range len(jobs) {
				if jobs[i].queryDigest != DUMMY_QUERY {
					if jobs[i].isHint {
						hintJobChans[jobs[i].location.shard_id] <- jobs[i]
					} else {
						dataJobChans[jobs[i].location.shard_id] <- jobs[i]
					}
				}
			}
			cachedDataLock.Unlock()
			queueCheckLock.Unlock()
			continue
		}

		for i := 0; i < SHARDS; i++ {
			if jobs[i].queryDigest != DUMMY_QUERY {
				inFlightResponses[i][jobs[i].location.bucket_id] = sync.NewCond(&cachedDataLock)
			}
		}

		cachedDataLock.Unlock()
		queueCheckLock.Unlock()
		if numRealJobs > 0 {
			// Make queries
			done := make(chan bool)
			for i := range len(jobs) {
				if jobs[i].queryDigest != DUMMY_QUERY {
					go func(job DataJob) {
						result := runDataQuery(st[job.location.shard_id], job.queryDigest, job.location.shard_id, job.location.bucket_id)
						if !job.isHint {
							resString, didExtract := extractFromResult(result, job.queryDigest)
							if didExtract {
								job.resultChan <- resString
							} else {
								panic("Did not extract from result")
							}
						}
						cachedDataLock.Lock()
						cachedData[job.location.shard_id][job.location.bucket_id] = result
						inFlightResponses[job.location.shard_id][job.location.bucket_id].Broadcast()
						cachedDataLock.Unlock()
						done <- true
					}(jobs[i])
					usefulDataQueries[workerIdx]++
					totalDataQueries[workerIdx]++
				} else {
					go func(shard int) {
						runDataQuery(st[shard], DUMMY_QUERY, shard, 0)
						done <- true
					}(jobs[i].location.shard_id)
					totalDataQueries[workerIdx]++
				}
			}
			for i := 0; i < SHARDS; i++ {
				<-done
			}
		}
	}
}

func orchestrateQuery(query PrivateQueryTask, metadataJobChan chan MetadataJob, dataJobChans []chan DataJob) {
	nextMetadataBlock := 0
	//fmt.Printf("Orchestrating query: %s\n", query.query)
	var resultChans = make([]chan string, 0)
	for {
		metadataJob := MetadataJob{query.query, nextMetadataBlock, make(chan map[uint16]DataLocation, CHANNEL_BUFFER_SIZE), make(chan int, CHANNEL_BUFFER_SIZE)}
		metadataJobChan <- metadataJob
		locations := <-metadataJob.locationsChan
		resultChans = append(resultChans, make([]chan string, len(locations))...)
		for i := range locations {
			dataJob := DataJob{getHashDigest(query.query), int(i), locations[uint16(i)], make(chan string, CHANNEL_BUFFER_SIZE), false}
			dataJobChans[locations[uint16(i)].shard_id] <- dataJob
			resultChans[int(i)] = dataJob.resultChan
		}
		nextMetadataBlock = <-metadataJob.nextMetadataBlockChan
		if nextMetadataBlock <= 0 {
			fmt.Printf("No more metadata blocks\n")
			break
		}
		fmt.Printf("Next metadata block: %d\n", nextMetadataBlock)
	}
	result := ""
	for i := range len(resultChans) {
		result += <-resultChans[i]
	}
	fmt.Printf("Output from %d result blocks\n", len(resultChans))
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

func printTelemetry() {
	ticker := time.NewTicker(TELEMETRY_SECONDS * time.Second)
	defer ticker.Stop()
	for {
		select {
		case <-ticker.C:
			dataQueries := 0
			hashTableQueries := 0
			usefulDataQueriesCount := 0
			for i := range DATA_WORKERS {
				dataQueries += totalDataQueries[i]
				usefulDataQueriesCount += usefulDataQueries[i]
			}
			for i := range METADATA_WORKERS {
				hashTableQueries += totalHashTableQueries[i]
			}
			telemetryLock.Lock()
			fmt.Printf("Total data queries: %d\n", dataQueries)
			fmt.Printf("Useful data queries: %d\n", usefulDataQueriesCount)
			fmt.Printf("Total hash table queries: %d\n", hashTableQueries)
			fmt.Printf("Total bytes downloaded: %d\n", totalBytesDownloaded)
			telemetryLock.Unlock()
		}
	}
}

func routeQueries(queryChan chan PrivateQueryTask, metadataJobChan chan MetadataJob, dataJobChans []chan DataJob) {
	for query := range queryChan {
		go orchestrateQuery(query, metadataJobChan, dataJobChans)
	}
}

func submitAndWaitForQuery(query string, queryChan chan PrivateQueryTask) string {
	task := PrivateQueryTask{query, 0, make(map[uint16]DataLocation), make(map[uint16]string), make(chan string)}
	queryChan <- task
	result := <-task.resultChan
	return rewriteHTTPStoHTTP(result)
}

// Return -1 if not present, otherwise return shard ID
func runHashTableQuery(st *proxyState, hintJobChans []chan DataJob, query string, next_metadata_block int) (map[uint16]DataLocation, int) {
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
	var c *codec.ClientCodec
	c = codec.NewClientCodec(getHashTableServerIP())
	client := rpc.NewClientWithCodec(c)
	defer client.Close()

	req := st.oramClient.PrepQuery(uint64(hash_bucket))
	if req == nil {
		log.Printf("Bad link, could not generate request for URL %s", query)
		return nil, 0
	}
	var resp oram.ReadReply

	err := client.Call("LeaderServer.ORAMRead", req, &resp)
	telemetryLock.Lock()
	totalBytesDownloaded += len(resp.Data0) + len(resp.Data1)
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
	if len(result_bytes)-bytesRead >= 8 && bytes.Compare(result_bytes[bytesRead:bytesRead+8], null_bytes) != 0 {
		next_metadata_block := binary.BigEndian.Uint64(result_bytes[bytesRead : bytesRead+8])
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
	if index_start+len(query_bytes) >= index_end {
		// Just empty string
		return "", true
	}
	data := result[index_start+len(query_bytes) : index_end]
	return string(data), true
}

func runDataQuery(st *proxyState, query_digest string, shard_id int, bucket_id int) []byte {
	st.mutex.Lock()
	defer st.mutex.Unlock()
	var c *codec.ClientCodec
	c = codec.NewClientCodec(getDataServerIP(shard_id))
	client := rpc.NewClientWithCodec(c)
	defer client.Close()

	req := st.oramClient.PrepQuery(uint64(bucket_id))
	if req == nil {
		log.Printf("Bad link, could not generate request for digest %s", query_digest)
		return nil
	}
	var resp oram.ReadReply

	err := client.Call("LeaderServer.ORAMRead", req, &resp)
	telemetryLock.Lock()
	totalBytesDownloaded += len(resp.Data0) + len(resp.Data1)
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
	var c *codec.ClientCodec
	c = codec.NewClientCodec(getHashTableServerIP())
	client := rpc.NewClientWithCodec(c)
	defer client.Close()

	var resp oram.NumEntriesReply
	err := client.Call("LeaderServer.GetNumEntries", 0, &resp)
	if err != nil {
		log.Fatal("Error getting number of hash buckets:", err)
	}
	fmt.Printf("Number of hash buckets: %d\n", resp.NumEntries)
	return resp.NumEntries
}

func handleHTTP(queryChan chan PrivateQueryTask, w http.ResponseWriter, req *http.Request) {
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
}

func main() {
	queryChan := make(chan PrivateQueryTask, CHANNEL_BUFFER_SIZE)
	metadataJobChan := make(chan MetadataJob, CHANNEL_BUFFER_SIZE)
	dataJobChans := make([]chan DataJob, SHARDS)
	hintJobChans := make([]chan DataJob, SHARDS)
	queueCheckLock := sync.Mutex{}
	for i := 0; i < SHARDS; i++ {
		dataJobChans[i] = make(chan DataJob, CHANNEL_BUFFER_SIZE)
		hintJobChans[i] = make(chan DataJob, CHANNEL_BUFFER_SIZE)
		cachedData[i] = make(map[int][]byte)
		inFlightResponses[i] = make(map[int]*sync.Cond)
	}
	for i := range METADATA_WORKERS {
		go metadataWorker(metadataJobChan, hintJobChans, i)
	}
	for i := range DATA_WORKERS {
		go dataWorker(dataJobChans, hintJobChans, metadataJobChan, &queueCheckLock, i)
	}
	go routeQueries(queryChan, metadataJobChan, dataJobChans)
	go printTelemetry()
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
