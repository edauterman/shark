package filedb

import (
	"encoding/binary"
	"fmt"
	"math/big"
	mrand "math/rand"
	"os"
	"time"
	"unsafe"

	"lightweb/share"
)

type FileDB struct {
	nEntries          int
	entryLen          int // measured in bytes
	f                 []*os.File
	directFiles       []DirectFile
	numEntriesPerFile int
}

var tmpPaths = []string{"/fasttmp0", "/fasttmp1", "/fasttmp2", "/fasttmp3", "/fasttmp4", "/fasttmp5", "/fasttmp6", "/fasttmp7"}

var maxFileSize = 6.5 * (1 << 40) // 6TB
var chunkSize = 1 << 6            // how many items in a chunk
// var chunkSize = 1

//var chunkSize = 1 << 13 // how many items in a chunk

func getNumPathsPresent() int {
	numPathsPresent := 0
	for _, path := range tmpPaths {
		info, err := os.Stat(path)
		if os.IsNotExist(err) || !info.IsDir() {
			continue
		}
		numPathsPresent++
	}
	if numPathsPresent == 0 {
		// Set to 1 if running on local machine without special disk
		numPathsPresent = 1
	}
	return numPathsPresent
}

func CreateTmp(nEntries int, entryLen int) []string {
	// Overallocating in case not a multiple of numPathsPresent or chunkSize
	numPathsPresent := getNumPathsPresent()
	if nEntries%numPathsPresent != 0 {
		nEntries = nEntries + numPathsPresent - nEntries%numPathsPresent
	}

	entriesPerFile := nEntries / numPathsPresent
	filenames := []string{}
	ctr := 0
	//if nEntries%numPathsPresent != 0 {
	//	panic("nEntries must be divisible by numPathsPresent")
	//}

	for i := 0; i < nEntries; i += entriesPerFile {
		currNumEntries := entriesPerFile
		/*if i+entriesPerFile > nEntries {
			currNumEntries = nEntries - i
		}*/
		idx := min(ctr, numPathsPresent-1)
		ctr++
		tmpPath := tmpPaths[idx]
		info, err := os.Stat(tmpPath)
		if os.IsNotExist(err) || !info.IsDir() {
			tmpPath = ""
		}
		tmpFile, err := os.CreateTemp(tmpPath, "filedb_")
		fmt.Printf("tmpPath: %s\n", tmpFile.Name())
		if err != nil {
			panic("Failed to create temp file")
		}
		filename := tmpFile.Name()
		filenames = append(filenames, filename)
		// Writes all zeros into file
		tmpFile.Truncate(int64(currNumEntries * entryLen))
		tmpFile.Close()

		//fmt.Printf("file name: %s\n", filename)
	}

	return filenames
}

func ClearTmp() {
	for _, path := range tmpPaths {
		info, err := os.Stat(path)
		if os.IsNotExist(err) || !info.IsDir() {
			continue
		}
		os.RemoveAll(path)
	}
}

func CreateRandom(nEntries int, entryLen int) []string {
	numPathsPresent := getNumPathsPresent()
	if nEntries%numPathsPresent != 0 {
		nEntries = nEntries + numPathsPresent - nEntries%numPathsPresent
	}
	filenames := CreateTmp(nEntries, entryLen)
	db := Open(filenames, nEntries, entryLen)
	numFiles := len(filenames)
	entriesPerFile := nEntries / numFiles
	//if nEntries%numFiles != 0 {
	//	entriesPerFile += 1
	//}
	// Add 1 chunk size to end of file for padding allocation
	entriesPerFile = (entriesPerFile/chunkSize + 1) * chunkSize
	done := make(chan bool)
	workersPerFile := 4
	numWorkers := numFiles * workersPerFile
	entriesPerWorker := entriesPerFile / workersPerFile
	for i := 0; i < numWorkers; i++ {
		go func(workerIdx int) {
			fileIdx := workerIdx / workersPerFile
			offset := workerIdx % workersPerFile
			r := mrand.New(mrand.NewSource(time.Now().UnixNano()))

			blockSize := entryLen * chunkSize // Write in 1GB blocks
			buf := make([]byte, blockSize)
			r.Read(buf)

			// Might overlap slightly with next worker, but that's ok
			for j := offset * entriesPerWorker * entryLen; j < (offset+1)*entriesPerWorker*entryLen; j += blockSize {
				r.Read(buf)
				_, err := db.f[fileIdx].WriteAt(buf, int64(j))
				if err != nil {
					panic(err)
				}
			}
			done <- true
		}(i)
	}
	for i := 0; i < numWorkers; i++ {
		<-done
	}

	// Flush all writes to disk
	for _, f := range db.f {
		f.Sync()
	}
	return filenames
}

func Open(filenames []string, nEntries int, entryLen int) *FileDB {
	files := []*os.File{}
	for _, filename := range filenames {
		f, err := os.OpenFile(filename, os.O_RDWR, 0666)
		if err != nil {
			panic(err)
		}
		files = append(files, f)
	}
	numPathsPresent := getNumPathsPresent()
	directFiles := []DirectFile{}
	for _, filename := range filenames {
		directFile, err := OpenDirect(filename)
		if err != nil {
			panic(err)
		}
		directFiles = append(directFiles, directFile)
	}
	for i, filename := range filenames {
		info, err := os.Stat(filename)
		if err != nil {
			panic(err)
		}
		filesize := info.Size()
		if filesize%int64(entryLen) != 0 {
			padding := int64(entryLen) - filesize%int64(entryLen)
			files[i].Truncate(filesize + int64(padding))
			fmt.Printf("EXTENDING*******\n")
		}
	}
	return &FileDB{nEntries, entryLen, files, directFiles, nEntries / numPathsPresent}
}

func (db *FileDB) Extend(newTotalEntries int) {
	db.nEntries = newTotalEntries
	entriesPerFile := newTotalEntries / len(db.f)

	for i := 0; i < len(db.f); i++ {
		if i == len(db.f)-1 {
			entriesPerFile = newTotalEntries - i*entriesPerFile
		}
		db.f[i].Truncate(int64(entriesPerFile * db.entryLen))
	}
}

func (db *FileDB) Close() {
	for _, f := range db.f {
		f.Close()
	}
}

func (db *FileDB) Destroy() {
	for _, f := range db.f {
		os.Remove(f.Name())
	}
}

func (db *FileDB) Get(index int, buf []byte) {
	// Shard across files to get better throughput
	if len(buf)%db.entryLen != 0 {
		panic("buf must be a multiple of entryLen")
	}
	bufLoc := 0
	currIdx := index
	for bufLoc < len(buf) {
		chunkIdx := currIdx / chunkSize
		nextBufIdx := min((chunkIdx+1)*chunkSize*db.entryLen, len(buf))
		fileIdx := chunkIdx % len(db.f)
		numFiles := len(db.f)
		fileChunkIdx := chunkIdx / numFiles
		offset := fileChunkIdx*chunkSize + (currIdx % chunkSize)
		_, err := db.f[fileIdx].ReadAt(buf[bufLoc:nextBufIdx], int64(offset*db.entryLen))
		if err != nil {
			fmt.Printf("Error reading from file %d at offset %d with offset value %d -- original index %d\n", fileIdx, offset*db.entryLen, offset, index)
			panic(err)
		}
		bufLoc = nextBufIdx
		currIdx = (chunkIdx + 1) * chunkSize
	}
}

func (db *FileDB) GetDirect(index int, out []byte, scratch []byte) {
	//fmt.Printf("len(out): %d, db.entryLen: %d, len(scratch): %d\n", len(out), db.entryLen, len(scratch))
	if len(out)%db.entryLen != 0 {
		panic("buf must be a multiple of entryLen")
	}

	bufLoc := 0
	currIdx := index
	round := 0

	for bufLoc < len(out) {
		//fmt.Printf("bufLoc: %d, len(out): %d, round: %d, currIdx: %d\n", bufLoc, len(out), round, currIdx)
		chunkIdx := currIdx / chunkSize
		nextBufIdx := min((chunkIdx+1)*chunkSize*db.entryLen, len(out))
		fileIdx := chunkIdx % len(db.f)
		numFiles := len(db.f)
		fileChunkIdx := chunkIdx / numFiles
		offset := fileChunkIdx*chunkSize + (currIdx % chunkSize)

		// Compute aligned direct I/O region
		physOff := offset * db.entryLen
		alignedOff := physOff &^ (4096 - 1)
		delta := int(physOff - alignedOff)

		// Always read into 4096-aligned scratch buffer

		n, _ := db.directFiles[fileIdx].ReadAt(scratch, int64(alignedOff))

		wantLen := nextBufIdx - bufLoc
		if delta+wantLen > n {
			// clamp to available bytes
			wantLen = n - delta
		}

		// Copy the *logical* bytes into final output buffer
		if wantLen > 0 {
			copy(out[bufLoc:bufLoc+wantLen], scratch[delta:delta+wantLen])

			bufLoc += wantLen
		}
		currIdx = (chunkIdx + 1) * chunkSize
		round++
	}
}

func (db *FileDB) Len() int {
	return db.nEntries
}

func (db *FileDB) Put(index int, data []byte) {
	// Shard across files to get better throughput
	if len(data)%db.entryLen != 0 {
		fmt.Printf("data length: %d, entryLen: %d\n", len(data), db.entryLen)
		panic("data must be a multiple of entryLen")
	}
	bufLoc := 0
	currIdx := index
	for bufLoc < len(data) {
		chunkIdx := currIdx / chunkSize
		nextBufIdx := min((chunkIdx+1)*chunkSize*db.entryLen, len(data))
		fileIdx := chunkIdx % len(db.f)
		numFiles := len(db.f)
		fileChunkIdx := chunkIdx / numFiles
		offset := fileChunkIdx*chunkSize + (currIdx % chunkSize)
		_, err := db.f[fileIdx].WriteAt(data[bufLoc:nextBufIdx], int64(offset*db.entryLen))
		if err != nil {
			panic(err)
		}
		bufLoc = nextBufIdx
		currIdx = (chunkIdx + 1) * chunkSize
	}
}

func (db *FileDB) GetUint64(index int) uint64 {
	if db.entryLen != 8 {
		panic("entryLen must be 8")
	}
	buf := make([]byte, 8)
	db.Get(index, buf)
	return binary.LittleEndian.Uint64(buf)
}

func (db *FileDB) PutUint64(index int, val uint64) {
	if db.entryLen != 8 {
		panic("entryLen must be 8")
	}
	buf := make([]byte, 8)
	binary.LittleEndian.PutUint64(buf, val)
	db.Put(index, buf)
}

func (db *FileDB) GetBigInt(index int, val *big.Int) {
	buf := make([]byte, db.entryLen)
	db.Get(index, buf)
	val.SetBytes(buf)
}

func (db *FileDB) PutBigInt(index int, val *big.Int) {
	buf := make([]byte, db.entryLen)
	val.FillBytes(buf)
	db.Put(index, buf)
}

func (db *FileDB) GetShares(index int, shares []share.Share) {
	shareBytes := unsafe.Slice((*byte)(unsafe.Pointer(&shares[0])), len(shares)*8)
	db.Get(index, shareBytes)
}

func (db *FileDB) PutShares(index int, shares []share.Share) {
	shareBytes := unsafe.Slice((*byte)(unsafe.Pointer(&shares[0])), len(shares)*8)
	db.Put(index, shareBytes)
}
