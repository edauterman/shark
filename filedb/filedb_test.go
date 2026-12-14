package filedb

import (
	crand "crypto/rand"
	"os"
	"testing"
)

func TestFileDB(t *testing.T) {
	nEntries := 1000
	entryLen := 1024
	// Create new FileDB instance
	filenames := CreateRandom(nEntries, entryLen)
	for _, filename := range filenames {
		defer os.Remove(filename)
	}

	db := Open(filenames, nEntries, entryLen)

	readIdx := 7
	buf := make([]byte, entryLen)
	db.Get(readIdx, buf)
	if len(buf) != entryLen {
		t.Fatalf("Data length mismatch. Got %d, want %d", len(buf), entryLen)
	}
	db.Close()

	f, err := os.Open(filenames[0])
	if err != nil {
		t.Fatalf("Failed to open temp file: %v", err)
	}

	data2 := make([]byte, len(buf))
	f.ReadAt(data2, int64(readIdx*entryLen))
	for i := 0; i < len(buf); i++ {
		if buf[i] != data2[i] {
			t.Fatalf("Data mismatch at index %d. Got %d, want %d", i, data2[i], buf[i])
		}
	}
	f.Close()

	db = Open(filenames, nEntries, entryLen)
	data3 := make([]byte, 100*len(buf))
	crand.Read(data3)
	readIdx2 := 8
	db.Put(readIdx2, data3)
	data4 := make([]byte, 100*len(buf))
	db.Get(readIdx2, data4)
	for i := 0; i < len(buf); i++ {
		if data3[i] != data4[i] {
			t.Fatalf("Data mismatch at index %d. Got %d, want %d", i, data4[i], buf[i])
		}
	}
	db.Close()
	db.Destroy()

	nEntries2 := 1000
	entryLen2 := 8
	// Create new FileDB instance
	filenames2 := CreateRandom(nEntries2, entryLen2)
	for _, filename := range filenames2 {
		defer os.Remove(filename)
	}
	db2 := Open(filenames2, nEntries2, entryLen2)
	// Test writing and reading uint32 values
	testVals := []uint64{0, 1, 42, 255, 65535, 4294967295}
	for i, val := range testVals {
		db2.PutUint64(i, val)
		got := db2.GetUint64(i)
		if got != val {
			t.Errorf("Entry %d: got %d, want %d", i, got, val)
		}
	}
	db2.Close()
	db2.Destroy()
}
