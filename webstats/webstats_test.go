package webstats

import (
	"encoding/json"
	"net"
	"net/http"
	"testing"
	"time"
)

func TestRecorder(t *testing.T) {
	r := New("private")
	id := r.RequestStart("http://www.webmd.com/")
	r.AddBytes(208, 0)
	r.AddBytes(0, 2425)
	r.SetBatchRunning(true)
	if s := r.Snapshot(); s.InFlight != 1 || !s.BatchRunning || s.Requests != 0 {
		t.Fatalf("mid-request snapshot wrong: %+v", s)
	}
	r.AddBatch(Batch{Rounds: 17, MetadataQueries: 51, UsefulMetadataQueries: 38})
	r.RequestEnd(id, 1234)
	s := r.Snapshot()
	if s.InFlight != 0 || s.Requests != 1 || s.BytesUp != 208 || s.BytesDown != 2425 ||
		s.BatchRunning || len(s.Batches) != 1 || s.Batches[0].UsefulMetadataQueries != 38 {
		t.Fatalf("snapshot wrong: %+v", s)
	}
	if len(s.Log) != 1 || s.Log[0].URL != "http://www.webmd.com/" || s.Log[0].RespBytes != 1234 ||
		s.Log[0].EndMs < s.Log[0].StartMs || s.Log[0].StartMs == 0 || s.Batches[0].EndMs == 0 {
		t.Fatalf("request log wrong: %+v %+v", s.Log, s.Batches)
	}
	s.Batches[0].Rounds = 0 // snapshots must not alias the recorder's state
	if r.Snapshot().Batches[0].Rounds != 17 {
		t.Fatal("snapshot aliases recorder batches")
	}
	r.Reset()
	late := r.RequestStart("http://late/")
	r.Reset()
	r.RequestEnd(late, 5) // started before the reset: ignored, no panic
	if s := r.Snapshot(); s.Requests != 1 || s.BytesUp != 0 || len(s.Batches) != 0 || len(s.Log) != 0 || s.Mode != "private" {
		t.Fatalf("reset wrong: %+v", s)
	}
}

func TestServe(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	addr := l.Addr().String()
	l.Close()
	r := New("baseline")
	r.AddBytes(28, 194)
	r.Serve(addr)
	var resp *http.Response
	for i := 0; i < 50; i++ {
		if resp, err = http.Get("http://" + addr + "/stats"); err == nil {
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	if err != nil {
		t.Fatal(err)
	}
	var s Snapshot
	if err := json.NewDecoder(resp.Body).Decode(&s); err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	if s.Mode != "baseline" || s.BytesUp != 28 || s.BytesDown != 194 {
		t.Fatalf("GET /stats wrong: %+v", s)
	}
	if resp, _ := http.Get("http://" + addr + "/reset"); resp.StatusCode != http.StatusMethodNotAllowed {
		t.Fatalf("GET /reset: status %d", resp.StatusCode)
	}
	resp, err = http.Post("http://"+addr+"/reset", "", nil)
	if err != nil || resp.StatusCode != http.StatusNoContent {
		t.Fatalf("POST /reset: %v %v", err, resp)
	}
	if r.Snapshot().BytesUp != 0 {
		t.Fatal("reset via HTTP did not clear counters")
	}
}
