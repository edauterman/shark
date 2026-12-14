package share

import (
	"bytes"
	"encoding/gob"
	"lightweb/rand"
	"testing"
)

func TestTripleGeneration(t *testing.T) {
	// Generate 5 triples
	prg := rand.RandomPRG()
	t0, t1 := GenTriple(prg)

	// Sum up shares
	var aSum Share
	var bSum Share
	var cSum Share

	aSum += t0.AShare
	bSum += t0.BShare
	cSum += t0.CShare

	aSum += t1.AShare
	bSum += t1.BShare
	cSum += t1.CShare

	// Verify that the sums satisfy the multiplication relationship
	if aSum*bSum != cSum {
		t.Errorf("Triple shares don't satisfy relationship: (%d * %d) != %d",
			aSum, bSum, cSum)
	}

	// Test that triples are random
	t0, t1 = GenTriple(prg)
	if t0.AShare == t1.AShare &&
		t0.BShare == t1.BShare &&
		t0.CShare == t1.CShare {
		t.Error("Generated identical triples - should be random")
	}
}
func TestTripleGobEncoding(t *testing.T) {
	// Create a test triple
	triple := BeaverTriple{
		AShare: Share(123),
		BShare: Share(456),
		CShare: Share(789),
	}

	// Encode to bytes
	var buf bytes.Buffer
	enc := gob.NewEncoder(&buf)
	err := enc.Encode(triple)
	if err != nil {
		t.Fatalf("Failed to encode triple: %v", err)
	}

	// Decode back
	dec := gob.NewDecoder(&buf)
	var decoded BeaverTriple
	err = dec.Decode(&decoded)
	if err != nil {
		t.Fatalf("Failed to decode triple: %v", err)
	}

	// Verify fields match
	if triple.AShare != decoded.AShare {
		t.Errorf("AShare mismatch: got %v, want %v", decoded.AShare, triple.AShare)
	}
	if triple.BShare != decoded.BShare {
		t.Errorf("BShare mismatch: got %v, want %v", decoded.BShare, triple.BShare)
	}
	if triple.CShare != decoded.CShare {
		t.Errorf("CShare mismatch: got %v, want %v", decoded.CShare, triple.CShare)
	}
}
