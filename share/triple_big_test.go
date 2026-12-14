package share

import (
	"bytes"
	"encoding/gob"
	"lightweb/rand"
	"math/big"
	"testing"
)

func TestTripleGenerationBig(t *testing.T) {
	// Generate 5 triples with modulus 101
	mod := big.NewInt(101231)
	prg := rand.RandomPRG()
	t0, t1 := GenTriplesBig(prg, mod)

	// Sum up shares
	aSum := new(big.Int)
	bSum := new(big.Int)
	cSum := new(big.Int)

	aSum.Add(aSum, t0.AShare)
	bSum.Add(bSum, t0.BShare)
	cSum.Add(cSum, t0.CShare)

	aSum.Add(aSum, t1.AShare)
	bSum.Add(bSum, t1.BShare)
	cSum.Add(cSum, t1.CShare)

	aSum.Mod(aSum, mod)
	bSum.Mod(bSum, mod)
	cSum.Mod(cSum, mod)

	// Verify that the sums satisfy the multiplication relationship
	expected := new(big.Int).Mul(aSum, bSum)
	expected.Mod(expected, mod)

	if cSum.Cmp(expected) != 0 {
		t.Errorf("Triple shares don't satisfy relationship: (%s * %s) != %s",
			aSum.String(), bSum.String(), cSum.String())
	}

	// Test that triples are random
	t0, t1 = GenTriplesBig(prg, mod)
	if t0.AShare.Cmp(t1.AShare) == 0 &&
		t0.BShare.Cmp(t1.BShare) == 0 &&
		t0.CShare.Cmp(t1.CShare) == 0 {
		t.Error("Generated identical triples - should be random")
	}
}

func TestTripleBigGobEncoding(t *testing.T) {
	// Create a test triple
	triple := BeaverTripleBig{
		AShare: big.NewInt(123),
		BShare: big.NewInt(456),
		CShare: big.NewInt(789),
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
	var decoded BeaverTripleBig
	err = dec.Decode(&decoded)
	if err != nil {
		t.Fatalf("Failed to decode triple: %v", err)
	}

	// Verify fields match
	if triple.AShare.Cmp(decoded.AShare) != 0 {
		t.Errorf("AShare mismatch: got %v, want %v", decoded.AShare, triple.AShare)
	}
	if triple.BShare.Cmp(decoded.BShare) != 0 {
		t.Errorf("BShare mismatch: got %v, want %v", decoded.BShare, triple.BShare)
	}
	if triple.CShare.Cmp(decoded.CShare) != 0 {
		t.Errorf("CShare mismatch: got %v, want %v", decoded.CShare, triple.CShare)
	}
}
