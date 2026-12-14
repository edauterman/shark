package prf

import (
	"bytes"
	"testing"
)

func TestPRFDistinctInputs(t *testing.T) {
	key := RandomPRFKey()
	prf := NewPRF(key, 32)

	out1 := make([]byte, 32)
	out2 := make([]byte, 32)

	// Test that different inputs give different outputs
	prf.Eval(1, out1)
	prf.Eval(2, out2)

	if bytes.Equal(out1, out2) {
		t.Error("PRF evaluated to same output for different inputs")
	}

	// Test that same input gives same output
	var out3 = make([]byte, 32)
	prf.Eval(1, out3)

	if !bytes.Equal(out1, out3) {
		t.Error("PRF evaluated to different outputs for same input")
	}
}
