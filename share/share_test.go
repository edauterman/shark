package share

import (
	"encoding/binary"
	"lightweb/rand"
	"testing"
)

func TestShare(t *testing.T) {
	prg := rand.RandomPRG()
	shares := Uint64(prg, 10)

	sum := Share(0)
	for _, share := range shares {
		sum += share
	}

	if sum != 10 {
		t.Errorf("Expected sum of shares to be 10, got %d", sum)
	}
}
func TestMinusOne(t *testing.T) {
	x := Share(1)
	x += MinusOne
	if x != 0 {
		t.Errorf("Expected x + MinusOne to be 0, got %d", x)
	}
}

func TestBytes(t *testing.T) {
	input := []byte{1, 2, 3, 4, 5, 6, 7, 8}
	prg := rand.RandomPRG()

	shares := make([][]byte, 2)
	shares[0] = make([]byte, len(input))
	shares[1] = make([]byte, len(input))
	Bytes(prg, input, shares[0], shares[1])

	if len(shares) != 2 {
		t.Errorf("Expected 2 shares, got %d", len(shares))
	}

	if len(shares[0]) != len(input) || len(shares[1]) != len(input) {
		t.Errorf("Share lengths don't match input length")
	}

	// Reconstruct and verify using uint32s
	result := make([]byte, len(input))
	for i := 0; i < len(input); i += 8 {
		share0 := binary.LittleEndian.Uint64(shares[0][i : i+8])
		share1 := binary.LittleEndian.Uint64(shares[1][i : i+8])
		sum := share0 + share1
		binary.LittleEndian.PutUint64(result[i:i+8], sum)
	}

	for i := 0; i < len(input); i++ {
		if result[i] != input[i] {
			t.Errorf("Reconstruction failed at index %d: expected %d, got %d",
				i, input[i], result[i])
		}
	}
}
func TestReconstruct(t *testing.T) {
	// Create test data
	input := []byte{1, 2, 3, 4, 5, 6, 7, 8}
	prg := rand.RandomPRG()
	// Convert to shares
	shares := make([][]Share, 2)
	for i := 0; i < len(input); i += 8 {
		val := binary.LittleEndian.Uint64(input[i : i+8])
		s := Uint64(prg, Share(val))
		if i == 0 {
			shares[0] = make([]Share, len(input)/8)
			shares[1] = make([]Share, len(input)/8)
		}
		shares[0][i/8] = s[0]
		shares[1][i/8] = s[1]
	}

	// Reconstruct
	result := Reconstruct(shares)

	// Verify reconstruction
	if len(result) != len(input) {
		t.Errorf("Expected reconstructed length %d, got %d", len(input), len(result))
	}

	for i := 0; i < len(input); i++ {
		if result[i] != input[i] {
			t.Errorf("Reconstruction failed at index %d: expected %d, got %d",
				i, input[i], result[i])
		}
	}
}

func TestBytesWithRandomness(t *testing.T) {
	inputlen := 100 * 8
	input := make([]byte, inputlen)
	for i := 0; i < inputlen; i++ {
		input[i] = byte(i % 256)
	}
	prg := rand.RandomPRG()

	shares := make([][]byte, 2)
	shares[0] = make([]byte, len(input))
	prg.Bytes(shares[0])
	shares[1] = make([]byte, len(input))
	BytesWithRandomness(input, shares[0], shares[1])

	if len(shares) != 2 {
		t.Errorf("Expected 2 shares, got %d", len(shares))
	}

	if len(shares[0]) != len(input) || len(shares[1]) != len(input) {
		t.Errorf("Share lengths don't match input length")
	}

	// Reconstruct and verify using uint32s
	result := make([]byte, len(input))
	for i := 0; i < len(input); i += 8 {
		share0 := binary.LittleEndian.Uint64(shares[0][i : i+8])
		share1 := binary.LittleEndian.Uint64(shares[1][i : i+8])
		sum := share0 + share1
		binary.LittleEndian.PutUint64(result[i:i+8], sum)
	}

	for i := 0; i < len(input); i++ {
		if result[i] != input[i] {
			t.Errorf("Reconstruction failed at index %d: expected %d, got %d",
				i, input[i], result[i])
		}
	}
}

func BenchmarkBytesWithRandomness(b *testing.B) {
	inputlen := 1000 * 8
	input := make([]byte, inputlen)
	for i := 0; i < inputlen; i++ {
		input[i] = byte(i % 256)
	}
	prg := rand.RandomPRG()

	shares := make([][]byte, 2)
	shares[0] = make([]byte, len(input))
	prg.Bytes(shares[0])
	shares[1] = make([]byte, len(input))
	for i := 0; i < b.N; i++ {
		BytesWithRandomness(input, shares[0], shares[1])
	}
}
