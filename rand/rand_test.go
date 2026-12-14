package rand

import (
	"fmt"
	"math/big"
	"testing"
)

func TestRandomPRG(t *testing.T) {
	prg := RandomPRG()
	if prg == nil {
		t.Fatal("RandomPRG() returned nil")
	}
}

func TestPRGRead(t *testing.T) {
	key := RandomPRGKey()
	prg := NewPRG(key)

	out1 := make([]byte, 32)
	out2 := make([]byte, 32)

	n, err := prg.Read(out1)
	if err != nil {
		t.Fatal(err)
	}
	if n != 32 {
		t.Errorf("Expected to read 32 bytes, got %d", n)
	}

	n, err = prg.Read(out2)
	if err != nil {
		t.Fatal(err)
	}

	// Verify outputs are different
	different := false
	for i := 0; i < len(out1); i++ {
		if out1[i] != out2[i] {
			different = true
			break
		}
	}
	if !different {
		t.Error("PRG generated identical byte sequences")
	}
}

func TestPRGBool(t *testing.T) {
	prg := RandomPRG()

	// Test multiple bool generations
	seen := make(map[bool]bool)
	for i := 0; i < 100; i++ {
		seen[prg.Bool()] = true
	}

	if len(seen) != 2 {
		t.Error("PRG Bool() did not generate both true and false")
	}
}

func TestPRGUint32(t *testing.T) {
	prg := RandomPRG()

	// Test multiple uint32 generations
	seen := make(map[uint32]bool)
	for i := 0; i < 1000; i++ {
		seen[prg.Uint32()] = true
	}

	if len(seen) < 100 {
		t.Error("PRG Uint32() generated too few unique values")
	}
}

func TestPRGUint64(t *testing.T) {
	prg := RandomPRG()

	// Test multiple uint64 generations
	seen := make(map[uint64]bool)
	for i := 0; i < 1000; i++ {
		seen[prg.Uint64()] = true
	}

	if len(seen) < 100 {
		t.Error("PRG Uint64() generated too few unique values")
	}
}

func TestPRGInt(t *testing.T) {
	prg := RandomPRG()
	mod := big.NewInt(100)

	// Test multiple Int generations
	seen := make(map[int64]bool)
	for i := 0; i < 1000; i++ {
		val := prg.Int(mod)
		if val.Cmp(mod) >= 0 {
			t.Error("PRG Int() generated value >= modulus")
		}
		seen[val.Int64()] = true
	}

	if len(seen) < 50 {
		t.Error("PRG Int() generated too few unique values")
	}
}

func TestPRGBytes(t *testing.T) {
	prg := RandomPRG()

	out1 := make([]byte, 32)
	out2 := make([]byte, 32)

	prg.Bytes(out1)
	prg.Bytes(out2)

	// Verify outputs are different
	different := false
	for i := 0; i < len(out1); i++ {
		if out1[i] != out2[i] {
			different = true
			break
		}
	}
	if !different {
		t.Error("PRG Bytes() generated identical sequences")
	}
}

func TestPRGEncrypt(t *testing.T) {
	prg := RandomPRG()

	in := make([]byte, 16)
	for i := 0; i < 16; i++ {
		in[i] = byte(i)
	}
	out := make([]byte, len(in))
	for i := 0; i < 10; i++ {
		prg.Encrypt(out, in[:])
		fmt.Printf("out: %v\n", out)
		copy(in, out)
	}
}

func BenchmarkPRGBytes(b *testing.B) {
	prg := RandomPRG()
	out := make([]byte, 1<<30)
	for i := 0; i < b.N; i++ {
		prg.Bytes(out)
	}
	b.SetBytes(int64(len(out)))
}
