package share

import (
	"lightweb/rand"
	"math/big"
	"testing"
)

func TestGenShareBig(t *testing.T) {
	prg := rand.RandomPRG()
	val := big.NewInt(42)
	mod := big.NewInt(101)

	s0, s1 := Big(prg, val, mod)

	// Verify shares sum to val mod m
	sum := new(big.Int)
	sum.Add(s0, s1)
	sum.Mod(sum, mod)

	if sum.Cmp(val) != 0 {
		t.Errorf("Shares sum to %v, expected %v", sum, val)
	}

	// Verify shares are in range [0,mod)
	if s0.Sign() < 0 || s0.Cmp(mod) >= 0 {
		t.Errorf("Share 0 = %v not in range [0,%v)", s0, mod)
	}

	if s1.Sign() < 0 || s1.Cmp(mod) >= 0 {
		t.Errorf("Share 1 = %v not in range [0,%v)", s1, mod)
	}
}
