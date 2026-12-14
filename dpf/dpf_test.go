// From https://github.com/dkales/dpf-go/tree/master

package dpf

import (
	"bytes"
	"crypto/aes"
	"fmt"
	"lightweb/mpc"
	"lightweb/rand"
	"math/big"
	"testing"
)

func BenchmarkXor16(bench *testing.B) {
	a := new(block)
	b := new(block)
	c := new(block)
	for i := 0; i < bench.N; i++ {
		xor16(c[:], b[:], a[:])
	}
}

func TestEval(test *testing.T) {
	logN := uint64(64)
	alpha := big.NewInt(123)
	state := InitDPFState()
	a, b := Gen(alpha, logN, state)
	for i := uint64(0); i < (uint64(1) << 10); i++ {
		aa := Eval(0, a, big.NewInt(int64(i)), logN, state)
		bb := Eval(1, b, big.NewInt(int64(i)), logN, state)
		fmt.Printf("i: %d, aa: %d, bb: %d\n", i, aa, bb)
		if (aa+bb == 1 && alpha.Cmp(big.NewInt(int64(i))) != 0) || (aa+bb == 0 && alpha.Cmp(big.NewInt(int64(i))) == 0) {
			if alpha.Cmp(big.NewInt(int64(i))) != 0 {
				fmt.Printf("i (%d) != alpha (%d) -  %d + %d = %d\n", i, alpha, aa, bb, aa+bb)
			} else {
				fmt.Printf("i == alpha, %d + %d = %d\n", aa, bb, aa+bb)
			}
			test.Fail()
		}
	}
}

func TestEvalBig(test *testing.T) {
	logN := uint64(8)
	alpha := big.NewInt(123)
	mod := mpc.LegModulusGold
	state := InitDPFState()
	a, b := GenBig(alpha, logN, mod, state)
	for i := uint64(0); i < (uint64(1) << logN); i++ {
		aa := new(big.Int)
		bb := new(big.Int)
		EvalBig(0, a, big.NewInt(int64(i)), logN, mod, state, aa)
		EvalBig(1, b, big.NewInt(int64(i)), logN, mod, state, bb)
		res := new(big.Int).Add(aa, bb)
		res.Mod(res, mod)
		if alpha.Cmp(big.NewInt(int64(i))) != 0 && res.Cmp(big.NewInt(0)) != 0 {
			fmt.Printf("i (%v) != alpha (%v) -  %v + %v = %v\n", i, alpha, aa, bb, res)
			test.Fail()
		}
		if alpha.Cmp(big.NewInt(int64(i))) == 0 && res.Cmp(big.NewInt(1)) != 0 {
			fmt.Printf("i == alpha, %v + %v = %v\n", aa, bb, res)
			test.Fail()
		} else if alpha.Cmp(big.NewInt(int64(i))) == 0 && res.Cmp(big.NewInt(1)) == 0 {
			fmt.Printf("i == alpha, %v + %v = %v\n", aa, bb, res)
		}
	}
}

// replayFromRootSeeds re-runs Gen's tree walk from both root seeds and returns
// the point alpha if the walk is consistent with every correction word in ka.
func replayFromRootSeeds(ka DPFkey, s0In, s1In []byte, logN uint64, state *DPFState) *big.Int {
	t0 := ka[16]
	t1 := t0 ^ 1
	s0 := append([]byte{}, s0In...)
	s1 := append([]byte{}, s1In...)
	s0L, s0R, s1L, s1R := make([]byte, 16), make([]byte, 16), make([]byte, 16), make([]byte, 16)
	l, r := make([]byte, 16), make([]byte, 16)
	alpha := new(big.Int)
	for i := uint64(0); i < logN; i++ {
		cw := ka[17+i*18 : 17+i*18+18]
		scw := cw[:16]
		t0L, t0R := prg(state.prfL, state.prfR, s0, s0L, s0R)
		t1L, t1R := prg(state.prfL, state.prfR, s1, s1L, s1R)
		xor16(l, s0L, s1L)
		xor16(r, s0R, s1R)
		var k0, k1 []byte
		var kt0, kt1, tcw byte
		switch {
		case bytes.Equal(scw, l): // lose L, keep R: alpha bit is 1
			alpha.SetBit(alpha, int(logN-1-i), 1)
			k0, k1, kt0, kt1, tcw = s0R, s1R, t0R, t1R, cw[17]
		case bytes.Equal(scw, r): // lose R, keep L: alpha bit is 0
			k0, k1, kt0, kt1, tcw = s0L, s1L, t0L, t1L, cw[16]
		default:
			return nil
		}
		next0, next1 := append([]byte{}, k0...), append([]byte{}, k1...)
		if t0 != 0 {
			xor16(next0, next0, scw)
			kt0 ^= tcw
		}
		if t1 != 0 {
			xor16(next1, next1, scw)
			kt1 ^= tcw
		}
		s0, s1, t0, t1 = next0, next1, kt0, kt1
	}
	return alpha
}

// TestKeyDoesNotRevealPoint is a regression test for a leak where the DPF PRG
// was plain fixed-key AES under public keys: an evaluator could invert the
// first correction word to recover the other party's root seed and hence alpha.
// With the MMO construction, that inversion must fail.
func TestKeyDoesNotRevealPoint(t *testing.T) {
	mod := mpc.LegModulusGold
	logN := uint64(mod.BitLen())
	cL, _ := aes.NewCipher(prfKeyL[:])
	cR, _ := aes.NewCipher(prfKeyR[:])
	prg0 := rand.RandomPRG()

	for trial := 0; trial < 20; trial++ {
		state := InitDPFState()
		alpha := prg0.Int(mod)
		ka, kb := Gen(alpha, logN, state)

		// Sanity check: the replay itself is correct given both true seeds.
		if got := replayFromRootSeeds(ka, ka[:16], kb[:16], logN, state); got == nil || got.Cmp(alpha) != 0 {
			t.Fatalf("trial %d: replay with true seeds failed", trial)
		}

		// Attack using only party 0's key: guess the losing direction at the
		// root, recover AES_k(s1) from the correction word, and invert AES.
		s0 := ka[:16]
		scw := ka[17:33]
		s0L, s0R := make([]byte, 16), make([]byte, 16)
		prg(state.prfL, state.prfR, s0, s0L, s0R)
		for _, h := range []struct {
			dec  func(dst, src []byte)
			mine []byte
		}{{cL.Decrypt, s0L}, {cR.Decrypt, s0R}} {
			for lsb := byte(0); lsb < 2; lsb++ {
				y := make([]byte, 16)
				xor16(y, scw, h.mine)
				y[0] |= lsb
				s1 := make([]byte, 16)
				h.dec(s1, y)
				if got := replayFromRootSeeds(ka, s0, s1, logN, state); got != nil && got.Cmp(alpha) == 0 {
					t.Fatalf("trial %d: recovered alpha from party 0's key alone", trial)
				}
			}
		}
	}
}

// TestEvalPair checks that a pair key gives 1 at alpha and 0 elsewhere in both
// outputs, over the full 384-bit stash-tag domain.
func TestEvalPair(t *testing.T) {
	mod := mpc.LegModulusGold
	logN := uint64(mod.BitLen())
	prg0 := rand.RandomPRG()
	state := InitDPFState()
	for trial := 0; trial < 20; trial++ {
		alpha := prg0.Int(mod)
		ka, kb := GenPair(alpha, logN, mod, state)
		points := []*big.Int{alpha, prg0.Int(mod), new(big.Int).Xor(alpha, big.NewInt(1))}
		for j, x := range points {
			a, b := new(big.Int), new(big.Int)
			u := EvalPair(0, ka, x, logN, mod, state, a) + EvalPair(1, kb, x, logN, mod, state, b)
			a.Add(a, b).Mod(a, mod)
			want := int64(0)
			if j == 0 {
				want = 1
			}
			if u != uint64(want) || a.Cmp(big.NewInt(want)) != 0 {
				t.Fatalf("trial %d point %d: got (%d, %v), want %d", trial, j, u, a, want)
			}
		}
	}
}

func benchStashEntry(b *testing.B, pair bool) {
	mod := mpc.LegModulusGold
	logN := uint64(mod.BitLen())
	state := InitDPFState()
	prg0 := rand.RandomPRG()
	alpha, x := prg0.Int(mod), prg0.Int(mod)
	res := new(big.Int)
	if pair {
		k, _ := GenPair(alpha, logN, mod, state)
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			EvalPair(0, k, x, logN, mod, state, res)
		}
		return
	}
	k, _ := Gen(alpha, logN, state)
	kbig, _ := GenBig(alpha, logN, mod, state)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		Eval(0, k, x, logN, state)
		EvalBig(0, kbig, x, logN, mod, state, res)
	}
}

// Per-stash-entry cost of the stash lookup (both outputs, 384-bit domain).
func BenchmarkStashEntryEvalPlusEvalBig(b *testing.B) { benchStashEntry(b, false) }
func BenchmarkStashEntryEvalPair(b *testing.B)        { benchStashEntry(b, true) }
