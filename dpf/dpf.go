// From https://github.com/dkales/dpf-go/tree/master

package dpf

import (
	"crypto/aes"
	"crypto/cipher"
	mrand "crypto/rand"
	"encoding/binary"
	"encoding/gob"
	"math/big"
)

type DPFkey []byte
type block [16]byte

// DPFState holds the fixed-key ciphers and scratch buffers for DPF operations.
// A DPFState must not be shared between goroutines.
type DPFState struct {
	prfL   cipher.Block
	prfR   cipher.Block
	s      *block
	sL     *block
	sR     *block
	lastcw *big.Int
	bigbuf []byte // scratch for convertBlockBig
}

func init() {
	gob.Register(DPFkey{})
}

// Public fixed keys for the DPF's fixed-key AES. Because these keys are public,
// AES under them must only be used through the MMO construction (see mmo):
// plain AES_k(x) is invertible by anyone and would leak the other party's seeds.
var prfKeyL = [16]byte{36, 156, 50, 234, 92, 230, 49, 9, 174, 170, 205, 160, 98, 236, 29, 243}
var prfKeyR = [16]byte{209, 12, 199, 173, 29, 74, 44, 128, 194, 224, 14, 44, 2, 201, 110, 28}

func InitDPFState() *DPFState {
	prfL, err := aes.NewCipher(prfKeyL[:])
	if err != nil {
		panic(err)
	}
	prfR, err := aes.NewCipher(prfKeyR[:])
	if err != nil {
		panic(err)
	}
	return &DPFState{
		prfL:   prfL,
		prfR:   prfR,
		s:      new(block),
		sL:     new(block),
		sR:     new(block),
		lastcw: new(big.Int),
	}
}

func getT(in []byte) byte {
	return in[0] & 1
}

func clr(in []byte) {
	in[0] &^= 0x1
}

// mmo computes the Matyas-Meyer-Oseas function out = AES_k(in) XOR in, which is
// one-way even though k is public. out and in must not alias.
func mmo(prf cipher.Block, out, in []byte) {
	prf.Encrypt(out, in)
	xor16(out, out, in)
}

// convertBlock maps a leaf seed to a uint64 output: MMO(seed) truncated.
func convertBlock(prfL cipher.Block, in []byte) uint64 {
	var out [16]byte
	mmo(prfL, out[:], in[:])
	return binary.BigEndian.Uint64(out[0:8])
}

// convertBlockBig maps a leaf seed to an element of Z_mod using the blocks
// MMO(seed ^ (tweak+i)) for i = 0, 1, .... Leaf seeds have their low bit
// cleared, so distinct tweaks give distinct, domain-separated inputs.
func convertBlockBig(state *DPFState, in []byte, mod *big.Int, tweak byte, res *big.Int) {
	nbytes := mod.BitLen() / 8
	if len(state.bigbuf) != nbytes {
		state.bigbuf = make([]byte, nbytes)
	}
	var inctr [16]byte
	for i := 0; i < nbytes/16; i++ {
		copy(inctr[:], in)
		inctr[0] ^= tweak + byte(i)
		mmo(state.prfL, state.bigbuf[i*16:(i+1)*16], inctr[:])
	}
	res.SetBytes(state.bigbuf)
	res.Mod(res, mod)
}

// prg expands seed into its left and right children (with control bits).
func prg(prfL cipher.Block, prfR cipher.Block, seed, s0, s1 []byte) (byte, byte) {
	mmo(prfL, s0, seed)
	t0 := getT(s0)
	clr(s0)
	mmo(prfR, s1, seed)
	t1 := getT(s1)
	clr(s1)
	return t0, t1
}

func xor16(dst, src1, src2 []byte) {
	for i := 0; i < 16; i++ {
		dst[i] = src1[i] ^ src2[i]
	}
}

func treeDepth(logN uint64) uint64 {
	if logN >= 7 {
		return logN
	}
	return 0
}

// genTree builds the shared prefix of both keys (root seed, control bit, and
// per-level correction words) for a point function at alpha. It returns the two
// key prefixes, the common correction words, and the final seeds and control
// bit of party 1 needed to compute the output correction word(s).
func genTree(alpha *big.Int, logN uint64, state *DPFState) (ka, kb, CW []byte, s0, s1 *block, t1 byte) {
	prfL := state.prfL
	prfR := state.prfR
	s0 = new(block)
	s1 = new(block)
	scw := new(block)
	if _, err := mrand.Read(s0[:]); err != nil {
		panic(err)
	}
	if _, err := mrand.Read(s1[:]); err != nil {
		panic(err)
	}

	t0 := getT(s0[:])
	t1 = t0 ^ 1

	clr(s0[:])
	clr(s1[:])

	ka = append(ka, s0[:]...)
	ka = append(ka, t0)
	kb = append(kb, s1[:]...)
	kb = append(kb, t1)

	stop := treeDepth(logN)
	CW = make([]byte, 0, stop*18)
	s0L := new(block)
	s0R := new(block)
	s1L := new(block)
	s1R := new(block)
	for i := uint64(0); i < stop; i++ {
		t0L, t0R := prg(prfL, prfR, s0[:], s0L[:], s0R[:])
		t1L, t1R := prg(prfL, prfR, s1[:], s1L[:], s1R[:])

		var keep0, keep1 *block
		var keepT0, keepT1, tKeepCW byte
		if alpha.Bit(int(logN-1-i)) != 0 {
			// KEEP = R, LOSE = L
			xor16(scw[:], s0L[:], s1L[:])
			tLCW := t0L ^ t1L
			tRCW := t0R ^ t1R ^ 1
			CW = append(CW, scw[:]...)
			CW = append(CW, tLCW, tRCW)
			keep0, keep1, keepT0, keepT1, tKeepCW = s0R, s1R, t0R, t1R, tRCW
		} else {
			// KEEP = L, LOSE = R
			xor16(scw[:], s0R[:], s1R[:])
			tLCW := t0L ^ t1L ^ 1
			tRCW := t0R ^ t1R
			CW = append(CW, scw[:]...)
			CW = append(CW, tLCW, tRCW)
			keep0, keep1, keepT0, keepT1, tKeepCW = s0L, s1L, t0L, t1L, tLCW
		}
		*s0 = *keep0
		if t0 != 0 {
			xor16(s0[:], s0[:], scw[:])
			t0 = keepT0 ^ tKeepCW
		} else {
			t0 = keepT0
		}
		*s1 = *keep1
		if t1 != 0 {
			xor16(s1[:], s1[:], scw[:])
			t1 = keepT1 ^ tKeepCW
		} else {
			t1 = keepT1
		}
	}
	return ka, kb, CW, s0, s1, t1
}

// lastCW64 computes the uint64 output correction word
// (-1)^{t1} (1 - Conv(s0) + Conv(s1)).
func lastCW64(state *DPFState, s0, s1 *block, t1 byte) []byte {
	cwlast := uint64(1) - convertBlock(state.prfL, s0[:]) + convertBlock(state.prfL, s1[:])
	if t1 == 1 {
		cwlast = -cwlast
	}
	out := make([]byte, 8)
	binary.BigEndian.PutUint64(out, cwlast)
	return out
}

// lastCWBig computes the Z_mod output correction word
// (-1)^{t1} (1 - Conv(s0) + Conv(s1)) mod mod.
func lastCWBig(state *DPFState, s0, s1 *block, t1 byte, mod *big.Int, tweak byte) []byte {
	convs0 := new(big.Int)
	convs1 := new(big.Int)
	convertBlockBig(state, s0[:], mod, tweak, convs0)
	convertBlockBig(state, s1[:], mod, tweak, convs1)
	cwlast := new(big.Int).Sub(big.NewInt(1), convs0)
	cwlast.Add(cwlast, convs1)
	cwlast.Mod(cwlast, mod)
	if t1 == 1 {
		cwlast.Sub(mod, cwlast)
	}
	cwlast.Mod(cwlast, mod)
	out := make([]byte, mod.BitLen()/8)
	cwlast.FillBytes(out)
	return out
}

func finishKeys(ka, kb, CW []byte, tail ...[]byte) (DPFkey, DPFkey) {
	for _, t := range tail {
		CW = append(CW, t...)
	}
	ka = append(ka, CW...)
	kb = append(kb, CW...)
	return ka, kb
}

// Gen outputs keys for a point function that is 1 (in Z_{2^64}) at alpha, 0 o/w.
func Gen(alpha *big.Int, logN uint64, state *DPFState) (DPFkey, DPFkey) {
	ka, kb, CW, s0, s1, t1 := genTree(alpha, logN, state)
	return finishKeys(ka, kb, CW, lastCW64(state, s0, s1, t1))
}

// GenBig outputs keys for a point function that is 1 (in Z_mod) at alpha, 0 o/w.
func GenBig(alpha *big.Int, logN uint64, mod *big.Int, state *DPFState) (DPFkey, DPFkey) {
	ka, kb, CW, s0, s1, t1 := genTree(alpha, logN, state)
	return finishKeys(ka, kb, CW, lastCWBig(state, s0, s1, t1, mod, 0))
}

// pairBigTweak domain-separates the Z_mod output of a pair key from its uint64
// output, which uses MMO(seed) (tweak 0).
const pairBigTweak = 1

// GenPair outputs keys for a point function at alpha with two outputs that
// share one evaluation tree: 1 in Z_{2^64} and 1 in Z_mod at alpha, 0 o/w.
// Evaluate with EvalPair. Equivalent to Gen + GenBig at the same alpha, but
// half the key size and half the evaluation cost.
func GenPair(alpha *big.Int, logN uint64, mod *big.Int, state *DPFState) (DPFkey, DPFkey) {
	ka, kb, CW, s0, s1, t1 := genTree(alpha, logN, state)
	return finishKeys(ka, kb, CW,
		lastCW64(state, s0, s1, t1),
		lastCWBig(state, s0, s1, t1, mod, pairBigTweak))
}

// evalTree walks the evaluation path for x, leaving the leaf seed in state.s
// and returning the leaf control bit. Only the child on the path is computed
// at each level (one AES call per level).
func evalTree(k DPFkey, x *big.Int, logN uint64, state *DPFState) byte {
	copy(state.s[:], k[:16])
	t := k[16]
	child := state.sL[:]

	stop := treeDepth(logN)
	for i := uint64(0); i < stop; i++ {
		cw := k[17+i*18 : 17+i*18+18]
		var tc byte
		if x.Bit(int(logN-1-i)) != 0 {
			mmo(state.prfR, child, state.s[:])
			tc = getT(child)
			clr(child)
			if t != 0 {
				xor16(child, child, cw[:16])
				tc ^= cw[17]
			}
		} else {
			mmo(state.prfL, child, state.s[:])
			tc = getT(child)
			clr(child)
			if t != 0 {
				xor16(child, child, cw[:16])
				tc ^= cw[16]
			}
		}
		copy(state.s[:], child)
		t = tc
	}
	return t
}

func output64(party uint32, state *DPFState, t byte, lastcw []byte) uint64 {
	ret := convertBlock(state.prfL, state.s[:])
	if t != 0 {
		ret += binary.BigEndian.Uint64(lastcw)
	}
	if party == 0 {
		return ret
	}
	return -ret
}

func outputBig(party uint32, state *DPFState, t byte, lastcw []byte, mod *big.Int, tweak byte, ret *big.Int) {
	convertBlockBig(state, state.s[:], mod, tweak, ret)
	if t != 0 {
		state.lastcw.SetBytes(lastcw)
		ret.Add(ret, state.lastcw)
		ret.Mod(ret, mod)
	}
	if party != 0 {
		ret.Sub(mod, ret)
		ret.Mod(ret, mod)
	}
}

// Eval evaluates a key from Gen at x. party is 0 or 1.
func Eval(party uint32, k DPFkey, x *big.Int, logN uint64, state *DPFState) uint64 {
	t := evalTree(k, x, logN, state)
	return output64(party, state, t, k[len(k)-8:])
}

// EvalBig evaluates a key from GenBig at x, writing the result to ret.
// party is 0 or 1.
func EvalBig(party uint32, k DPFkey, x *big.Int, logN uint64, mod *big.Int, state *DPFState, ret *big.Int) {
	t := evalTree(k, x, logN, state)
	outputBig(party, state, t, k[len(k)-mod.BitLen()/8:], mod, 0, ret)
}

// EvalPair evaluates a key from GenPair at x with a single tree walk,
// returning the Z_{2^64} output and writing the Z_mod output to retBig.
// party is 0 or 1.
func EvalPair(party uint32, k DPFkey, x *big.Int, logN uint64, mod *big.Int, state *DPFState, retBig *big.Int) uint64 {
	t := evalTree(k, x, logN, state)
	nbig := mod.BitLen() / 8
	bigCW := k[len(k)-nbig:]
	cw64 := k[len(k)-nbig-8 : len(k)-nbig]
	outputBig(party, state, t, bigCW, mod, pairBigTweak, retBig)
	return output64(party, state, t, cw64)
}
