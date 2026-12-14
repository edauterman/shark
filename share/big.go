package share

import (
	"crypto/sha256"
	"encoding/binary"
	"lightweb/rand"
	"math/big"
)

func Big(prg *rand.PRGReader, val *big.Int, mod *big.Int) (*big.Int, *big.Int) {
	r := prg.Int(mod)
	s := prg.Int(mod)

	s.Sub(val, r)
	s.Mod(s, mod)

	return r, s
}

func BigArray(prg *rand.PRGReader, val []*big.Int, mod *big.Int) ([]*big.Int, []*big.Int) {
	shares0 := make([]*big.Int, len(val))
	shares1 := make([]*big.Int, len(val))
	for i := 0; i < len(val); i++ {
		shares0[i], shares1[i] = Big(prg, val[i], mod)
	}
	return shares0, shares1
}

func HashToShare(val *big.Int, mod *big.Int) Share {
	buf := make([]byte, mod.BitLen()/8+1)
	val.FillBytes(buf)
	hash := sha256.Sum256(buf)
	ret := Share(binary.BigEndian.Uint64(hash[0:8]))
	return ret
}
