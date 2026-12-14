package share

import (
	"lightweb/rand"
	"math/big"
)

type BeaverTripleBig struct {
	AShare *big.Int
	BShare *big.Int
	CShare *big.Int
}

func GenTriplesBig(prg *rand.PRGReader, mod *big.Int) (BeaverTripleBig, BeaverTripleBig) {
	// Generate random values
	a := prg.Int(mod)
	b := prg.Int(mod)
	c := new(big.Int).Mul(a, b)
	c.Mod(c, mod)

	// Generate shares
	aShare0, aShare1 := Big(prg, a, mod)
	bShare0, bShare1 := Big(prg, b, mod)
	cShare0, cShare1 := Big(prg, c, mod)

	t0 := BeaverTripleBig{
		AShare: aShare0,
		BShare: bShare0,
		CShare: cShare0,
	}

	t1 := BeaverTripleBig{
		AShare: aShare1,
		BShare: bShare1,
		CShare: cShare1,
	}

	return t0, t1
}
