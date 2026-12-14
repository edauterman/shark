package share

import "lightweb/rand"

type BeaverTriple struct {
	AShare Share
	BShare Share
	CShare Share
}

func GenTriple(prg *rand.PRGReader) (BeaverTriple, BeaverTriple) {
	a := prg.Uint64()
	b := prg.Uint64()
	c := a * b

	aShares := Uint64(prg, a)
	bShares := Uint64(prg, b)
	cShares := Uint64(prg, c)

	return BeaverTriple{
			AShare: aShares[0],
			BShare: bShares[0],
			CShare: cShares[0],
		}, BeaverTriple{
			AShare: aShares[1],
			BShare: bShares[1],
			CShare: cShares[1],
		}
}
