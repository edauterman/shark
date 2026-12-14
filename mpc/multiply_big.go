package mpc

import (
	"encoding/gob"
	"lightweb/net"
	"lightweb/rand"

	//"lightweb/rand"
	"lightweb/share"
	"math/big"
)

// -- 3PC multiplication on additively secret-shared values

// Leader (Party 0):
//		Input:  None
//		Output: None
// Followers (Parties 1 and 2):
//		Input:  Additive shares of x and y
//		Output: Additive shares of x*y

type MultiplyBigLeader struct {
	net      *net.Network
	prg      []*rand.PRGReader
	n        int
	mod      *big.Int
	triples0 [][]share.BeaverTripleBig
	triples1 [][]share.BeaverTripleBig
}

type MultiplyBigFollower struct {
	net     *net.Network
	n       int
	mod     *big.Int
	triples [][]share.BeaverTripleBig
	dShares [][]*big.Int
	eShares [][]*big.Int
	d       [][]*big.Int
	e       [][]*big.Int
}

func init() {
	//gob.Register((*share.BeaverTripleBig)(nil))
	gob.RegisterName("BeaverTripleBigList", []share.BeaverTripleBig{})
	gob.RegisterName("BeaverTripleBig", share.BeaverTripleBig{})
	gob.RegisterName("BigIntList", []*big.Int{})
	gob.RegisterName("BigIntMatrix", [][]*big.Int{})
	gob.RegisterName("BigIntPtr", (*big.Int)(nil))
}

func NewMultiplyBigLeader(net *net.Network, prg []*rand.PRGReader, n int, mod *big.Int, workers int) *MultiplyBigLeader {
	if net.MyIdx() != 0 {
		panic("Leader must be party 0")
	}
	l := &MultiplyBigLeader{
		net:      net,
		prg:      prg,
		n:        n,
		mod:      mod,
		triples0: make([][]share.BeaverTripleBig, workers),
		triples1: make([][]share.BeaverTripleBig, workers),
	}
	for i := 0; i < workers; i++ {
		l.triples0[i] = make([]share.BeaverTripleBig, n)
		l.triples1[i] = make([]share.BeaverTripleBig, n)
	}
	return l
}

func NewMultiplyBigFollower(net *net.Network, n int, mod *big.Int, workers int) *MultiplyBigFollower {
	if net.MyIdx() != 1 && net.MyIdx() != 2 {
		panic("Follower must be party 1 or 2")
	}
	f := &MultiplyBigFollower{
		net:     net,
		n:       n,
		mod:     mod,
		triples: make([][]share.BeaverTripleBig, workers),
		dShares: make([][]*big.Int, workers),
		eShares: make([][]*big.Int, workers),
		d:       make([][]*big.Int, workers),
		e:       make([][]*big.Int, workers),
	}
	for i := 0; i < workers; i++ {
		f.triples[i] = make([]share.BeaverTripleBig, n)
		f.dShares[i] = make([]*big.Int, n)
		f.eShares[i] = make([]*big.Int, n)
		f.d[i] = make([]*big.Int, n)
		f.e[i] = make([]*big.Int, n)
		for j := 0; j < n; j++ {
			f.dShares[i][j] = new(big.Int)
			f.eShares[i][j] = new(big.Int)
			f.d[i][j] = new(big.Int)
			f.e[i][j] = new(big.Int)
		}
	}
	return f
}

func (l *MultiplyBigLeader) Multiply(n int) {
	l.MultiplyParallel(0, n)
}

func (l *MultiplyBigLeader) MultiplyParallel(workerIdx, n int) {
	if n > l.n {
		panic("n too large")
	}
	for i := 0; i < n; i++ {
		l.triples0[workerIdx][i], l.triples1[workerIdx][i] = share.GenTriplesBig(l.prg[workerIdx], l.mod)
	}
	l.net.SendParallel(1, workerIdx, l.triples0[workerIdx][0:n])
	l.net.SendParallel(2, workerIdx, l.triples1[workerIdx][0:n])
}

func (f *MultiplyBigFollower) Multiply1(xShares, yShares []*big.Int) []*big.Int {
	return f.Multiply1Parallel(0, xShares, yShares)
}

func (f *MultiplyBigFollower) Multiply1Parallel(workerIdx int, xShares, yShares []*big.Int) []*big.Int {
	n := len(xShares)
	if len(xShares) != len(yShares) {
		panic("xShares and yShares must have the same length")
	}
	if n > f.n {
		panic("n too large")
	}

	f.net.RecvParallel(0, workerIdx, &(f.triples[workerIdx]))
	f.net.RecvParallel(2, workerIdx, &(f.dShares[workerIdx]))
	f.net.RecvParallel(2, workerIdx, &(f.eShares[workerIdx]))
	for i := 0; i < n; i++ {
		// Publish   [d] = [x] - [a]
		f.d[workerIdx][i].Sub(xShares[i], f.triples[workerIdx][i].AShare)
		// Reconstruct d
		f.d[workerIdx][i].Add(f.d[workerIdx][i], f.dShares[workerIdx][i])
		f.d[workerIdx][i].Mod(f.d[workerIdx][i], f.mod)
		// Publish 	 [e] = [y] - [b]
		f.e[workerIdx][i].Sub(yShares[i], f.triples[workerIdx][i].BShare)
		// Reconstruct e
		f.e[workerIdx][i].Add(f.e[workerIdx][i], f.eShares[workerIdx][i])
		f.e[workerIdx][i].Mod(f.e[workerIdx][i], f.mod)
	}

	f.net.SendParallel(2, workerIdx, f.d[workerIdx][0:n])
	f.net.SendParallel(2, workerIdx, f.e[workerIdx][0:n])
	result := make([]*big.Int, n)
	de := new(big.Int)
	db := new(big.Int)
	ea := new(big.Int)
	for i := 0; i < n; i++ {
		// Output shares for party 1 is:
		//	 		[xy] = de + d[b] + e[a] + [c]
		de.Mul(f.d[workerIdx][i], f.e[workerIdx][i])
		db.Mul(f.d[workerIdx][i], f.triples[workerIdx][i].BShare)
		ea.Mul(f.e[workerIdx][i], f.triples[workerIdx][i].AShare)
		result[i] = new(big.Int)
		result[i].Add(de, db)
		result[i].Add(result[i], ea)
		result[i].Add(result[i], f.triples[workerIdx][i].CShare)
		result[i].Mod(result[i], f.mod)
	}
	return result
}

func (f *MultiplyBigFollower) Multiply2(xShare, yShare []*big.Int) []*big.Int {
	return f.Multiply2Parallel(0, xShare, yShare)
}

func (f *MultiplyBigFollower) Multiply2Parallel(workerIdx int, xShare, yShare []*big.Int) []*big.Int {
	n := len(xShare)
	if len(xShare) != len(yShare) {
		panic("xShare and yShare must have the same length")
	}
	if n > f.n {
		panic("n too large")
	}

	f.net.RecvParallel(0, workerIdx, &f.triples[workerIdx])
	for i := 0; i < n; i++ {
		// Publish   [d] = [x] - [a]
		f.dShares[workerIdx][i].Sub(xShare[i], f.triples[workerIdx][i].AShare)
		f.dShares[workerIdx][i].Mod(f.dShares[workerIdx][i], f.mod)

		// Publish 	 [e] = [y] - [b]
		f.eShares[workerIdx][i].Sub(yShare[i], f.triples[workerIdx][i].BShare)
		f.eShares[workerIdx][i].Mod(f.eShares[workerIdx][i], f.mod)
	}

	f.net.SendParallel(1, workerIdx, f.dShares[workerIdx][0:n])
	f.net.SendParallel(1, workerIdx, f.eShares[workerIdx][0:n])

	f.net.RecvParallel(1, workerIdx, &(f.d[workerIdx]))
	f.net.RecvParallel(1, workerIdx, &(f.e[workerIdx]))
	results := make([]*big.Int, n)
	db := new(big.Int)
	ea := new(big.Int)
	for i := 0; i < n; i++ {
		// Output shares for party 2:
		//	 		[xy] = d[b] + e[a] + c
		db.Mul(f.d[workerIdx][i], f.triples[workerIdx][i].BShare)
		ea.Mul(f.e[workerIdx][i], f.triples[workerIdx][i].AShare)

		results[i] = new(big.Int)
		results[i].Add(db, ea)
		results[i].Add(results[i], f.triples[workerIdx][i].CShare)
		results[i].Mod(results[i], f.mod)
	}
	return results

}
