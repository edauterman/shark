package mpc

import (
	"lightweb/net"
	"lightweb/rand"
	"lightweb/share"
	"math/big"
)

var LegModulusGold *big.Int
var g *big.Int

type LegPrecompGold struct {
	TShare     *big.Int
	TgInvShare *big.Int
}

// Leader:
//
//	Input: None
//	Output: None
func LegPRFGoldLeader(l *MultiplyBigLeader, net *net.Network, prg *rand.PRGReader) {
	LegPRFGoldLeaderBatch(l, net, prg, 1)
}

// LegPRFGoldLeaderBatch helps the followers evaluate n PRF instances in
// parallel (one multiplication round and one opening round in total).
// l must have been created with capacity at least n.
func LegPRFGoldLeaderBatch(l *MultiplyBigLeader, net *net.Network, prg *rand.PRGReader, n int) {
	precomp0 := make([]LegPrecompGold, n)
	precomp1 := make([]LegPrecompGold, n)

	for i := 0; i < n; i++ {
		// Sample random t
		t := prg.Int(LegModulusGold)

		// Compute t^{-g}
		tgInv := new(big.Int).Exp(t, g, LegModulusGold)
		tgInv.ModInverse(tgInv, LegModulusGold)

		// Compute shares of t and t^{-g}
		precomp0[i].TShare, precomp1[i].TShare = share.Big(prg, t, LegModulusGold)
		precomp0[i].TgInvShare, precomp1[i].TgInvShare = share.Big(prg, tgInv, LegModulusGold)
	}

	net.Send(1, precomp0)
	net.Send(2, precomp1)

	// Run multiplication protocol
	l.Multiply(n)
}

// Follower:
//
//	Inputs: Share of PRF key k, Share of input x
//	Output: Share of PRF value F(k, x)
func LegPRFGoldFollower1(f *MultiplyBigFollower, net *net.Network, kShare *big.Int, xShare *big.Int) *big.Int {
	return LegPRFGoldFollower1Batch(f, net, []*big.Int{kShare}, []*big.Int{xShare})[0]
}

func LegPRFGoldFollower2(f *MultiplyBigFollower, net *net.Network, kShare *big.Int, xShare *big.Int) *big.Int {
	return LegPRFGoldFollower2Batch(f, net, []*big.Int{kShare}, []*big.Int{xShare})[0]
}

// LegPRFGoldFollower1Batch / LegPRFGoldFollower2Batch:
//
//	Inputs: Shares of PRF keys k_i, shares of inputs x_i
//	Output: Shares of PRF values F(k_i, x_i)
func LegPRFGoldFollower1Batch(f *MultiplyBigFollower, net *net.Network, kShares []*big.Int, xShares []*big.Int) []*big.Int {
	return legPRFGoldFollowerBatch(f, net, kShares, xShares, 1)
}

func LegPRFGoldFollower2Batch(f *MultiplyBigFollower, net *net.Network, kShares []*big.Int, xShares []*big.Int) []*big.Int {
	return legPRFGoldFollowerBatch(f, net, kShares, xShares, 2)
}

func legPRFGoldFollowerBatch(f *MultiplyBigFollower, net *net.Network, kShares []*big.Int, xShares []*big.Int, partyIdx int) []*big.Int {
	n := len(kShares)
	if len(xShares) != n {
		panic("kShares and xShares must have the same length")
	}

	var precomp []LegPrecompGold
	net.Recv(0, &precomp)
	if len(precomp) != n {
		panic("LegPRFGold: precomputation length mismatch")
	}

	evalPoints := make([]*big.Int, n)
	tShares := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		evalPoints[i] = new(big.Int).Add(kShares[i], xShares[i])
		evalPoints[i].Mod(evalPoints[i], LegModulusGold)
		tShares[i] = precomp[i].TShare
	}

	// u = t * evalPoint = t * (k+x)
	var uShares []*big.Int
	var otherUShares []*big.Int
	if partyIdx == 1 {
		uShares = f.Multiply1(evalPoints, tShares)
		net.Send(2, uShares)
		net.Recv(2, &otherUShares)
	} else {
		uShares = f.Multiply2(evalPoints, tShares)
		net.Recv(1, &otherUShares)
		net.Send(1, uShares)
	}

	res := make([]*big.Int, n)
	u := new(big.Int)
	for i := 0; i < n; i++ {
		u.Add(otherUShares[i], uShares[i])
		u.Mod(u, LegModulusGold)

		// Compute u^g, then divide out t^g
		res[i] = new(big.Int).Exp(u, g, LegModulusGold)
		res[i].Mul(res[i], precomp[i].TgInvShare)
		res[i].Mod(res[i], LegModulusGold)
	}
	return res
}

func LegPRFGoldPlaintext(key *big.Int, x *big.Int) *big.Int {
	res := new(big.Int)
	res.Add(key, x)
	res.Mod(res, LegModulusGold)
	res.Exp(res, g, LegModulusGold)
	return res
}

func init() {
	// g where log(g) = 2lambda
	// From GoldPRF paper: g = 2^256 − 33375
	g = new(big.Int)
	g.Exp(big.NewInt(2), big.NewInt(256), nil)
	g.Sub(g, big.NewInt(33375))

	// p = 2^128 * g + 1
	LegModulusGold = new(big.Int)
	LegModulusGold.Exp(big.NewInt(2), big.NewInt(128), nil)
	LegModulusGold.Mul(LegModulusGold, g)
	LegModulusGold.Add(LegModulusGold, big.NewInt(1))
}

func LegPRFGoldKeyGen(prg *rand.PRGReader) *big.Int {
	return prg.Int(LegModulusGold)
}
