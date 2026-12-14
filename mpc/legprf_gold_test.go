package mpc

import (
	"lightweb/net"
	"lightweb/rand"
	"lightweb/share"
	"math/big"
	"testing"
)

func TestLegPRFGold(t *testing.T) {
	prg := rand.RandomPRG()

	// Test multiple input pairs
	testCases := []struct {
		key *big.Int
		x   *big.Int
	}{
		{
			key: big.NewInt(2),
			x:   big.NewInt(5),
		},
		{
			key: big.NewInt(9),
			x:   big.NewInt(1010),
		},
		{
			key: big.NewInt(12313),
			x:   big.NewInt(7),
		},
		{
			key: big.NewInt(1),
			x:   big.NewInt(2),
		},
		{
			key: big.NewInt(0),
			x:   big.NewInt(123456),
		},
		{
			key: big.NewInt(999999),
			x:   big.NewInt(888888),
		},
		{
			key: LegPRFGoldKeyGen(prg),
			x:   LegPRFGoldKeyGen(prg),
		},
		{
			key: LegPRFGoldKeyGen(prg),
			x:   big.NewInt(9),
		},
	}

	for _, tc := range testCases {
		testLegPRFGoldOnce(t, tc.key, tc.x)
	}
}

func testLegPRFGoldOnce(t *testing.T, key *big.Int, x *big.Int) {

	// Create test networks
	nets := net.NewTestNetwork(3, 1)

	workers := 1

	prg := make([]*rand.PRGReader, workers)
	for i := 0; i < workers; i++ {
		prg[i] = rand.RandomPRG()
	}
	// Generate shares for x and key
	xShare0, xShare1 := share.Big(prg[0], x, LegModulusGold)
	keyParty1, keyParty2 := share.Big(prg[0], key, LegModulusGold)

	// Run LegPRF protocol
	done := make(chan bool)

	go func() {
		l := NewMultiplyBigLeader(nets[0], prg, 1, LegModulusGold, workers)
		LegPRFGoldLeader(l, nets[0], prg[0])

		done <- true
	}()

	results := make([]*big.Int, 2)
	go func() {
		f := NewMultiplyBigFollower(nets[1], 1, LegModulusGold, workers)
		results[0] = LegPRFGoldFollower1(f, nets[1], keyParty1, xShare0)
		done <- true
	}()

	go func() {
		f := NewMultiplyBigFollower(nets[2], 1, LegModulusGold, workers)
		results[1] = LegPRFGoldFollower2(f, nets[2], keyParty2, xShare1)
		done <- true
	}()

	// Wait for all parties to finish
	for i := 0; i < 3; i++ {
		<-done
	}

	res := new(big.Int)
	res.Add(results[0], results[1])
	res.Mod(res, LegModulusGold)
	expected := LegPRFGoldPlaintext(key, x)

	if res.Cmp(expected) != 0 {
		t.Errorf("LegPRF gave incorrect result: got %v, expected %v", res, expected)
	}
}

func TestLegPRFGoldBatch(t *testing.T) {
	for _, n := range []int{1, 2, 7, 64} {
		testLegPRFGoldBatch(t, n)
	}
}

func testLegPRFGoldBatch(t *testing.T, n int) {
	nets := net.NewTestNetwork(3, 1)
	prg := []*rand.PRGReader{rand.RandomPRG()}

	keys := make([]*big.Int, n)
	xs := make([]*big.Int, n)
	kShares := [2][]*big.Int{make([]*big.Int, n), make([]*big.Int, n)}
	xShares := [2][]*big.Int{make([]*big.Int, n), make([]*big.Int, n)}
	for i := 0; i < n; i++ {
		keys[i] = LegPRFGoldKeyGen(prg[0])
		if i%2 == 1 {
			keys[i] = big.NewInt(0)
		}
		xs[i] = prg[0].Int(LegModulusGold)
		kShares[0][i], kShares[1][i] = share.Big(prg[0], keys[i], LegModulusGold)
		xShares[0][i], xShares[1][i] = share.Big(prg[0], xs[i], LegModulusGold)
	}

	done := make(chan bool)
	go func() {
		l := NewMultiplyBigLeader(nets[0], prg, n, LegModulusGold, 1)
		LegPRFGoldLeaderBatch(l, nets[0], rand.RandomPRG(), n)
		done <- true
	}()
	results := make([][]*big.Int, 2)
	go func() {
		f := NewMultiplyBigFollower(nets[1], n, LegModulusGold, 1)
		results[0] = LegPRFGoldFollower1Batch(f, nets[1], kShares[0], xShares[0])
		done <- true
	}()
	go func() {
		f := NewMultiplyBigFollower(nets[2], n, LegModulusGold, 1)
		results[1] = LegPRFGoldFollower2Batch(f, nets[2], kShares[1], xShares[1])
		done <- true
	}()
	for i := 0; i < 3; i++ {
		<-done
	}

	for i := 0; i < n; i++ {
		res := new(big.Int).Add(results[0][i], results[1][i])
		res.Mod(res, LegModulusGold)
		if expected := LegPRFGoldPlaintext(keys[i], xs[i]); res.Cmp(expected) != 0 {
			t.Errorf("batch n=%d, index %d: got %v, expected %v", n, i, res, expected)
		}
	}
}

func BenchmarkLegPRFGoldPlaintext(b *testing.B) {
	prg := rand.RandomPRG()
	key := LegPRFGoldKeyGen(prg)
	for i := 0; i < b.N; i++ {
		LegPRFGoldPlaintext(key, big.NewInt(int64(i)))
	}
}
