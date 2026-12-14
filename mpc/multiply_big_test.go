package mpc

import (
	"lightweb/net"
	"lightweb/rand"
	"lightweb/share"
	"math/big"
	mrand "math/rand/v2"
	"testing"
)

func TestMultiplyBig(t *testing.T) {
	// Create test networks
	nets := net.NewTestNetwork(3, 1)

	// Test values
	x := big.NewInt(1)
	y := big.NewInt(0)
	expected := new(big.Int).Mul(x, y)

	// Generate shares for x and y
	mod := big.NewInt(101)
	workers := 1
	prg := make([]*rand.PRGReader, workers)
	for i := 0; i < workers; i++ {
		prg[i] = rand.RandomPRG()
	}
	xShare0, xShare1 := share.Big(prg[0], x, mod) // Only followers get shares
	yShare0, yShare1 := share.Big(prg[0], y, mod)

	// Run multiplication protocol
	done := make(chan bool)

	go func() {
		l := NewMultiplyBigLeader(nets[0], prg, 1, mod, workers)
		l.Multiply(1)
		done <- true
	}()

	results := make([]*big.Int, 2)
	go func() {
		f := NewMultiplyBigFollower(nets[1], 1, mod, workers)
		results[0] = f.Multiply1([]*big.Int{xShare0}, []*big.Int{yShare0})[0]
		done <- true
	}()

	go func() {
		f := NewMultiplyBigFollower(nets[2], 1, mod, workers)
		results[1] = f.Multiply2([]*big.Int{xShare1}, []*big.Int{yShare1})[0]
		done <- true
	}()

	// Wait for all parties to finish
	for i := 0; i < 3; i++ {
		<-done
	}

	// Verify results
	result := new(big.Int).Add(results[0], results[1])
	result.Mod(result, mod)
	if result.Cmp(expected) != 0 {
		t.Errorf("Multiplication failed. Got %s, expected %s", result.String(), expected.String())
	}
}

func TestCubicPolynomialBig(t *testing.T) {
	// Create test networks
	mod := big.NewInt(101123)

	// Test values
	x := big.NewInt(7)     // Input value
	c1 := big.NewInt(1234) // Coefficient of x^3
	c2 := big.NewInt(5678) // Coefficient of x^2
	c3 := big.NewInt(9012) // Coefficient of x
	c4 := big.NewInt(3456) // Constant term

	// Calculate expected = c1*x^3 + c2*x^2 + c3*x + c4
	expected := new(big.Int)
	x2 := new(big.Int).Mul(x, x)
	x3 := new(big.Int).Mul(x2, x)
	term1 := new(big.Int).Mul(c1, x3)
	term2 := new(big.Int).Mul(c2, x2)
	term3 := new(big.Int).Mul(c3, x)
	expected.Add(term1, term2)
	expected.Add(expected, term3)
	expected.Add(expected, c4)
	expected.Mod(expected, mod)

	workers := 1
	nets := net.NewTestNetwork(3, 1)

	// Generate shares for x
	prg := make([]*rand.PRGReader, workers)
	for i := 0; i < workers; i++ {
		prg[i] = rand.RandomPRG()
	}
	xShare0, xShare1 := share.Big(prg[0], x, mod)
	done := make(chan bool)

	// First compute x^2, then x^3
	squareResults := make([]*big.Int, 2)
	cubeResults := make([]*big.Int, 2)

	go func() {
		// First multiplication for x^2
		// Second multiplication for x^3
		l := NewMultiplyBigLeader(nets[0], prg, 1, mod, workers)
		l.Multiply(1)
		l.Multiply(1)
		done <- true
	}()

	go func() {
		// Compute both multiplications in follower 1
		f := NewMultiplyBigFollower(nets[1], 1, mod, workers)
		squareResults[0] = f.Multiply1([]*big.Int{xShare0}, []*big.Int{xShare0})[0]
		cubeResults[0] = f.Multiply1([]*big.Int{squareResults[0]}, []*big.Int{xShare0})[0]
		done <- true
	}()

	go func() {
		// Compute both multiplications in follower 2
		f := NewMultiplyBigFollower(nets[2], 1, mod, workers)
		squareResults[1] = f.Multiply2([]*big.Int{xShare1}, []*big.Int{xShare1})[0]
		cubeResults[1] = f.Multiply2([]*big.Int{squareResults[1]}, []*big.Int{xShare1})[0]
		done <- true
	}()

	// Wait for all computations
	for i := 0; i < 3; i++ {
		<-done
	}

	// Compute final result: c1*x^3 + c2*x^2 + c3*x + c4
	// Note: coefficients are public so we can multiply directly
	results := make([]*big.Int, 2)

	results[0] = new(big.Int)
	term1 = new(big.Int).Mul(c1, cubeResults[0])
	term2 = new(big.Int).Mul(c2, squareResults[0])
	term3 = new(big.Int).Mul(c3, xShare0)
	results[0].Add(term1, term2)
	results[0].Add(results[0], term3)
	results[0].Add(results[0], c4)

	results[1] = new(big.Int)
	term1 = new(big.Int).Mul(c1, cubeResults[1])
	term2 = new(big.Int).Mul(c2, squareResults[1])
	term3 = new(big.Int).Mul(c3, xShare1)
	results[1].Add(term1, term2)
	results[1].Add(results[1], term3)

	// Verify results
	result := new(big.Int).Add(results[0], results[1])
	result.Mod(result, mod)
	if result.Cmp(expected) != 0 {
		t.Errorf("Cubic computation failed. Got %s, expected %s", result.String(), expected.String())
	}
}
func TestMultiplyBigLargeArrays(t *testing.T) {
	// Create test networks
	workers := 10
	nets := net.NewTestNetwork(3, workers)

	// Test with larger arrays
	n := 27
	mod := big.NewInt(1000000007) // Use a prime modulus
	x := make([]*big.Int, n)
	y := make([]*big.Int, n)
	expected := make([]*big.Int, n)

	// Initialize test values
	for i := 0; i < n; i++ {
		x[i] = new(big.Int).SetInt64(mrand.Int64())
		y[i] = new(big.Int).SetInt64(mrand.Int64())
		expected[i] = new(big.Int).Mul(x[i], y[i])
		expected[i].Mod(expected[i], mod)
	}

	prg := make([]*rand.PRGReader, workers)
	for i := 0; i < workers; i++ {
		prg[i] = rand.RandomPRG()
	}

	// Generate shares for x and y arrays
	xShares0 := make([]*big.Int, n)
	xShares1 := make([]*big.Int, n)
	yShares0 := make([]*big.Int, n)
	yShares1 := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		xShares0[i], xShares1[i] = share.Big(prg[0], x[i], mod)
		yShares0[i], yShares1[i] = share.Big(prg[0], y[i], mod)
	}

	done := make(chan bool)

	// Run multiplication protocol
	results := make([][][]*big.Int, workers)
	for i := 0; i < workers; i++ {
		results[i] = make([][]*big.Int, 2)
	}
	l := NewMultiplyBigLeader(nets[0], prg, n, mod, workers)
	f1 := NewMultiplyBigFollower(nets[1], n, mod, workers)
	f2 := NewMultiplyBigFollower(nets[2], n, mod, workers)

	for i := 0; i < workers; i++ {
		go func(worker int) {
			l.MultiplyParallel(worker, n)
			done <- true
		}(i)

		go func(worker int) {
			results[worker][0] = f1.Multiply1Parallel(worker, xShares0, yShares0)
			done <- true
		}(i)

		go func(worker int) {
			results[worker][1] = f2.Multiply2Parallel(worker, xShares1, yShares1)
			done <- true
		}(i)
	}

	// Wait for all computations
	for i := 0; i < workers; i++ {
		for i := 0; i < 3; i++ {
			<-done
		}
	}

	// Verify results
	for worker := 0; worker < workers; worker++ {
		for i := 0; i < n; i++ {
			result := new(big.Int).Add(results[worker][0][i], results[worker][1][i])
			result.Mod(result, mod)
			if result.Cmp(expected[i]) != 0 {
				t.Errorf("Multiplication failed at index %d. Got %s, expected %s", i, result.String(), expected[i].String())
			}
		}
	}
}
