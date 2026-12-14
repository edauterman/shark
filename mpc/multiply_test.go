package mpc

import (
	"lightweb/net"
	"lightweb/rand"
	"lightweb/share"
	mrand "math/rand/v2"
	"testing"
)

func TestMultiply(t *testing.T) {
	// Create test networks
	nets := net.NewTestNetwork(3, 1)

	// Test values
	x := share.Share(1)
	y := share.Share(0)
	expected := share.Share(x * y)

	workers := 1
	prg := make([]*rand.PRGReader, workers)
	for i := 0; i < workers; i++ {
		prg[i] = rand.RandomPRG()
	}

	// Generate shares for x and y
	xShares := share.Uint64(prg[0], x) // Only followers get shares
	yShares := share.Uint64(prg[0], y)

	// Run multiplication protocol
	done := make(chan bool)

	go func() {
		ml := NewMultiplyLeader(nets[0], prg, 1, workers)
		ml.Multiply(1)
		done <- true
	}()

	results := make([]share.Share, 2)
	go func() {
		ml := NewMultiplyFollower(nets[1], 1, workers)
		results[0] = ml.Multiply1([]share.Share{xShares[0]}, []share.Share{yShares[0]})[0]
		done <- true
	}()

	go func() {
		ml := NewMultiplyFollower(nets[2], 1, workers)
		results[1] = ml.Multiply2([]share.Share{xShares[1]}, []share.Share{yShares[1]})[0]
		done <- true
	}()

	// Wait for all parties to finish
	for i := 0; i < 3; i++ {
		<-done
	}

	// Verify results
	result := results[0] + results[1]
	if result != expected {
		t.Errorf("Multiplication failed. Got %d, expected %d", result, expected)
	}
}

func TestCubicPolynomial(t *testing.T) {
	// Create test networks
	nets := net.NewTestNetwork(3, 1)

	// Test values
	x := share.Share(7)                                    // Input value
	c1 := share.Share(1234)                                // Coefficient of x^3
	c2 := share.Share(5678)                                // Coefficient of x^2
	c3 := share.Share(9012)                                // Coefficient of x
	c4 := share.Share(3456)                                // Constant term
	expected := share.Share(c1*x*x*x + c2*x*x + c3*x + c4) // Expected output

	// Generate shares for x
	workers := 1
	prg := make([]*rand.PRGReader, workers)
	for i := 0; i < workers; i++ {
		prg[i] = rand.RandomPRG()
	}
	xShares := share.Uint64(prg[0], x)
	done := make(chan bool)

	// First compute x^2, then x^3
	squareResults := make([]share.Share, 2)
	cubeResults := make([]share.Share, 2)

	go func() {
		// First multiplication for x^2
		// Second multiplication for x^3
		ml := NewMultiplyLeader(nets[0], prg, 1, workers)
		ml.Multiply(1)
		ml.Multiply(1)
		done <- true
	}()

	go func() {
		// Compute both multiplications in follower 1
		ml := NewMultiplyFollower(nets[1], 1, workers)
		squareResults[0] = ml.Multiply1([]share.Share{xShares[0]}, []share.Share{xShares[0]})[0]
		cubeResults[0] = ml.Multiply1([]share.Share{squareResults[0]}, []share.Share{xShares[0]})[0]
		done <- true
	}()

	go func() {
		// Compute both multiplications in follower 2
		ml := NewMultiplyFollower(nets[2], 1, workers)
		squareResults[1] = ml.Multiply2([]share.Share{xShares[1]}, []share.Share{xShares[1]})[0]
		cubeResults[1] = ml.Multiply2([]share.Share{squareResults[1]}, []share.Share{xShares[1]})[0]
		done <- true
	}()

	// Wait for all computations
	for i := 0; i < 3; i++ {
		<-done
	}

	// Compute final result: c1*x^3 + c2*x^2 + c3*x + c4
	// Note: coefficients are public so we can multiply directly
	results := make([]share.Share, 2)
	results[0] = c1*cubeResults[0] + c2*squareResults[0] + c3*xShares[0] + c4
	results[1] = c1*cubeResults[1] + c2*squareResults[1] + c3*xShares[1]

	// Verify results
	result := results[0] + results[1]
	if result != expected {
		t.Errorf("Cubic computation failed. Got %d, expected %d", result, expected)
	}
}

func TestMultiplyLongArrays(t *testing.T) {
	// Set up test network
	nets := net.NewTestNetwork(3, 1)

	// Test with array of 100 elements
	n := 100
	x := make([]uint64, n)
	y := make([]uint64, n)
	expected := make([]share.Share, n)

	workers := 1
	prg := make([]*rand.PRGReader, workers)
	for i := 0; i < workers; i++ {
		prg[i] = rand.RandomPRG()
	}

	// Generate random test values and compute expected results
	for i := 0; i < n; i++ {
		x[i] = prg[0].Uint64()
		y[i] = prg[0].Uint64()
		expected[i] = share.Share(x[i] * y[i])
	}

	// Generate shares for x and y arrays
	xShares0 := make([]share.Share, n)
	xShares1 := make([]share.Share, n)
	yShares0 := make([]share.Share, n)
	yShares1 := make([]share.Share, n)
	for i := 0; i < n; i++ {
		xs := share.Uint64(prg[0], x[i])
		xShares0[i] = xs[0]
		xShares1[i] = xs[1]

		ys := share.Uint64(prg[0], y[i])
		yShares0[i] = ys[0]
		yShares1[i] = ys[1]
	}

	done := make(chan bool)

	// Run multiplication protocol
	results := make([][]share.Share, 2)

	go func() {
		ml := NewMultiplyLeader(nets[0], prg, n, workers)
		ml.Multiply(n)
		done <- true
	}()

	go func() {
		ml := NewMultiplyFollower(nets[1], n, workers)
		results[0] = ml.Multiply1(xShares0, yShares0)
		done <- true
	}()

	go func() {
		ml := NewMultiplyFollower(nets[2], n, workers)
		results[1] = ml.Multiply2(xShares1, yShares1)
		done <- true
	}()

	// Wait for all computations
	for i := 0; i < 3; i++ {
		<-done
	}

	// Verify results
	for i := 0; i < n; i++ {
		result := results[0][i] + results[1][i]
		if result != expected[i] {
			t.Errorf("Multiplication failed at index %d. Got %d, expected %d", i, result, expected[i])
		}
	}
}

func TestMultiplyLargeArrays(t *testing.T) {
	// Create test networks
	nets := net.NewTestNetwork(3, 1)
	workers := 1
	prg := make([]*rand.PRGReader, workers)
	for i := 0; i < workers; i++ {
		prg[i] = rand.RandomPRG()
	}
	// Test with larger arrays
	n := 1000
	x := make([]share.Share, n)
	y := make([]share.Share, n)
	expected := make([]share.Share, n)

	// Initialize test values
	for i := 0; i < n; i++ {
		x[i] = share.Share(mrand.Int64())
		y[i] = share.Share(mrand.Int64())
		expected[i] = share.Share(x[i] * y[i])
	}

	// Generate shares for x and y arrays
	xShares0 := make([]share.Share, n)
	xShares1 := make([]share.Share, n)
	yShares0 := make([]share.Share, n)
	yShares1 := make([]share.Share, n)
	for i := 0; i < n; i++ {
		xs := share.Uint64(prg[0], x[i])
		xShares0[i] = xs[0]
		xShares1[i] = xs[1]

		ys := share.Uint64(prg[0], y[i])
		yShares0[i] = ys[0]
		yShares1[i] = ys[1]
	}

	done := make(chan bool)

	// Run multiplication protocol
	results := make([][]share.Share, 2)
	go func() {
		ml := NewMultiplyLeader(nets[0], prg, n, workers)
		ml.Multiply(n)
		done <- true
	}()

	go func() {
		ml := NewMultiplyFollower(nets[1], n, workers)
		results[0] = ml.Multiply1(xShares0, yShares0)
		done <- true
	}()

	go func() {
		ml := NewMultiplyFollower(nets[2], n, workers)
		results[1] = ml.Multiply2(xShares1, yShares1)
		done <- true
	}()

	// Wait for all computations
	for i := 0; i < 3; i++ {
		<-done
	}

	// Verify results
	for i := 0; i < n; i++ {
		result := results[0][i] + results[1][i]
		if result != expected[i] {
			t.Errorf("Multiplication failed at index %d. Got %d, expected %d", i, result, expected[i])
		}
	}
}
