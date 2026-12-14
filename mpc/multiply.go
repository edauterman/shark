package mpc

import (
	"lightweb/net"
	"lightweb/rand"
	"lightweb/share"
	"unsafe"
)

// -- 3PC multiplication on additively secret-shared values

// Leader (Party 0):
//		Input:  None
//		Output: None
// Followers (Parties 1 and 2):
//		Input:  Additive shares of x and y
//		Output: Additive shares of x*y

type MultiplyLeader struct {
	net  *net.Network
	prg  []*rand.PRGReader
	n    int
	buf0 [][]byte
	buf1 [][]byte
}

type MultiplyFollower struct {
	net     *net.Network
	n       int
	triples [][]byte
	dShares [][]byte
	eShares [][]byte
	d       [][]byte
	e       [][]byte
}

func NewMultiplyLeader(net *net.Network, prg []*rand.PRGReader, n int, workers int) *MultiplyLeader {
	if net.MyIdx() != 0 {
		panic("Leader must be party 0")
	}
	l := new(MultiplyLeader)
	l.net = net
	l.prg = prg
	l.n = n
	l.buf0 = make([][]byte, workers)
	l.buf1 = make([][]byte, workers)
	for i := 0; i < workers; i++ {
		l.buf0[i] = make([]byte, n*3*8)
		l.buf1[i] = make([]byte, n*3*8)
	}
	return l
}
func (l *MultiplyLeader) Multiply(n int) {
	l.MultiplyParallel(0, n)
}

func (l *MultiplyLeader) MultiplyParallel(workerIdx, n int) {
	if n > l.n {
		panic("n too large")
	}
	var triple0 share.BeaverTriple
	var triple1 share.BeaverTriple
	triples0 := unsafe.Slice((*uint64)(unsafe.Pointer(&l.buf0[workerIdx][0])), n*3)
	triples1 := unsafe.Slice((*uint64)(unsafe.Pointer(&l.buf1[workerIdx][0])), n*3)
	for i := 0; i < n; i++ {
		triple0, triple1 = share.GenTriple(l.prg[workerIdx])
		triples0[i*3] = triple0.AShare
		triples0[i*3+1] = triple0.BShare
		triples0[i*3+2] = triple0.CShare
		triples1[i*3] = triple1.AShare
		triples1[i*3+1] = triple1.BShare
		triples1[i*3+2] = triple1.CShare
	}

	l.net.SendBytesParallel(1, workerIdx, l.buf0[workerIdx][0:n*3*8])
	l.net.SendBytesParallel(2, workerIdx, l.buf1[workerIdx][0:n*3*8])
}

func NewMultiplyFollower(net *net.Network, n int, workers int) *MultiplyFollower {
	f := new(MultiplyFollower)
	f.net = net
	f.n = n
	f.triples = make([][]byte, workers)
	f.dShares = make([][]byte, workers)
	f.eShares = make([][]byte, workers)
	f.d = make([][]byte, workers)
	f.e = make([][]byte, workers)
	for i := 0; i < workers; i++ {
		f.triples[i] = make([]byte, n*3*8)
		f.dShares[i] = make([]byte, n*8)
		f.eShares[i] = make([]byte, n*8)
		f.d[i] = make([]byte, n*8)
		f.e[i] = make([]byte, n*8)
	}
	return f
}

func (f *MultiplyFollower) Multiply1(xShare, yShare []share.Share) []share.Share {
	return f.Multiply1Parallel(0, xShare, yShare)
}

// Pass in pre-allocated slices for d, dSharesOther, e, eSharesOther, results, and triples
func (f *MultiplyFollower) Multiply1Parallel(workerIdx int, xShare, yShare []share.Share) []share.Share {
	if len(xShare) != len(yShare) {
		panic("xShare and yShare must have the same length")
	}
	n := len(xShare)
	if n > f.n {
		panic("n too large")
	}

	results := make([]share.Share, n)
	f.net.RecvBytesParallel(0, workerIdx, f.triples[workerIdx][0:n*3*8])
	triplesu64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.triples[workerIdx][0])), n*3)
	dSharesu64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.dShares[workerIdx][0])), n)
	eSharesu64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.eShares[workerIdx][0])), n)
	dU64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.d[workerIdx][0])), n)
	eU64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.e[workerIdx][0])), n)

	f.net.RecvBytesParallel(2, workerIdx, f.dShares[workerIdx][0:n*8])
	f.net.RecvBytesParallel(2, workerIdx, f.eShares[workerIdx][0:n*8])

	for i := 0; i < n; i++ {
		// Publish   [d] = [x] - [a]
		dShare := xShare[i] - triplesu64[i*3]
		// Publish 	 [e] = [y] - [b]
		eShare := yShare[i] - triplesu64[i*3+1]

		// Reconstruct d and e
		dU64[i] = dShare + dSharesu64[i]
		eU64[i] = eShare + eSharesu64[i]
	}

	f.net.SendBytesParallel(2, workerIdx, f.d[workerIdx][0:n*8])
	f.net.SendBytesParallel(2, workerIdx, f.e[workerIdx][0:n*8])

	for i := 0; i < n; i++ {
		// Output shares for party 1 is:
		//	 		[xy] = de + d[b] + e[a] + [c]
		results[i] = (dU64[i] * eU64[i]) + dU64[i]*triplesu64[i*3+1] + eU64[i]*triplesu64[i*3] + triplesu64[i*3+2]
	}

	return results

}

func (f *MultiplyFollower) Multiply2(xShare, yShare []share.Share) []share.Share {
	return f.Multiply2Parallel(0, xShare, yShare)
}

func (f *MultiplyFollower) Multiply2Parallel(workerIdx int, xShare, yShare []share.Share) []share.Share {
	if len(xShare) != len(yShare) {
		panic("xShare and yShare must have the same length")
	}

	n := len(xShare)
	if n > f.n {
		panic("n too large")
	}

	results := make([]share.Share, n)

	f.net.RecvBytesParallel(0, workerIdx, f.triples[workerIdx][0:n*3*8])
	triplesu64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.triples[workerIdx][0])), n*3)
	dSharesu64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.dShares[workerIdx][0])), n)
	eSharesu64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.eShares[workerIdx][0])), n)
	dU64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.d[workerIdx][0])), n)
	eU64 := unsafe.Slice((*uint64)(unsafe.Pointer(&f.e[workerIdx][0])), n)

	for i := 0; i < n; i++ {
		// Publish   [d] = [x] - [a]
		dSharesu64[i] = xShare[i] - triplesu64[i*3]
		// Publish 	 [e] = [y] - [b]
		eSharesu64[i] = yShare[i] - triplesu64[i*3+1]
	}

	f.net.SendBytesParallel(1, workerIdx, f.dShares[workerIdx][0:n*8])
	f.net.SendBytesParallel(1, workerIdx, f.eShares[workerIdx][0:n*8])

	f.net.RecvBytesParallel(1, workerIdx, f.d[workerIdx][0:n*8])
	f.net.RecvBytesParallel(1, workerIdx, f.e[workerIdx][0:n*8])

	for i := 0; i < n; i++ {
		// Output shares for party 2:
		//	 		[xy] = d[b] + e[a] + c
		results[i] = (dU64[i] * triplesu64[i*3+1]) + (eU64[i] * triplesu64[i*3]) + triplesu64[i*3+2]
	}

	return results
}
