package oram

import (
	"encoding/gob"
	"lightweb/dpf"
	"lightweb/mpc"
	"lightweb/net"
	"lightweb/rand"
	"lightweb/share"
	"math"
	"math/big"
	"runtime"
	"sync"
)

const DPF_OUTPUT_BITS = 64

// params for 1MB entries
// const PROCESS_BLOCK_SIZE = 1 << 6 // for 128KB entries
const PROCESS_BLOCK_SIZE = 1 << 6

//const PROCESS_BLOCK_SIZE = 1 << 10
//const NET_BLOCK_SIZE = 1 << 4

var rsskey1 = rand.PRGKey([]byte{0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10})
var rsskey2 = rand.PRGKey([]byte{0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f, 0x20})
var rsskey3 = rand.PRGKey([]byte{0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30})
var tagkey = rand.PRGKey([]byte{0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f, 0x40})

// fillStashTags deterministically derives n public filler stash tags (shared by
// all parties via tagkey) for benchmarking. Each tag is a Legendre Gold PRF
// output on a random input, so filler tags have the same form as real tags.
func fillStashTags(n int) []*big.Int {
	tagprg := rand.NewPRG(&tagkey)
	k := mpc.LegPRFGoldKeyGen(tagprg)
	tags := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		tags[i] = mpc.LegPRFGoldPlaintext(k, tagprg.Int(mpc.LegModulusGold))
	}
	return tags
}

type SetupMsg struct {
	//DBShare     [][]share.Share
	//Tags        []uint32
	Kdbshare  *big.Int
	DummyLocs []*big.Int
}

type ReadArgs struct {
	Addr0 []byte
	Addr1 []byte
}

type ReadReply struct {
	Data0 []byte
	Data1 []byte
}

type UrlsReply struct {
	URLs []string
}

type NumEntriesReply struct {
	NumEntries int
}

type Job struct {
	offset int
	length int // bytes
}

type DistributedSetupStart struct {
	Kdb         *big.Int
	ShuffleSeed *rand.PRGKey
}

// Expect at least 3
// const MAX_TOTAL_WORKERS = 32 // 96*2 for i3en.24xlarge
const MAX_TOTAL_WORKERS = 96 * 2 // Might need to change to this when running locally

const FINISH_MSG = int64(-1)
const START_SETUP_MSG = int64(-2)
const QUERY_MSG = int64(-3)

func init() {
	gob.Register(SetupMsg{})
	gob.Register(ReadArgs{})
	gob.Register(ReadReply{})
	gob.Register(UrlsReply{})
	gob.Register(DistributedSetupStart{})
}

// stashTagDomainBits is the DPF domain size (in bits) used for stash lookups.
// Stash tags are raw elements of Z_mod, so the domain covers the full bit
// length of mod (384 bits for LegModulusGold). Gen and Eval must both use this.
func stashTagDomainBits(mod *big.Int) uint64 {
	return uint64(mod.BitLen())
}

// Input: party index of generator, party index of other evaluator, index
// used for DPF key evaluation, network, RSS share of stash, entry size,
// 1oo2 sharing of location
// Output: 1oo6 share of stash contents, flag, flagbig
func GetStashContentsEval(prg *rand.PRGReader, prgLock *sync.Mutex, genIdx int, otherEvalIdx int, dpfEvalIdx uint32, network *net.Network, stash []share.Share, uintsPerEntry int, loc *big.Int, workerIdx int, stashlen int, stashtags []*big.Int, mod *big.Int) ([]share.Share, share.Share, *big.Int) {
	// Sample blinding factors
	prgLock.Lock()
	r1 := prg.Int(mod)
	prgLock.Unlock()
	// Reconstruct blinding factor with other evaluator
	var r2 *big.Int
	if dpfEvalIdx == 0 {
		network.SendParallel(otherEvalIdx, workerIdx, r1)
		network.RecvParallel(otherEvalIdx, workerIdx, &r2)
	} else {
		network.RecvParallel(otherEvalIdx, workerIdx, &r2)
		network.SendParallel(otherEvalIdx, workerIdx, r1)
	}
	r := new(big.Int).Add(r1, r2)
	r.Mod(r, mod)
	// Send share of blinded loc to generator
	blindedloc := new(big.Int).Add(loc, r1)
	blindedloc.Mod(blindedloc, mod)
	network.SendParallel(genIdx, workerIdx, blindedloc)

	// Receive DPF key (one tree with both the uint64 and Z_mod outputs)
	var dpfkey dpf.DPFkey
	network.RecvParallel(genIdx, workerIdx, &dpfkey)
	// DPF domain is the full tag width; must match GetStashContentsGen.
	logN := stashTagDomainBits(mod)
	done := make(chan bool)
	cores := runtime.NumCPU()
	stashres := make([]share.Share, uintsPerEntry*cores)
	stashresbig := make([]big.Int, cores)
	flagres := make([]share.Share, cores)
	flag := share.Share(0)
	// Evaluate DPF key and get share of stash at loc
	for i := 0; i < cores; i++ {
		go func(idx int) {
			startIdx := idx * stashlen / cores
			endIdx := (idx + 1) * stashlen / cores
			state := dpf.InitDPFState()
			offset := idx * uintsPerEntry
			if idx == cores-1 {
				endIdx = stashlen
			}
			// TODO: don't make new big int every time
			var maskedtag big.Int
			var tmpres big.Int
			stashresbig[idx].SetUint64(0)
			for j := startIdx; j < endIdx; j++ {
				maskedtag.Add(stashtags[j], r)
				maskedtag.Mod(&maskedtag, mod)
				dpfout := dpf.EvalPair(dpfEvalIdx, dpfkey, &maskedtag, logN, mod, state, &tmpres)
				for k := 0; k < uintsPerEntry; k++ {
					stashres[offset+k] += dpfout * stash[j*uintsPerEntry+k]
				}
				flagres[idx] += dpfout
				stashresbig[idx].Add(&stashresbig[idx], &tmpres)
				stashresbig[idx].Mod(&stashresbig[idx], mod)
			}
			done <- true
		}(i)
	}
	for i := 0; i < cores; i++ {
		<-done
	}

	flagbig := big.NewInt(0)
	finalres := make([]share.Share, uintsPerEntry)
	for i := 0; i < cores; i++ {
		for j := 0; j < uintsPerEntry; j++ {
			finalres[j] += stashres[i*uintsPerEntry+j]
		}
		flag += flagres[i]
		flagbig.Add(flagbig, &stashresbig[i])
		flagbig.Mod(flagbig, mod)
	}
	return finalres, flag, flagbig
}

func GetStashContentsGen(evalIdx1 int, evalIdx2 int, network *net.Network, workerIdx int, mod *big.Int) {
	// Get blindedloc shares
	var blindedloc1 *big.Int
	var blindedloc2 *big.Int
	network.RecvParallel(evalIdx1, workerIdx, &blindedloc1)
	network.RecvParallel(evalIdx2, workerIdx, &blindedloc2)
	blindedloc := new(big.Int).Add(blindedloc1, blindedloc2)
	blindedloc.Mod(blindedloc, mod)

	state := dpf.InitDPFState()
	logN := stashTagDomainBits(mod)
	key1, key2 := dpf.GenPair(blindedloc, logN, mod, state)
	network.SendParallel(evalIdx1, workerIdx, &key1)
	network.SendParallel(evalIdx2, workerIdx, &key2)
}

func sampleModulo(r *rand.PRGReader, n uint64) uint64 {
	div := uint64(math.MaxUint64) / n
	max := div * n
	for {
		r := r.Uint64()
		if r < max {
			return r % n
		}
	}
	panic("Should never get here")
}

// Output map of original addr -> shuffle addr
func GetPermutation(nEntries int, r *rand.PRGReader) []uint64 {
	shuffle := make([]uint64, nEntries)
	// Initialize: each element maps to itself
	for i := 0; i < nEntries; i++ {
		shuffle[i] = uint64(i)
	}

	//bigI := big.NewInt(int64(nEntries))
	//one := big.NewInt(1)

	// Fisher-Yates shuffle algorithm
	for i := nEntries - 1; i > 0; i-- {
		// Generate random index between 0 and i inclusive
		j := sampleModulo(r, uint64(i+1))
		//j := r.Int(bigI).Uint64()

		swp := shuffle[i]
		shuffle[i] = shuffle[j]
		shuffle[j] = swp

		//bigI.Sub(bigI, one)
	}

	return shuffle
}
