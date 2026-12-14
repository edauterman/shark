package oram

import (
	"encoding/binary"
	"fmt"
	"lightweb/filedb"
	"lightweb/mpc"
	"lightweb/net"
	"lightweb/rand"
	"lightweb/share"
	"lightweb/wrap"
	"sync"
	"unsafe"

	//"log"
	"math/big"
)

type Follower struct {
	dbShare             *filedb.FileDB
	prg                 *rand.PRGReader
	dbprg               *rand.PRGReader // only for follower 1
	addrMap             map[uint64]int
	kdbshare            *big.Int
	kstashshare         *big.Int
	network             *net.Network
	numentries          int
	entrylen            int
	uintsPerEntry       int
	maxstashlen         int
	stashRSSShare1      []share.Share
	stashRSSShare2      []share.Share
	stashtags           []*big.Int
	dummylocs           []*big.Int
	dummyStashTags      []*big.Int // shares of per-slot dummy stash tags, generated in Setup
	partyIdx            uint32     // 1 or 2
	otherFollowerIdx    uint32     // 1 or 2
	mulBigFollower      *mpc.MultiplyBigFollower
	mulBigSetupFollower *mpc.MultiplyBigFollower // sized for maxstashlen; used only in Setup
	mulFollower         *mpc.MultiplyFollower
	stashlen            int
	numShards           int
	shardNetwork        *net.Network
	prgZeroShare0       *rand.PRGReader
	prgZeroShare1       *rand.PRGReader
}

func NewFollower(partyIdx uint32, network *net.Network, shardNetwork *net.Network, numentries int, maxstashlen int, entrylen int, numShards int) *Follower {
	if partyIdx != 1 && partyIdx != 2 {
		panic("Bad follower partyIdx (must be 1 or 2)")
	}
	if entrylen%8 != 0 {
		panic("entrylen must be a multiple of 8")
	}
	f := new(Follower)
	f.prg = rand.RandomPRG()
	f.partyIdx = partyIdx
	f.numentries = numentries
	f.uintsPerEntry = entrylen / 8
	f.entrylen = entrylen
	f.maxstashlen = maxstashlen
	// test network for now
	f.network = network
	f.otherFollowerIdx = (1 - (partyIdx - 1)) + 1
	f.mulBigFollower = mpc.NewMultiplyBigFollower(network, 4, mpc.LegModulusGold, 1)
	f.mulBigSetupFollower = mpc.NewMultiplyBigFollower(network, maxstashlen, mpc.LegModulusGold, 1)
	f.mulFollower = mpc.NewMultiplyFollower(network, 2*f.uintsPerEntry, 1)
	f.stashRSSShare1 = make([]share.Share, maxstashlen*f.uintsPerEntry)
	f.stashRSSShare2 = make([]share.Share, maxstashlen*f.uintsPerEntry)
	f.stashlen = 0
	f.numShards = numShards
	f.shardNetwork = shardNetwork
	return f
}

func (f *Follower) Destroy() {
	if f.partyIdx == 2 && f.dbShare != nil {
		f.dbShare.Destroy()
	}
}

func (f *Follower) Setup() {
	if f.partyIdx == 2 && f.dbShare != nil {
		f.dbShare.Destroy()
	}

	paddedEntries := f.numentries + f.maxstashlen
	f.addrMap = make(map[uint64]int)
	dbShareFiles := f.recvStreamingFiles(paddedEntries, f.entrylen)
	if f.partyIdx == 2 {
		f.dbShare = filedb.Open(dbShareFiles, paddedEntries, f.entrylen)
	}

	// Get setup data from leader
	var msg SetupMsg
	f.network.Recv(0, &msg)

	// Load key shares
	f.kdbshare = msg.Kdbshare
	f.kstashshare = mpc.LegPRFGoldKeyGen(f.prg)

	f.prgZeroShare0 = rand.RandomPRG()
	var key rand.PRGKey
	if f.partyIdx == 1 {
		f.network.Send(2, f.prgZeroShare0.Key)
		f.network.Recv(0, &key)
		f.prgZeroShare1 = rand.NewPRG(&key)
	} else {
		f.network.Send(0, f.prgZeroShare0.Key)
		f.network.Recv(1, &key)
		f.prgZeroShare1 = rand.NewPRG(&key)
	}

	// Load dummy tags
	f.dummylocs = msg.DummyLocs

	// Initialize empty stash
	f.stashtags = make([]*big.Int, 0)
	f.stashlen = 0

	// Generate shares of one dummy stash tag per stash slot: PRF(0, r) = r^g,
	// where r = r1 + r2 and each follower samples its share privately. This
	// matches the distribution of real stash tags PRF(kstash, x), and no single
	// party knows a dummy tag before it is revealed.
	zeroKeys := make([]*big.Int, f.maxstashlen)
	rShares := make([]*big.Int, f.maxstashlen)
	for i := range rShares {
		zeroKeys[i] = big.NewInt(0)
		rShares[i] = f.prg.Int(mpc.LegModulusGold)
	}
	batchFn := mpc.LegPRFGoldFollower1Batch
	if f.partyIdx == 2 {
		batchFn = mpc.LegPRFGoldFollower2Batch
	}
	f.dummyStashTags = batchFn(f.mulBigSetupFollower, f.network, zeroKeys, rShares)
}

func (f *Follower) recvStreamingFiles(totalEntries int, entrylen int) []string {
	filenames := []string{}

	if f.partyIdx == 2 {
		filenames = filedb.CreateTmp(totalEntries, entrylen)
	}

	blockSize := PROCESS_BLOCK_SIZE
	if totalEntries < blockSize {
		blockSize = totalEntries
	}

	numWorkers := MAX_TOTAL_WORKERS

	var addrMapLock sync.Mutex
	done := make(chan bool)

	var fdb *filedb.FileDB
	if f.partyIdx == 2 {
		fdb = filedb.Open(filenames, totalEntries, entrylen)
		defer fdb.Close()
	}

	for i := 0; i < numWorkers; i++ {
		// Do all network operations
		go func(workerIdx int) {
			databuf := make([]byte, blockSize*entrylen)
			tagbuf := make([]byte, blockSize*8)
			for {
				var jobOffsetRecv int64
				f.network.RecvIntParallel(0, workerIdx, &jobOffsetRecv)
				if jobOffsetRecv == FINISH_MSG {
					// Done sending data to this worker
					done <- true
					return
				}
				if jobOffsetRecv < 0 {
					panic(fmt.Sprintf("jobOffsetRecv < 0: %d", jobOffsetRecv))
				}
				jobOffset := int(jobOffsetRecv)
				currBlockSize := blockSize
				if jobOffset+blockSize > totalEntries {
					currBlockSize = totalEntries - jobOffset
				}
				if currBlockSize <= 0 {
					panic(fmt.Sprintf("currBlockSize <= 0: %d, jobOffset: %d, totalEntries: %d, blockSize: %d", currBlockSize, jobOffset, totalEntries, blockSize))
				}
				if f.partyIdx == 2 {
					f.network.RecvBytesParallel(0, workerIdx, databuf[0:currBlockSize*entrylen])
				}
				f.network.RecvBytesParallel(0, workerIdx, tagbuf[0:currBlockSize*8])
				if f.partyIdx == 2 {
					fdb.Put(jobOffset, databuf[0:currBlockSize*entrylen])
				}
				for j := 0; j < currBlockSize; j++ {
					addr := binary.LittleEndian.Uint64(tagbuf[j*8 : (j+1)*8])
					addrMapLock.Lock()
					f.addrMap[addr] = jobOffset + j
					addrMapLock.Unlock()
				}
			}
		}(i)
	}

	for i := 0; i < numWorkers; i++ {
		<-done
	}

	if f.partyIdx == 1 {
		var key rand.PRGKey
		f.network.Recv(0, &key)
		f.dbprg = rand.NewPRG(&key)
		return filenames
	}

	// Only return file name if follower 2
	return filenames

}

func (f *Follower) PadEntries(numentries int) {
	if numentries <= f.numentries {
		panic("Bad padding size")
	}
	f.numentries = numentries
	if f.partyIdx == 2 {
		f.dbShare.Extend(numentries)
	}
}

func (f *Follower) reconstruct(x1 share.Share) share.Share {
	var x2 share.Share
	if f.partyIdx == 1 {
		f.network.Send(2, x1)
		f.network.Recv(2, &x2)
	} else {
		f.network.Recv(1, &x2)
		f.network.Send(1, x1)
	}
	return x1 + x2
}

func (f *Follower) reconstructBig(x1 *big.Int) *big.Int {
	var x2 *big.Int
	if f.partyIdx == 1 {
		f.network.Send(2, x1)
		f.network.Recv(2, &x2)
	} else {
		f.network.Recv(1, &x2)
		f.network.Send(1, x1)
	}
	res := new(big.Int)
	res.Add(x1, x2)
	res.Mod(res, mpc.LegModulusGold)
	return res
}

func (f *Follower) getZeroShare() share.Share {
	share0 := share.Share(f.prgZeroShare0.Uint64())
	share1 := share.Share(f.prgZeroShare1.Uint64())
	return share1 - share0
}

// getFollowerZeroShare returns this follower's share of a fresh 2-of-2 sharing
// of 0 between the two followers. It draws from the PRG keyed with the key that
// follower 1 sends follower 2 in Setup (follower 1's prgZeroShare0 = follower
// 2's prgZeroShare1), which the leader never sees. Both followers must call it
// at the same point in the protocol so the streams stay in sync.
func (f *Follower) getFollowerZeroShare() share.Share {
	if f.partyIdx == 1 {
		return share.Share(f.prgZeroShare0.Uint64())
	}
	return -share.Share(f.prgZeroShare1.Uint64())
}

func (f *Follower) getZeroShareBig(mod *big.Int) *big.Int {
	share0 := f.prgZeroShare0.Int(mod)
	share1 := f.prgZeroShare1.Int(mod)
	res := new(big.Int).Sub(share1, share0)
	res.Mod(res, mod)
	return res
}

func (f *Follower) convertToRSS(x []share.Share) ([]share.Share, []share.Share) {
	maskedShares := make([]share.Share, len(x))
	for i := 0; i < len(x); i++ {
		//maskedShares[i] = x[i]
		maskedShares[i] = x[i] + f.getZeroShare()
	}
	recvShares := make([]share.Share, len(x))
	if f.partyIdx == 1 {
		f.network.Recv(0, &recvShares)
		f.network.Send(2, maskedShares)
	} else {
		f.network.Recv(1, &recvShares)
		f.network.Send(0, maskedShares)
	}
	return maskedShares, recvShares
}

func (f *Follower) convertToRSSBig(x []*big.Int, mod *big.Int) ([]*big.Int, []*big.Int) {
	maskedShares := make([]*big.Int, len(x))
	for i := 0; i < len(x); i++ {
		maskedShares[i] = new(big.Int).Add(x[i], f.getZeroShareBig(mod))
		maskedShares[i].Mod(maskedShares[i], mod)
		//maskedShares[i] = x[i]
	}
	recvShares := make([]*big.Int, len(x))
	if f.partyIdx == 1 {
		f.network.Recv(0, &recvShares)
		f.network.Send(2, maskedShares)
	} else {
		f.network.Recv(1, &recvShares)
		f.network.Send(0, maskedShares)
	}
	return maskedShares, recvShares
}

func (f *Follower) ReadFromDB(addr int, value []byte) {
	if f.partyIdx == 1 {
		f.dbprg.BytesAt(value, uint64(addr*f.entrylen))
	} else {
		f.dbShare.Get(addr, value)
	}
}

// Input: share of query address
// Output: share of DB contents at that address
func (f *Follower) Query() {
	//ct := make([]byte, 105) // size of wrapped share of query
	//start := time.Now()
	var ct []byte
	f.network.Recv(0, &ct)

	var query big.Int
	wrap.Decrypt(&query, ct, 0, int(f.partyIdx))

	//t0 := time.Since(start)

	// Compute shares of stashloc = PRF(kstash, query) and dbloc = PRF(kdb, query)
	// together in one batched evaluation (saves the rounds of a second PRF).
	prfBatch := mpc.LegPRFGoldFollower1Batch
	if f.partyIdx == 2 {
		prfBatch = mpc.LegPRFGoldFollower2Batch
	}
	prfOut := prfBatch(f.mulBigFollower, f.network,
		[]*big.Int{f.kstashshare, f.kdbshare}, []*big.Int{&query, &query})
	stashtag, dbloc := prfOut[0], prfOut[1]

	stashtag1_arr, stashtag2_arr := f.convertToRSSBig([]*big.Int{stashtag}, mpc.LegModulusGold)
	stashtag1 := stashtag1_arr[0]
	stashtag2 := stashtag2_arr[0]

	flag := share.Share(0)
	flagbig := big.NewInt(0)
	stashres := make([]share.Share, f.uintsPerEntry)
	done := make(chan bool)
	var stashres1 []share.Share
	var stashres2 []share.Share
	var prgLock sync.Mutex

	sum := new(big.Int).Add(stashtag1, stashtag2)
	sum.Mod(sum, mpc.LegModulusGold)

	go func() {
		// Generator -> leader
		// Evaluator 1 -> follower 1
		// Evaluator 2 -> follower 2
		// (evaluator i uses locsharei, stashRSSShare i and is dpfEvalIdx i-1)
		switch f.partyIdx {
		case 1:
			stashres1, flag, flagbig = GetStashContentsEval(f.prg, &prgLock, 0, 2, 0, f.network, f.stashRSSShare1, f.uintsPerEntry, sum, 0, f.stashlen, f.stashtags, mpc.LegModulusGold)
		case 2:
			stashres1, flag, flagbig = GetStashContentsEval(f.prg, &prgLock, 0, 1, 1, f.network, f.stashRSSShare2, f.uintsPerEntry, stashtag1, 0, f.stashlen, f.stashtags, mpc.LegModulusGold)
		}
		done <- true
	}()

	go func() {
		// Generator -> follower 1
		// Evaluator 1 -> follower 2
		// Evaluator 2 -> leader
		switch f.partyIdx {
		case 1:
			GetStashContentsGen(2, 0, f.network, 1, mpc.LegModulusGold)
		case 2:
			stashres2, _, _ = GetStashContentsEval(f.prg, &prgLock, 1, 0, 0, f.network, f.stashRSSShare1, f.uintsPerEntry, sum, 1, f.stashlen, f.stashtags, mpc.LegModulusGold)
		}
		done <- true
	}()

	go func() {
		// Generator -> follower 2
		// Evaluator 1 -> leader
		// Evaluator 2 -> follower 1
		switch f.partyIdx {
		case 1:
			stashres2, _, _ = GetStashContentsEval(f.prg, &prgLock, 2, 0, 1, f.network, f.stashRSSShare2, f.uintsPerEntry, sum, 2, f.stashlen, f.stashtags, mpc.LegModulusGold)
		case 2:
			GetStashContentsGen(0, 1, f.network, 2, mpc.LegModulusGold)
		}
		done <- true
	}()

	for i := 0; i < 3; i++ {
		<-done
	}
	//t4 := time.Since(start)
	// Get shares from leader
	var stashres3 []share.Share
	f.network.Recv(0, &stashres3)

	// Assemble shares to get 1oo2 shares of stash contents, shared with other follower
	for i := 0; i < f.uintsPerEntry; i++ {
		stashres[i] += stashres1[i] + stashres2[i] + stashres3[i]
	}

	//t5 := time.Since(start)
	// Compute queryloc = (flag * dummyloc) + ((1 - flag) * dbloc)
	var dummyloc *big.Int
	// 1 - flag
	oneMinusFlagBig := new(big.Int).Sub(big.NewInt(1), flagbig)
	oneMinusFlagBig.Mod(oneMinusFlagBig, mpc.LegModulusGold)
	// - flag
	negFlagBig := new(big.Int).Sub(mpc.LegModulusGold, flagbig)
	dummyTagShare := f.dummyStashTags[len(f.stashtags)]
	var dummyStashTag *big.Int

	switch f.partyIdx {
	case 1:
		argsLeft := []*big.Int{dbloc, f.dummylocs[len(f.stashtags)], dummyTagShare, stashtag}
		argsRight := []*big.Int{oneMinusFlagBig, flagbig, flagbig, oneMinusFlagBig}
		out := f.mulBigFollower.Multiply1(argsLeft, argsRight)
		dbloc, dummyloc, dummyStashTag, stashtag = out[0], out[1], out[2], out[3]
	case 2:
		argsLeft := []*big.Int{dbloc, f.dummylocs[len(f.stashtags)], dummyTagShare, stashtag}
		argsRight := []*big.Int{negFlagBig, flagbig, flagbig, negFlagBig}
		out := f.mulBigFollower.Multiply2(argsLeft, argsRight)
		dbloc, dummyloc, dummyStashTag, stashtag = out[0], out[1], out[2], out[3]
	}
	queryloc1 := new(big.Int).Add(dummyloc, dbloc)
	queryloc1.Mod(queryloc1, mpc.LegModulusGold)
	queryloc := f.reconstructBig(queryloc1)
	//t6 := time.Since(start)

	// Look up data at queryloc
	hashedqueryloc := share.HashToShare(queryloc, mpc.LegModulusGold)
	queryaddr, exists := f.addrMap[hashedqueryloc]
	if !exists {
		panic("hashed query location not found in addrMap")
	}
	value := make([]byte, f.entrylen)
	f.ReadFromDB(queryaddr, value)
	dbres := unsafe.Slice((*share.Share)(unsafe.Pointer(&value[0])), len(value)/8)
	//t7 := time.Since(start)
	// If item was already in stash, just put a dummy tag in the stash
	stashtag.Add(stashtag, dummyStashTag)
	stashtag.Mod(stashtag, mpc.LegModulusGold)

	// Update stash
	reconstructedstashtag := f.reconstructBig(stashtag)
	f.stashtags = append(f.stashtags, reconstructedstashtag)
	// Send reconstructed stash tag to leader
	if f.partyIdx == 1 {
		f.network.Send(0, reconstructedstashtag)
	}

	//t8 := time.Since(start)
	dbrss1, dbrss2 := f.convertToRSS(dbres)

	copy(f.stashRSSShare1[f.stashlen*f.uintsPerEntry:], dbrss1)
	copy(f.stashRSSShare2[f.stashlen*f.uintsPerEntry:], dbrss2)
	f.stashlen += 1
	if f.stashlen == f.maxstashlen {
		// Run setup again if stash is full
		//log.Println("Stash is full, running setup again")
		f.Setup()
	}

	// Select which item to send back
	// queryres = (flag * stashres) + ((1 - flag) * dbres)
	queryres := make([]share.Share, f.uintsPerEntry)

	argsLeft := make([]share.Share, 2*f.uintsPerEntry)
	argsRight := make([]share.Share, 2*f.uintsPerEntry)

	//t9 := time.Since(start)
	for i := 0; i < f.uintsPerEntry; i++ {
		argsLeft[i] = stashres[i]
		argsRight[i] = flag

		argsLeft[f.uintsPerEntry+i] = dbres[i]

		switch f.partyIdx {
		case 1:
			argsRight[f.uintsPerEntry+i] = 1 - flag
		case 2:
			argsRight[f.uintsPerEntry+i] = -flag
		}
	}

	mulFn := f.mulFollower.Multiply1
	if f.partyIdx == 2 {
		mulFn = f.mulFollower.Multiply2
	}

	//t10 := time.Since(start)
	mulres := mulFn(argsLeft, argsRight)
	//t11 := time.Since(start)
	for i := 0; i < f.uintsPerEntry; i++ {
		queryres[i] += (mulres[i] + mulres[i+f.uintsPerEntry])
	}

	// Rerandomize the output shares with a fresh sharing of 0 before sending
	// them to the client, so the client's view is just a uniformly random
	// sharing of the result.
	for i := 0; i < f.uintsPerEntry; i++ {
		queryres[i] += f.getFollowerZeroShare()
	}
	//t12 := time.Since(start)
	//log.Printf("Follower %d finished query\n", f.partyIdx)
	// For debugging ONLY -- check that queries actually hit the stash!
	// log.Printf("hit stash (flag) = %d\n", f.reconstructShare(flag))

	reply := wrap.Encrypt(queryres, int(f.partyIdx), 0)
	f.network.Send(0, reply)
	//t13 := time.Since(start)

	//fmt.Printf("Time breakdown: t0=%v, t1=%v, t2=%v, t3=%v, t4=%v, t5=%v, t6=%v, t7=%v, t8=%v, t9=%v, t10=%v, t11=%v, t12=%v, t13=%v\n", t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13)
}

func (f *Follower) FillStash(fillSize int) {
	if fillSize > f.maxstashlen {
		panic("fillSize > maxstashlen")
	}
	f.stashtags = append(f.stashtags, fillStashTags(fillSize)...)

	var prg1, prg2 *rand.PRGReader
	if f.partyIdx == 1 {
		prg1 = rand.NewPRG(&rsskey1)
		prg2 = rand.NewPRG(&rsskey3)
	} else {
		prg1 = rand.NewPRG(&rsskey2)
		prg2 = rand.NewPRG(&rsskey1)
	}
	buf1 := make([]byte, f.entrylen*fillSize)
	buf2 := make([]byte, f.entrylen*fillSize)
	prg1.Bytes(buf1)
	prg2.Bytes(buf2)

	for i := 0; i < fillSize; i++ {
		for j := 0; j < f.uintsPerEntry; j++ {
			val1 := binary.LittleEndian.Uint64(buf1[i*f.entrylen+j*8 : (i+1)*f.entrylen])
			val2 := binary.LittleEndian.Uint64(buf2[i*f.entrylen+j*8 : (i+1)*f.entrylen])
			f.stashRSSShare1[f.stashlen*f.uintsPerEntry+j] = share.Share(val1)
			f.stashRSSShare2[f.stashlen*f.uintsPerEntry+j] = share.Share(val2)
		}
		f.stashlen += 1
	}
}
