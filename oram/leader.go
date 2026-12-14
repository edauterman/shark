package oram

import (
	"encoding/binary"
	"fmt"
	"lightweb/filedb"
	"lightweb/mpc"
	"lightweb/net"
	"lightweb/rand"
	"lightweb/share"
	"log"
	"sync"

	"math/big"
)

type Leader struct {
	dbFiles        []string
	startAddr      int      // starting int address, record i is at startAddr + i
	kDB            *big.Int // PRF key, LEGPRF_
	network        *net.Network
	prg            *rand.PRGReader
	prgs           []*rand.PRGReader
	numentries     int
	entryLen       int
	uintsPerEntry  int // number of uint64s in entry
	stashlen       int
	maxstashlen    int
	stashtags      []*big.Int
	stashRSSShare1 []share.Share
	stashRSSShare2 []share.Share
	mulBigLeader   *mpc.MultiplyBigLeader
	// Sized for maxstashlen; used only to generate dummy stash tags in Setup
	mulBigSetupLeader *mpc.MultiplyBigLeader
	mulLeader         *mpc.MultiplyLeader
	numShards         int
	shardNetwork      *net.Network
	prgZeroShare0     *rand.PRGReader
	prgZeroShare1     *rand.PRGReader
}

func NewLeader(dbFiles []string, startAddr int, network *net.Network, shardNetwork *net.Network, numentries int, maxstashlen int, entrylen int, numShards int) *Leader {
	// Note: We measure entrylen in bytes, not number of 64s
	if entrylen%8 != 0 {
		panic("entrylen must be a multiple of 8")
	}
	if numShards > 0 && numentries%numShards != 0 {
		panic("numentries must be a multiple of numShards")
	}

	l := new(Leader)
	l.prg = rand.RandomPRG()
	l.prgs = make([]*rand.PRGReader, MAX_TOTAL_WORKERS)
	for i := 0; i < MAX_TOTAL_WORKERS; i++ {
		l.prgs[i] = rand.RandomPRG()
	}
	l.entryLen = entrylen
	l.startAddr = startAddr
	l.numentries = numentries
	l.uintsPerEntry = entrylen / 8
	l.maxstashlen = maxstashlen
	l.numShards = numShards
	l.network = network
	l.shardNetwork = shardNetwork
	l.mulBigLeader = mpc.NewMultiplyBigLeader(network, l.prgs, 4, mpc.LegModulusGold, 1)
	l.mulBigSetupLeader = mpc.NewMultiplyBigLeader(network, l.prgs, maxstashlen, mpc.LegModulusGold, 1)
	l.mulLeader = mpc.NewMultiplyLeader(network, l.prgs, 2*l.uintsPerEntry, 1)
	l.dbFiles = dbFiles
	l.stashRSSShare1 = make([]share.Share, l.maxstashlen*l.uintsPerEntry)
	l.stashRSSShare2 = make([]share.Share, l.maxstashlen*l.uintsPerEntry)
	return l
}

func (l *Leader) sharePermuteStream(shuffle []uint64, dummylocs [][]*big.Int) {
	totalRows := l.numentries + l.maxstashlen

	prgkey := rand.RandomPRGKey()

	// For entrylen 65536, generate 1GB randomness at a time to avoid running out of memory
	//blockSize := 1 << 14
	// Chunks to process at a time
	blockSize := PROCESS_BLOCK_SIZE
	if totalRows < blockSize {
		blockSize = totalRows
	}

	numWorkers := MAX_TOTAL_WORKERS
	jobs := make(chan Job, totalRows/blockSize+1)

	done := make(chan bool)

	for i := 0; i < totalRows; i += blockSize {
		currBlockSize := blockSize
		if i+blockSize > totalRows {
			currBlockSize = totalRows - i
		}
		jobs <- Job{offset: i, length: currBlockSize}
	}
	db := filedb.Open(l.dbFiles, l.numentries, l.entryLen)
	defer db.Close()

	for i := 0; i < numWorkers; i++ {
		// Do all disk operations
		go func(workerIdx int) {
			data := make([]byte, blockSize*l.entryLen)
			allocSize := l.entryLen
			if allocSize < 4096 || allocSize%4096 != 0 {
				allocSize = 4096
			}
			readBuf := filedb.Alloc(allocSize)
			hashedtagbytes := make([]byte, blockSize*8)
			shares1 := make([]byte, blockSize*l.entryLen)
			shares0 := make([]byte, blockSize*l.entryLen)
			dbprg := rand.NewPRG(prgkey)
			numJobsProcessed := 0
			for {
				var job Job
				select {
				case job = <-jobs:
				default:
					finish := FINISH_MSG
					l.network.SendIntParallel(1, workerIdx, finish)
					l.network.SendIntParallel(2, workerIdx, finish)
					done <- true
					return
				}

				for j := 0; j < job.length; j++ {
					idx := job.offset + j
					shuffledIdx := shuffle[idx]
					if shuffledIdx < uint64(l.numentries) {
						if shuffledIdx >= uint64(totalRows) {
							panic("shuffledIdx >= totalRows")
						}
						db.GetDirect(int(shuffledIdx), data[j*l.entryLen:(j+1)*l.entryLen], readBuf)
						//copy(data[j*l.entryLen:(j+1)*l.entryLen], readBuf)
						//db.Get(int(shuffledIdx), data[j*l.entryLen:(j+1)*l.entryLen])
					} else {
						for k := 0; k < l.entryLen; k++ {
							data[j*l.entryLen+k] = 0
						}
					}
				}
				if job.length*l.entryLen > blockSize*l.entryLen {
					panic("Bad job length -- " + fmt.Sprintf("job.length %d, blockSize %d, job.offset %d, job.length*l.entryLen %d, blockSize*l.entryLen %d", job.length, blockSize, job.offset, job.length*l.entryLen, blockSize*l.entryLen))
				}
				dbprg.BytesAt(shares0[0:job.length*l.entryLen], uint64(job.offset*l.entryLen))
				share.BytesWithRandomness(data[0:job.length*l.entryLen], shares0[0:job.length*l.entryLen], shares1[0:job.length*l.entryLen])
				for j := 0; j < job.length; j++ {
					// Get address
					idx := job.offset + j
					var addr *big.Int
					shuffledIdx := int(shuffle[idx])
					if shuffledIdx < l.numentries {
						addr = big.NewInt(int64(l.startAddr + shuffledIdx))
					} else {
						addr = big.NewInt(int64(l.startAddr + l.numentries + shuffledIdx))
					}
					// Legendre PRF
					tag := mpc.LegPRFGoldPlaintext(l.kDB, addr)
					// TODO individual mpc.LegModulusGold for each thread?? needed for thread safety?
					hashedtag := share.HashToShare(tag, mpc.LegModulusGold)
					binary.LittleEndian.PutUint64(hashedtagbytes[j*8:(j+1)*8], hashedtag)
					//share.BytesWithRandomness(data[job.buflocation*blockSize+j*l.entryLen:job.buflocation*blockSize+(j+1)*l.entryLen], shares0[job.buflocation*blockSize+j*l.entryLen:job.buflocation*blockSize+(j+1)*l.entryLen], shares1[job.buflocation*blockSize+j*l.entryLen:job.buflocation*blockSize+(j+1)*l.entryLen])
					//share.BytesWithRandomness(data[job.buflocation*blockSize+j*l.entryLen:job.buflocation*blockSize+(j+1)*l.entryLen], shares0[job.buflocation*blockSize+j*l.entryLen:job.buflocation*blockSize+(j+1)*l.entryLen], shares1[job.buflocation*blockSize+j*l.entryLen:job.buflocation*blockSize+(j+1)*l.entryLen])

					if shuffledIdx >= l.numentries {
						dummyidx := shuffledIdx - l.numentries
						dummylocs[0][dummyidx], dummylocs[1][dummyidx] = share.Big(l.prgs[workerIdx], tag, mpc.LegModulusGold)
					}
				}
				l.network.SendIntParallel(1, workerIdx, int64(job.offset))
				l.network.SendIntParallel(2, workerIdx, int64(job.offset))
				l.network.SendBytesParallel(2, workerIdx, shares1[0:job.length*l.entryLen])
				l.network.SendBytesParallel(1, workerIdx, hashedtagbytes[0:job.length*8])
				l.network.SendBytesParallel(2, workerIdx, hashedtagbytes[0:job.length*8])
				numJobsProcessed++
				if numJobsProcessed%1000 == 0 {
					//log.Printf("Processed %d jobs in worker %d (share of 1-2 TB)", numJobsProcessed, workerIdx)
				}
			}
		}(i)
	}

	for i := 0; i < numWorkers; i++ {
		<-done
	}

	l.network.Send(1, prgkey)

}

func (l *Leader) Setup() {
	// Sample legendre PRF keys kstash and kDB
	l.kDB = mpc.LegPRFGoldKeyGen(l.prg)

	shuffleSeed := rand.RandomPRGKey()
	getPRG := func() *rand.PRGReader {
		return rand.NewPRG(shuffleSeed)
	}

	log.Println("starting shuffle")
	shuffle := GetPermutation(l.numentries+l.maxstashlen, getPRG())
	log.Println("shuffle done")

	dummylocs := make([][]*big.Int, 2)
	dummylocs[0] = make([]*big.Int, l.maxstashlen)
	dummylocs[1] = make([]*big.Int, l.maxstashlen)

	// Split DB contents into shares
	l.sharePermuteStream(shuffle, dummylocs)

	// Generate shares of kstash and kDB
	kDBParty1, kDBParty2 := share.Big(l.prg, l.kDB, mpc.LegModulusGold)

	// Set stash len to 0
	// Initialize empty stash
	l.stashtags = make([]*big.Int, 0)
	l.stashlen = 0

	// Send shares of keys, shares of shuffled DB contents, and shuffled tags to followers
	setupMsg1 := SetupMsg{
		Kdbshare:  kDBParty1,
		DummyLocs: dummylocs[0],
	}
	setupMsg2 := SetupMsg{
		Kdbshare:  kDBParty2,
		DummyLocs: dummylocs[1],
	}
	l.network.Send(1, setupMsg1)

	l.network.Send(2, setupMsg2)

	l.prgZeroShare0 = rand.NewPRG(rand.RandomPRGKey())
	var key rand.PRGKey
	l.network.Recv(2, &key)
	l.prgZeroShare1 = rand.NewPRG(&key)
	l.network.Send(1, l.prgZeroShare0.Key)

	// Help followers generate shares of one dummy stash tag per stash slot.
	// Each dummy tag is PRF(0, r) = r^g for an r that is jointly random and
	// unknown to any single party, so it is distributed like a real stash tag
	// (uniform over the order-2^128 subgroup) and the leader never learns it.
	mpc.LegPRFGoldLeaderBatch(l.mulBigSetupLeader, l.network, l.prg, l.maxstashlen)
}

// Should only be called after Setup
func (l *Leader) PadEntries(numentries int) {
	if numentries <= l.numentries {
		panic("Bad padding size")
	}
	l.numentries = numentries
	db := filedb.Open(l.dbFiles, l.numentries, l.entryLen)
	defer db.Close()
	db.Extend(numentries)
}

func (l *Leader) getZeroShare() share.Share {
	share0 := share.Share(l.prgZeroShare0.Uint64())
	share1 := share.Share(l.prgZeroShare1.Uint64())
	return share1 - share0
}

func (l *Leader) getZeroShareBig(mod *big.Int) *big.Int {
	share0 := l.prgZeroShare0.Int(mod)
	share1 := l.prgZeroShare1.Int(mod)
	res := new(big.Int).Sub(share1, share0)
	res.Mod(res, mod)
	return res
}

func (l *Leader) convertToRSS(length int) ([]share.Share, []share.Share) {

	maskedShares := make([]share.Share, length)
	for i := 0; i < length; i++ {
		// Must add the leader's zero share so the three masks cancel
		maskedShares[i] = l.getZeroShare()
	}
	recvShares := make([]share.Share, length)
	l.network.Send(1, maskedShares)
	l.network.Recv(2, &recvShares)
	return maskedShares, recvShares
}

func (l *Leader) convertToRSSBig(length int, mod *big.Int) ([]*big.Int, []*big.Int) {
	maskedShares := make([]*big.Int, length)
	for i := 0; i < length; i++ {
		// Must add the leader's zero share so the three masks cancel
		maskedShares[i] = l.getZeroShareBig(mod)
	}
	recvShares := make([]*big.Int, length)
	l.network.Send(1, maskedShares)
	l.network.Recv(2, &recvShares)
	return maskedShares, recvShares
}

// Leader does not get share of query or send share of output, but helps
// the followers run the query
func (l *Leader) Query(addrShare0 []byte, addrShare1 []byte) (dataShare0 []byte, dataShare1 []byte) {
	l.network.Send(1, addrShare0)
	l.network.Send(2, addrShare1)

	// Help execute PRF(kstash, query) and PRF(kdb, query) in one batch
	mpc.LegPRFGoldLeaderBatch(l.mulBigLeader, l.network, l.prg, 2)

	stashtag1_arr, stashtag2_arr := l.convertToRSSBig(1, mpc.LegModulusGold)
	stashtag1 := stashtag1_arr[0]
	stashtag2 := stashtag2_arr[0]

	var stashres1 []share.Share
	var stashres2 []share.Share
	var prgLock sync.Mutex

	done := make(chan bool)
	go func() {
		// Generator -> leader
		GetStashContentsGen(1, 2, l.network, 0, mpc.LegModulusGold)
		done <- true
	}()

	go func() {
		// Evaluator 2 -> leader
		stashres2, _, _ = GetStashContentsEval(l.prg, &prgLock, 1, 2, 1, l.network, l.stashRSSShare2, l.uintsPerEntry, stashtag1, 1, l.stashlen, l.stashtags, mpc.LegModulusGold)
		done <- true
	}()

	go func() {
		// Evaluator 1 -> leader
		stashres1, _, _ = GetStashContentsEval(l.prg, &prgLock, 2, 1, 0, l.network, l.stashRSSShare1, l.uintsPerEntry, stashtag2, 2, l.stashlen, l.stashtags, mpc.LegModulusGold)
		done <- true
	}()

	for i := 0; i < 3; i++ {
		<-done
	}

	// Blind shares before sending back to followers to make 1oo2 shares
	for i := 0; i < l.uintsPerEntry; i++ {
		r := share.Share(l.prg.Uint64())
		stashres1[i] = stashres1[i] + r
		stashres2[i] = stashres2[i] - r
	}
	l.network.Send(1, &stashres1)
	l.network.Send(2, &stashres2)

	// Help execute two multiplications for computing queryloc
	l.mulBigLeader.Multiply(4)

	// Get stash tag
	var stashtag *big.Int
	l.network.Recv(1, &stashtag)
	l.stashtags = append(l.stashtags, stashtag)

	// Get RSS shares of value read from DB and add to stash
	dbrss1, dbrss2 := l.convertToRSS(l.uintsPerEntry)
	copy(l.stashRSSShare1[l.stashlen*l.uintsPerEntry:], dbrss1)
	copy(l.stashRSSShare2[l.stashlen*l.uintsPerEntry:], dbrss2)

	// Update stash data
	l.stashlen += 1
	if l.stashlen == l.maxstashlen {
		// Run setup if stash is full
		l.Setup()
	}

	// Help execute 2 * entrylen multiplications for selecting result
	l.mulLeader.Multiply(2 * l.uintsPerEntry)

	//log.Println("Leader finished query")

	var reply0 []byte
	var reply1 []byte
	l.network.Recv(1, &reply0)
	l.network.Recv(2, &reply1)

	return reply0, reply1
}

func (l *Leader) FillStash(fillSize int) {
	if l.stashlen+fillSize > l.maxstashlen {
		panic("stashlen + fillSize > maxstashlen")
	}

	l.stashtags = append(l.stashtags, fillStashTags(fillSize)...)

	prg1 := rand.NewPRG(&rsskey3)
	prg2 := rand.NewPRG(&rsskey2)
	buf1 := make([]byte, l.entryLen*fillSize)
	buf2 := make([]byte, l.entryLen*fillSize)
	prg1.Bytes(buf1)
	prg2.Bytes(buf2)
	for i := 0; i < fillSize; i++ {
		for j := 0; j < l.uintsPerEntry; j++ {
			val1 := binary.LittleEndian.Uint64(buf1[i*l.entryLen+j*8 : (i+1)*l.entryLen])
			val2 := binary.LittleEndian.Uint64(buf2[i*l.entryLen+j*8 : (i+1)*l.entryLen])
			l.stashRSSShare1[l.stashlen*l.uintsPerEntry+j] = share.Share(val1)
			l.stashRSSShare2[l.stashlen*l.uintsPerEntry+j] = share.Share(val2)
		}
		l.stashlen += 1
	}
}
