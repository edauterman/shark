package share

import (
	"encoding/binary"
	"lightweb/rand"
	"unsafe"
)

const ShareSize = 8 // Bytelen of each share element
type Share = uint64

var MinusOne Share = (0xFFFFFFFFFFFFFFFF)

func Uint64(prg *rand.PRGReader, val Share) []Share {
	r := prg.Uint64()
	return []Share{r, val - r}
}

// TODO: Do this using PRG in more clever way
func Uint64Random(prg *rand.PRGReader) []Share {
	return []Share{prg.Uint64(), prg.Uint64()}
}

// Secret shares a byte array into share.Shares,
// but returns the result as a byte array.
// func Bytes(val []byte, share0 []byte, share1 []byte) [][]byte {
func Bytes(prg *rand.PRGReader, val []byte, share0 []byte, share1 []byte) {
	// TODO: Make this go faster
	if len(val)%8 != 0 {
		panic("Input array len must be divisible by 8")
	}

	count := len(val) / 8
	prg.Bytes(share0)
	s0 := unsafe.Slice((*uint64)(unsafe.Pointer(&share0[0])), len(share0)/8)
	s1 := unsafe.Slice((*uint64)(unsafe.Pointer(&share1[0])), len(share1)/8)
	data := unsafe.Slice((*uint64)(unsafe.Pointer(&val[0])), len(val)/8)
	for i := 0; i < count; i++ {
		s1[i] = data[i] - s0[i]
	}
}

// share0 already filled with random bytes
func BytesWithRandomness(val []byte, share0 []byte, share1 []byte) {
	//count := len(val) / 4
	if len(val)%8 != 0 {
		panic("array should be multiple of 8")
	}
	s0 := (*uint64)(unsafe.Pointer(&share0[0]))
	s1 := (*uint64)(unsafe.Pointer(&share1[0]))
	data := (*uint64)(unsafe.Pointer(&val[0]))

	subtractUint64(data, s0, s1, len(val)/8)
}

func Reconstruct(shares [][]Share) []byte {
	if len(shares) != 2 {
		panic("Expected 2 shares")
	}
	if len(shares[0]) != len(shares[1]) {
		panic("Share arrays must be same length")
	}

	result := make([]byte, len(shares[0])*ShareSize)
	for i := 0; i < len(shares[0]); i++ {
		val := shares[0][i] + shares[1][i]
		binary.LittleEndian.PutUint64(result[i*ShareSize:], val)
	}
	return result
}
