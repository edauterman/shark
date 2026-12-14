package prf

import (
	"crypto/aes"
	"crypto/rand"
	"encoding/binary"
	"io"

	"lightweb/aesctrat"
)

type PRFKey [aes.BlockSize]byte

type PRF struct {
	Key    PRFKey
	ctr    *aesctrat.AesCtr
	outlen int
	iv     [16]byte
}

func NewPRF(key *PRFKey, outlen int) *PRF {
	out := new(PRF)
	out.Key = *key
	out.ctr = aesctrat.NewAesCtr(key[:])

	if outlen > 1<<40 {
		panic("Output length too long")
	}
	out.outlen = outlen
	return out
}

func RandomPRFKey() *PRFKey {
	var key PRFKey
	_, err := io.ReadFull(rand.Reader, key[:])
	if err != nil {
		panic(err)
	}

	return &key
}

func (p *PRF) Eval(x uint64, out []byte) {
	if len(out) != p.outlen {
		panic("Output length mismatch")
	}

	// Use input as the IV.
	binary.BigEndian.PutUint64(p.iv[:8], x)
	binary.BigEndian.PutUint64(p.iv[8:], 0)
	p.ctr.XORKeyStreamAt(out, out, p.iv[:], 0)
}
