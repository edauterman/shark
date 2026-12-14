// Code taken from: https://github.com/henrycg/prio/blob/master/utils/rand.go
/*

Copyright (c) 2016, Henry Corrigan-Gibbs

Permission to use, copy, modify, and/or distribute this software for any
purpose with or without fee is hereby granted, provided that the above
copyright notice and this permission notice appear in all copies.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.

*/

package rand

import (
	"crypto/aes"
	"crypto/rand"
	"encoding/binary"
	"io"
	"lightweb/aesctrat"
	"math/big"
)

type PRGKey [aes.BlockSize]byte

type PRGReader struct {
	Key    PRGKey
	ctr    *aesctrat.AesCtr
	offset uint64
	iv     [16]byte
}

func NewPRG(key *PRGKey) *PRGReader {
	out := new(PRGReader)
	out.Key = *key
	out.ctr = aesctrat.NewAesCtr(key[:])
	out.offset = 0

	return out
}

func RandomPRGKey() *PRGKey {
	var key PRGKey
	_, err := io.ReadFull(rand.Reader, key[:])
	if err != nil {
		panic(err)
	}

	return &key
}

func RandomPRG() *PRGReader {
	return NewPRG(RandomPRGKey())
}

func (s *PRGReader) Read(p []byte) (int, error) {
	if len(p) < aes.BlockSize {
		var buf [aes.BlockSize]byte
		s.ctr.XORKeyStreamAt(buf[:], buf[:], s.iv[:], s.offset)
		copy(p[:], buf[:])
	} else {
		s.ctr.XORKeyStreamAt(p, p, s.iv[:], s.offset)
	}
	s.offset += uint64(len(p))
	return len(p), nil
}

func (s *PRGReader) Bool() bool {
	return s.Uint32()%2 == 1
}

func (s *PRGReader) Uint32() uint32 {
	var buf [4]byte
	read := 0
	for read < 4 {
		n, err := s.Read(buf[read:4])
		if err != nil {
			panic("Should never get here")
		}
		read += n
	}
	return binary.LittleEndian.Uint32(buf[:])
}

func (s *PRGReader) Uint64() uint64 {
	var buf [8]byte
	read := 0
	for read < 8 {
		n, err := s.Read(buf[read:8])
		if err != nil {
			panic("Should never get here")
		}
		read += n
	}
	return binary.LittleEndian.Uint64(buf[:])
}

func (s *PRGReader) Int(mod *big.Int) *big.Int {
	out, err := rand.Int(s, mod)
	if err != nil {
		panic("Should never get here")
	}
	return out
}

func (s *PRGReader) Bytes(out []byte) {
	_, err := io.ReadFull(s, out)
	if err != nil {
		panic("Should never get here")
	}
}

func (s *PRGReader) BytesAt(out []byte, offset uint64) {
	if len(out) < aes.BlockSize {
		var buf [aes.BlockSize]byte
		s.ctr.XORKeyStreamAt(buf[:], buf[:], s.iv[:], offset)
		copy(out[:], buf[:])
	} else {
		s.ctr.XORKeyStreamAt(out, out, s.iv[:], offset)
	}
}

func (s *PRGReader) Encrypt(out []byte, in []byte) {
	if len(in) < aes.BlockSize {
		panic("in must be at least aes.BlockSize")
	}
	if len(out) < aes.BlockSize {
		var buf [aes.BlockSize]byte
		s.ctr.XORKeyStreamAt(buf[:], buf[:], in[:], 0)
		copy(out[:], buf[:])
	} else {
		s.ctr.XORKeyStreamAt(out[:], out[:], in[:], 0)
	}
}
