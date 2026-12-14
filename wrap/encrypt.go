package wrap

import (
	"bytes"
	"crypto/rand"
	"encoding/gob"
	"encoding/hex"
	"errors"

	"golang.org/x/crypto/nacl/box"
)

// Nonce size constant
const NonceSize = 24 // box.NonceSize

// EncryptGob encrypts a Go object using NaCl box after gob encoding it
func EncryptGob(obj interface{}, recipientPub, senderPriv *[32]byte) []byte {
	// Gob encode the object
	var buf bytes.Buffer
	enc := gob.NewEncoder(&buf)
	if err := enc.Encode(obj); err != nil {
		return nil
	}
	plaintext := buf.Bytes()

	var nonce [NonceSize]byte
	if _, err := rand.Read(nonce[:]); err != nil {
		panic("Error reading randomness")
	}

	return box.Seal(nonce[:], plaintext, &nonce, recipientPub, senderPriv)
}

// DecryptGob decrypts NaCl box ciphertext and gob decodes into provided object
func DecryptGob(obj interface{}, ciphertext []byte, senderPub, recipientPriv *[32]byte) error {
	// Decrypt with NaCl box
	plaintext, ok := box.Open(nil, ciphertext[NonceSize:], (*[NonceSize]byte)(ciphertext[:NonceSize]), senderPub, recipientPriv)
	if !ok {
		return ErrDecryptionFailed
	}

	// Gob decode into object
	dec := gob.NewDecoder(bytes.NewReader(plaintext))
	err := dec.Decode(obj)
	if err != nil {
		panic("Gob failure")
	}
	return nil
}

// ErrDecryptionFailed indicates NaCl box decryption failed
var ErrDecryptionFailed = errors.New("decryption failed")

func getUserKey(user int) (*[32]byte, *[32]byte) {
	// Get user's public key
	if user < 0 || user >= len(serverBoxPublicHex) {
		panic("Invalid user")
	}
	var err error
	var pubKey []byte
	if pubKey, err = hex.DecodeString(serverBoxPublicHex[user]); err != nil {
		panic("Invalid key")
	}

	// Get user's private key
	var privKey []byte
	if user < 0 || user >= len(serverBoxPrivateHex) {
		panic("Invalid user")
	}
	if privKey, err = hex.DecodeString(serverBoxPrivateHex[user]); err != nil {
		panic("Invalid key")
	}

	return (*[32]byte)(pubKey), (*[32]byte)(privKey)
}

// Encrypt encrypts a Go object using NaCl box after gob encoding it
func Encrypt(obj interface{}, userFrom int, userTo int) []byte {
	_, privKey := getUserKey(userFrom)
	pubKey, _ := getUserKey(userTo)
	if pubKey == nil || privKey == nil {
		panic("Invalid user")
	}

	return EncryptGob(obj, pubKey, privKey)
}

// Decrypt decrypts a NaCl box ciphertext and gob decodes into provided object
func Decrypt(obj interface{}, ciphertext []byte, userFrom int, userTo int) {
	_, privKey := getUserKey(userTo)
	pubKey, _ := getUserKey(userFrom)

	if pubKey == nil || privKey == nil {
		panic("Invalid user")
	}
	err := DecryptGob(obj, ciphertext, pubKey, privKey)
	if err != nil {
		panic("Decryption failure")
	}
}
