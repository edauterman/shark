package wrap

import (
	"crypto/rand"
	"testing"

	"golang.org/x/crypto/nacl/box"
)

func TestEncryptDecryptGob(t *testing.T) {
	// Test data
	testData := "Hello, encryption!"

	// Generate key pairs
	senderPub, senderPriv, err := box.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}

	recipientPub, recipientPriv, err := box.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}

	// Encrypt
	ciphertext := EncryptGob(testData, recipientPub, senderPriv)
	if ciphertext == nil {
		t.Fatal("Expected non-nil ciphertext")
	}

	// Decrypt
	var decrypted string
	err = DecryptGob(&decrypted, ciphertext, senderPub, recipientPriv)
	if err != nil {
		t.Fatal(err)
	}

	if decrypted != testData {
		t.Fatalf("Expected %q, got %q", testData, decrypted)
	}

	// Test decryption failure
	wrongPub, _, err := box.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}

	// Try decrypting with wrong keys
	var failDecrypt string
	err = DecryptGob(&failDecrypt, ciphertext, wrongPub, recipientPriv)
	if err != ErrDecryptionFailed {
		t.Fatalf("Expected decryption failure error, got: %v", err)
	}

	// Try decrypting corrupted ciphertext
	corruptedCiphertext := make([]byte, len(ciphertext))
	copy(corruptedCiphertext, ciphertext)
	corruptedCiphertext[NonceSize] ^= 0x01 // Flip a bit in the ciphertext portion

	err = DecryptGob(&failDecrypt, corruptedCiphertext, senderPub, recipientPriv)
	if err != ErrDecryptionFailed {
		t.Fatalf("Expected decryption failure for corrupted ciphertext, got: %v", err)
	}
}

func TestEncryptDecrypt(t *testing.T) {
	testData := "hello world"

	// Test encryption/decryption between users 0 and 1
	ciphertext := Encrypt(testData, 0, 1)
	if ciphertext == nil {
		t.Fatal("Expected non-nil ciphertext")
	}

	var decrypted string
	Decrypt(&decrypted, ciphertext, 0, 1)
	if decrypted != testData {
		t.Fatalf("Expected %q, got %q", testData, decrypted)
	}

	// Test encryption/decryption between users 1 and 2
	ciphertext = Encrypt(testData, 1, 2)
	if ciphertext == nil {
		t.Fatal("Expected non-nil ciphertext")
	}

	decrypted = ""
	Decrypt(&decrypted, ciphertext, 1, 2)
	if decrypted != testData {
		t.Fatalf("Expected %q, got %q", testData, decrypted)
	}

	// Test invalid users
	defer func() {
		if r := recover(); r == nil {
			t.Error("Expected panic for invalid user")
		}
	}()
	Encrypt(testData, -1, 0) // Should panic
}
