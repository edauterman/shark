//go:build darwin

package filedb

import (
	"fmt"
	"os"
)

func OpenDirect(path string) (DirectFile, error) {
	// Fall back to normal file I/O (buffered)
	return os.Open(path)
}

type directFile struct {
	f *os.File
}

func (f *directFile) ReadAt(p []byte, off int64) (int, error) {
	if off%4096 != 0 {
		panic("off must be multiple of 4096")
	}
	if len(p)%4096 != 0 {
		panic("p must be multiple of 4096")
	}
	return f.f.ReadAt(p, off)
}

func (f *directFile) Close() error {
	return f.f.Close()
}

// buffer allocator for macOS: no alignment needed
func Alloc(size int) []byte {
	if size%4096 != 0 {
		fmt.Printf("size: %d\n", size)
		panic("size must be multiple of 4096")
	}
	return make([]byte, size)
}

func (f *directFile) Sync() error {
	return f.f.Sync()
}
