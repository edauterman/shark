//go:build linux

package filedb

import (
	"golang.org/x/sys/unix"
)

const align = 4096

func OpenDirect(path string) (DirectFile, error) {
	fd, err := unix.Open(path, unix.O_RDONLY|unix.O_DIRECT, 0)
	if err != nil {
		return nil, err
	}
	return &directFile{fd: fd}, nil
}

type directFile struct {
	fd int
}

func (f *directFile) ReadAt(p []byte, off int64) (int, error) {
	return unix.Pread(f.fd, p, off)
}

func (f *directFile) Close() error {
	return unix.Close(f.fd)
}

// aligned buffer allocator
func Alloc(size int) []byte {
	if size%4096 != 0 {
		panic("size must be multiple of 4096")
	}
	buf, err := unix.Mmap(-1, 0, size,
		unix.PROT_READ|unix.PROT_WRITE,
		unix.MAP_PRIVATE|unix.MAP_ANON)
	if err != nil {
		panic(err)
	}
	return buf
}

func (f *directFile) Sync() error {
	return unix.Fsync(f.fd)
}
