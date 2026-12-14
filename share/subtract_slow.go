//go:build !amd64
// +build !amd64

package share

import "unsafe"

func subtractUint64(a, b, result *uint64, n int) {
	aslice := unsafe.Slice(a, n)
	bslice := unsafe.Slice(b, n)
	resultslice := unsafe.Slice(result, n)
	for i := 0; i < n; i++ {
		resultslice[i] = aslice[i] - bslice[i]
	}
}
