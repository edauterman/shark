package filedb

type DirectFile interface {
	ReadAt(p []byte, off int64) (int, error)
	Close() error
	Sync() error
}
