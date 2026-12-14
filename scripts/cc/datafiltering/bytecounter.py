
import os
import sys

# Wrapper around a file object that counts the number of bytes read
class ByteCounter:
    def __init__(self, fname):
        self.bytes_read = 0
        self.file_size = os.path.getsize(fname)
        try:
            self.fileobj = open(fname, 'rb')
        except IOError as e:
            raise Exception("Could not open file: %s" % e)

    def read(self, size=-1):
        data = self.fileobj.read(size)
        self.bytes_read += len(data)

        # Print progress every 1MB
        if self.bytes_read // 10_000_000 > (self.bytes_read - len(data)) // 10_000_000:
            sys.stderr.write(f"Processed {self.bytes_read / 1_000_000:.1f}MB / {self.file_size / 1_000_000:.1f}MB ({(self.bytes_read / self.file_size * 100):.1f}%)\r")

        return data
    
    def __getattr__(self, attr):
        # Pass through all other methods to wrapped file
        return getattr(self.fileobj, attr)
