import os
import zstandard as zstd

def compress_directory(src_dir, dst_dir, chunk_size=1024 * 1024):
    """
    Recursively compress all files under src_dir and write them to a mirror
    directory tree under dst_dir using zstd compression.
    """

    cctx = zstd.ZstdCompressor()

    for root, dirs, files in os.walk(src_dir):
        # compute the mirror directory in dst_dir
        rel_path = os.path.relpath(root, src_dir)
        mirror_root = os.path.join(dst_dir, rel_path)

        # create the mirror directory
        os.makedirs(mirror_root, exist_ok=True)

        for fname in files:
            src_path = os.path.join(root, fname)
            dst_path = os.path.join(mirror_root, fname + ".zst")

            # Stream-compress the file
            with open(src_path, "rb") as f_in, open(dst_path, "wb") as f_out:
                with cctx.stream_writer(f_out) as compressor:
                    compressor.write(f_in.read())

            print(f"Compressed {src_path} → {dst_path}")


# Example usage
compress_directory(
    src_dir="/path/to/source",
    dst_dir="/path/to/destination",
)