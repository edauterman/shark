from parse import parse_output, parse_time_string_to_ms
import sys
def main():
    data = parse_output(sys.argv[1])
    for d in data:
        curr_stash_mb = int(d["stash_mb"])
        curr_entry_bytes = int(d["entry_bytes"])
        curr_median_middle = parse_time_string_to_ms(d["median_middle"])
        print(f"{int(curr_stash_mb*1024*1024/curr_entry_bytes)} {curr_median_middle}")

if __name__ == "__main__":
    main()