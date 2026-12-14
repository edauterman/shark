import sys

#entry_bytes = 1 << 10
#entry_bytes = 1 << 17
entry_bytes = 1 << 10
#entry_bytes = 1 << 15

def find_optimal_stash(db_size, setup_time, query_times):
    # Find the optimal stash size
    optimal_stash = 0
    optimal_time = float('inf')
    for stash_entries in query_times.keys():
        amortized_setup_time = setup_time / float(stash_entries)
        total_time = amortized_setup_time + query_times[stash_entries]
        if total_time < optimal_time:
            optimal_time = total_time
            optimal_stash = stash_entries

    return optimal_stash, optimal_time

# Input:
# (1) file with DB size in GB and setup time in seconds
# (2) file with stash size in num and median query time in milliseconds
def main():
    setup_times = dict()
    query_times = dict()
    if len(sys.argv) == 3:
        with open(sys.argv[2], "r") as f:
            for line in f:
                db_size, setup_time = line.split()
                db_size = int(db_size)
                setup_time = float(setup_time)
                setup_times[db_size] = setup_time
    else:
        base_setup_sec_1KB = 3296
        base_setup_gb_1KB = 1418
        #base_setup_sec_1KB = 2470
        #base_setup_gb_1KB = 1127
        #base_setup_sec_32KB = 243
        #base_setup_gb_32KB = 1024
        #base_setup_sec_32KB = 15290
        #base_setup_gb_32KB = 50*1024
        #base_setup_gb_128KB = 10*1024
        #base_setup_sec_128KB = 2345    # for 10ms RTT and 10GBps
        #base_setup_gb_1KB = 16
       # base_setup_sec_1KB = 50.743218993 # for 1ms RTT and 10GBps
        data_sizes = range(1, 50*1024+1)
        for data_size in data_sizes:
            setup_times[data_size] = float(base_setup_sec_1KB) * (float(data_size) / float(base_setup_gb_1KB))
    
    with open(sys.argv[1], "r") as f:
        for line in f:
            stash_entries, query_time = line.split()
            stash_entries = int(stash_entries)
            query_time = float(query_time)
            query_times[stash_entries] = query_time / 1000.0

    # Calculate optimal stash size
    for db_size in setup_times.keys():
        num_db_entries = int(db_size * (1 << 30) / entry_bytes)
        num_stash_entries, total_time = find_optimal_stash(num_db_entries, setup_times[db_size], query_times)
        print(f"{num_db_entries}: {num_stash_entries}")
        #print(f"DB size: {db_size} GB")
        #num_entries, total_time = find_optimal_stash(db_size, setup_times[db_size], query_times)
        #print(f"Optimal stash size for {db_size} GB: {num_entries} entries ({num_entries * entry_bytes/1024/1024} MB), {total_time} seconds ({setup_times[db_size]/num_entries} seconds amortized setup, {query_times[num_entries]} seconds query time)")
        #if db_size == 40*1024:
        if db_size == 1418:
            print(f"Num stash entries: {num_stash_entries}", file=sys.stderr)
            print(f"Total time: {total_time}", file=sys.stderr)
            print(f"Setup time: {setup_times[db_size]}", file=sys.stderr)
            print(f"Query time: {query_times[num_stash_entries]}", file=sys.stderr)
            print(f"Amortized setup time: {setup_times[db_size] / num_stash_entries}", file=sys.stderr)

if __name__ == "__main__":
    main()
