import sys
import math

COMM_BYTES_MAX = 199*1024*1024  # 50 MB total, 49 MB for offline comm
ENTRY_BYTES = 32*1024

def find_optimal_stash(setup_time, query_times, data_gb):
    sqrt_entries = int(math.sqrt(data_gb * 1024 * 1024 * 1024 / ENTRY_BYTES))
    print("Sqrt entries: ", sqrt_entries)
    adjust_sqrt_entries = sqrt_entries * 10
    closest = min(query_times.keys(), key=lambda x: abs(x - adjust_sqrt_entries))
    print("Actual sqrt entries: ", closest)
    amortized_setup_time = setup_time / float(closest)
    total_time = amortized_setup_time + query_times[closest]
    return closest, total_time, amortized_setup_time, query_times[closest]



def find_comm_max_stash(setup_time, query_times, data_gb):
    # Find the optimal stash size
    optimal_stash = 0
    optimal_time = float('inf')
    optimal_amortized_setup_time = float('inf')
    optimal_online_time = float('inf')
    for stash_entries in query_times.keys():
        if data_gb * 1024 * 1024 * 1024 / float(stash_entries) > COMM_BYTES_MAX:
            continue
        amortized_setup_time = setup_time / float(stash_entries)
        total_time = amortized_setup_time + query_times[stash_entries]
        if total_time < optimal_time:
            optimal_time = total_time
            optimal_stash = stash_entries
            optimal_amortized_setup_time = amortized_setup_time
            optimal_online_time = query_times[stash_entries]
    if optimal_stash == 0:
        print([data_gb * 1024 / float(stash_entries) for stash_entries in query_times.keys()])
        print("No optimal stash found")
    return optimal_stash, optimal_time, optimal_amortized_setup_time, optimal_online_time


def find_compute_balanced_stash(setup_time, query_times, data_gb):
    # Find the optimal stash size
    optimal_stash = 0
    optimal_time = float('inf')
    optimal_amortized_setup_time = float('inf')
    optimal_online_time = float('inf')
    for stash_entries in query_times.keys():
        amortized_setup_time = setup_time / float(stash_entries)
        total_time = amortized_setup_time + query_times[stash_entries]
        if total_time < optimal_time:
            optimal_time = total_time
            optimal_stash = stash_entries
            optimal_amortized_setup_time = amortized_setup_time
            optimal_online_time = query_times[stash_entries]
    return optimal_stash, optimal_time, optimal_amortized_setup_time, optimal_online_time

