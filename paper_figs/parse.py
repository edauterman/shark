import re

follower_per_query_bytes_1KB = 10440 + 10440

follower_per_query_bytes_128KB = 823118 + 823117

follower_per_query_bytes_32KB = 225637 + 225569

def parse_output(filename):
    with open(filename, 'r') as f:
        lines = f.readlines()
    output = []
    curr = dict()
    for line in lines:
        if line.startswith('------------') and len(curr) > 0:
            output.append(curr)
            curr = dict()
        elif 'Data size' in line:
            curr['data_gb'] = line.split(':')[1].strip()
        elif 'Stash size' in line:
            curr['stash_mb'] = line.split(':')[1].strip()
        elif 'Entry length' in line:
            curr['entry_bytes'] = line.split(':')[1].strip()
        elif 'Setup time' in line:
            curr['setup_time'] = line.split(':')[1].strip()
        elif 'Mean query time (over first' in line:
            curr['mean_begin'] = line.split(':')[1].strip()
        elif 'Median query time (over first' in line:
            curr['median_begin'] = line.split(':')[1].strip()
        elif 'Mean query time (over middle' in line:
            curr['mean_middle'] = line.split(':')[1].strip()
        elif 'Median query time (over middle' in line:
            curr['median_middle'] = line.split(':')[1].strip()
        elif 'Mean query time (over last' in line:
            curr['mean_end'] = line.split(':')[1].strip()
        elif 'Median query time (over last' in line:
            curr['median_end'] = line.split(':')[1].strip()
        elif "Setup bytes sent" in line:
            curr['setup_bytes'] = line.split(':')[1].strip()
        elif "Bytes sent per query" in line:
            curr['query_bytes'] = line.split(':')[1].strip()
        elif line.startswith("Follower 1 per-query bytes"):
            curr['follower1_query_bytes'] = line.split(':')[1].strip()
        elif line.startswith("Follower 2 per-query bytes"):
            curr['follower2_query_bytes'] = line.split(':')[1].strip()
            
    if len(curr) > 0:
        output.append(curr)
    return output

def get_addon_by_entry_bytes(entry_bytes):
    if entry_bytes == 128 * 1024:
        return "128KB"
    elif entry_bytes == 1024:
        return "1KB"
    elif entry_bytes == 32 * 1024:
        return "32KB"
    else:
        raise ValueError("Invalid entry size", entry_bytes)

def get_online_time_by_stash_mb(entry_bytes,stash_mb):
    addon = get_addon_by_entry_bytes(entry_bytes)
    data = parse_output("stash-measure-" + addon + ".dat")
    for run in data:
        if int(run['stash_mb']) == int(stash_mb):
            return parse_time_string_to_s(run['median_middle'])
    print("No data found for stash size", stash_mb)
    return None

def get_setup_time_by_data_gb(entry_bytes,data_gb):
    addon = get_addon_by_entry_bytes(entry_bytes)
    data = parse_output("setup-measure-" + addon + ".dat")
    for run in data:
        if int(run['data_gb']) == int(data_gb):
            return parse_time_string_to_s(run['setup_time'])
    print("No data found for data size", data_gb)
    return None

def follower_query_bytes(run, entry_bytes):
    """Per-query bytes sent by both followers.  Uses the values measured in the
    run ("Follower <i> per-query bytes" lines, logged since Dec 2026) when
    present; older logs fall back to the constants above."""
    if 'follower1_query_bytes' in run and 'follower2_query_bytes' in run:
        return int(run['follower1_query_bytes']) + int(run['follower2_query_bytes'])
    if entry_bytes == 1024:
        return follower_per_query_bytes_1KB
    elif entry_bytes == 128 * 1024:
        return follower_per_query_bytes_128KB
    elif entry_bytes == 32 * 1024:
        return follower_per_query_bytes_32KB
    else:
        raise ValueError("Invalid entry size", entry_bytes)

def get_online_comm_by_stash_mb(entry_bytes,stash_mb):
    addon = get_addon_by_entry_bytes(entry_bytes)
    data = parse_output("stash-measure-" + addon + ".dat")
    for run in data:
        if int(run['stash_mb']) == int(stash_mb):
            return int(run['query_bytes']) + follower_query_bytes(run, entry_bytes)
    print("No data found for stash size", stash_mb)
    return None

def get_setup_comm_by_data_gb(entry_bytes,data_gb):
    addon = get_addon_by_entry_bytes(entry_bytes)
    data = parse_output("setup-measure-" + addon + ".dat")
    for run in data:
        if int(run['data_gb']) == int(data_gb):
            return int(run['setup_bytes'])
    print("No data found for data size", data_gb)
    return None

def get_optimal_stash_mb_by_data_gb(entry_bytes,data_gb):
    addon = get_addon_by_entry_bytes(entry_bytes)
    with open("optimal-stash-" + addon + ".dat", 'r') as f:
        lines = f.readlines()
        for line in lines:
            elems = line.split(":")
            db_entries = int(elems[0])
            stash_entries = int(elems[1])
            if int(db_entries) == int(data_gb * 1024 * 1024 * 1024 / entry_bytes):
                return stash_entries * entry_bytes / 1024 / 1024
    print("No data found for data size", data_gb)
    return None

def get_optimal_online_time_by_data_gb(entry_bytes,data_gb):
    stash_mb = get_optimal_stash_mb_by_data_gb(entry_bytes,data_gb)
    print("Optimal stash size for ", data_gb, "GB with entry size ", entry_bytes, ": ", stash_mb)
    return get_online_time_by_stash_mb(entry_bytes,stash_mb)

def get_optimal_online_comm_by_data_gb(entry_bytes,data_gb):
    stash_mb = get_optimal_stash_mb_by_data_gb(entry_bytes,data_gb)
    return get_online_comm_by_stash_mb(entry_bytes,stash_mb)

def get_optimal_amortized_setup_time_by_data_gb(entry_bytes,data_gb):
    stash_mb = get_optimal_stash_mb_by_data_gb(entry_bytes,data_gb)
    stash_entries = stash_mb * 1024 * 1024 / entry_bytes
    return float(get_setup_time_by_data_gb(entry_bytes,data_gb)) / float(stash_entries)

def get_optimal_amortized_setup_comm_by_data_gb(entry_bytes,data_gb):
    stash_mb = get_optimal_stash_mb_by_data_gb(entry_bytes,data_gb)
    stash_entries = stash_mb * 1024 * 1024 / entry_bytes
    return float(get_setup_comm_by_data_gb(entry_bytes,data_gb)) / float(stash_entries)

def parse_time_string_to_ms(s):
    s = s.strip().lower()
    if s.endswith("ms"):
        return float(s[:-2])  # already in ms
    elif s.endswith("s"):
        return float(s[:-1]) * 1000.0  # convert to ms
    else:
        raise ValueError(f"Unrecognized time format: {s}")

def parse_time_string_to_s(s):
    s = s.strip().lower()
    pattern = r'(?:(\d+)h)?(?:(\d+)m)?([\d.]+)s'
    match = re.fullmatch(pattern, s)
    if not match:
        if s.endswith("ms"):
            return float(s[:-2]) / 1000.0
        else:
            raise ValueError(f"Invalid duration format: {s}")

    hours = int(match.group(1)) if match.group(1) else 0
    minutes = int(match.group(2)) if match.group(2) else 0
    seconds = float(match.group(3)) if match.group(3) else 0.0

    total_seconds = hours * 3600 + minutes * 60 + seconds
    return total_seconds