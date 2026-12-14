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
    
    return output

def parse_time_string_to_ms(s):
    s = s.strip().lower()
    if s.endswith("ms"):
        return float(s[:-2])  # already in ms
    elif s.endswith("s"):
        return float(s[:-1]) * 1000.0  # convert to ms
    else:
        raise ValueError(f"Unrecognized time format: {s}")