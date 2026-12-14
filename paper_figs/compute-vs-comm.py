import matplotlib.pyplot as plt
import custom_style
from custom_style import remove_chart_junk
import sys
import numpy as np
import math
from parse import parse_output, parse_time_string_to_s, follower_query_bytes
from optimal_stash import *
from dpf_baseline import *

out_name = sys.argv[1]
print(("Out: %s") % (out_name))

setup_times_32KB = []
entries_32KB = []
stash_times_32KB = dict()
data_gb = []
total_times = []
core_secs = []
cores = 96*3
offline_times = []
online_times = []
dpf_baseline_core_secs = []

DATA_GB = 50*1024
# Online comm per query is now read from the stash runs (leader "Bytes sent per
# query" + follower bytes in parse.py) instead of this old constant, which came
# from the 9/26 run; later runs measure 922.5 KB.
# ONLINE_COMM_PER_QUERY = 924.3 / 1024.0
online_comm_MB = dict()

stash_data_32KB = parse_output('vary-stash-measure-32KB.dat')
for run in stash_data_32KB:
    stash_entries = int(run['stash_mb']) * 1024.0 * 1024.0 / int(run['entry_bytes'])
    stash_times_32KB[stash_entries] = parse_time_string_to_s(run['median_middle'])
    online_comm_MB[stash_entries] = (int(run['query_bytes']) + follower_query_bytes(run, 32 * 1024)) / 1024.0 / 1024.0
print(stash_times_32KB)

data_32KB = parse_output('setup-measure-32KB.dat')
setup_time = 0
for run in data_32KB:
    # data_gb is a string; comparing it to the int DATA_GB never matched, which
    # left setup_time at 0 (no offline cost in any point).
    if int(run['data_gb']) == DATA_GB:
        setup_time = parse_time_string_to_s(run['setup_time'])
if setup_time == 0:
    sys.exit("error: no %d GB run in setup-measure-32KB.dat" % DATA_GB)


core_secs = []
communication = []
entries = []
target_stash_entries = math.sqrt(50*1024*1024*1024 / 32) * 10
target = None
for stash_entries in stash_times_32KB.keys():
    amortized_setup_time = setup_time / float(stash_entries)
    total_time = amortized_setup_time + stash_times_32KB[stash_entries]
    current_communication = float(DATA_GB) / float(stash_entries) * 1024.0 + online_comm_MB[stash_entries]
    if current_communication < 500:
        entries.append((total_time*cores, current_communication))
    if stash_entries == target_stash_entries:
        target = (total_time*cores, current_communication)

entries.sort(key=lambda x: x[0])
core_secs = [x[0] for x in entries]
communication = [x[1] for x in entries]

fig = plt.figure(figsize = (8,7))
ax = fig.add_subplot(111)
ax.plot(communication, core_secs, marker='o')
print(target)
ax.plot(target[1], target[0], marker='*', color="#FF7F00", markersize=8)
#ax.plot(data_gb, dpf_baseline_core_secs, label='DPF core-seconds')
#ax.plot(data_gb, offline_times, marker='o', label='Offline time')
#ax.plot(data_gb, online_times, marker='o', label='Online time')
ax.set_xlabel("Server-server comm (MB)",fontsize=7.5)
ax.set_ylabel("Core-seconds",fontsize=7.5)
#plt.legend(loc='lower center', bbox_to_anchor=(0.5, 1.02), ncol=1, fontsize=7, labelspacing=0)
#ax.set_xticks([0, 100000000, 200000000, 300000000, 400000000, 500000000])
#ax.set_xticklabels(["0","100M","200M", "300M", "400M", "500M"])
#ax.set_yticks([0,60,120,180])#
#ax.set_yticklabels(["0", "1", "2", "3"])

remove_chart_junk(plt,ax,xticks=True,ticks=True,grid=True)
custom_style.save_fig(fig, out_name, [1.75, 1.5])
