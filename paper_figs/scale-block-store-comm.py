import matplotlib.pyplot as plt
import custom_style
from custom_style import remove_chart_junk
import sys
import numpy as np
import math
from parse import parse_output, parse_time_string_to_s, get_online_comm_by_stash_mb
from optimal_stash import *
from dpf_baseline import *

out_name = sys.argv[1]
print(("Out: %s") % (out_name))

setup_times_32KB = []
entries_32KB = []
stash_times_32KB = dict()
data_gb = []
cores = 96*3
offline_comm_MB = []
online_comm_MB = []

# Online comm per query is now read from the stash runs (leader "Bytes sent per
# query" + follower bytes in parse.py) instead of this old constant, which came
# from the 9/26 run (9_26_32KB_50TB_setup); later runs measure 922.5 KB.
# ONLINE_COMM_PER_QUERY = 924.3 / 1024.0

stash_data_32KB = parse_output('stash-measure-32KB.dat')
for run in stash_data_32KB:
    stash_entries = int(run['stash_mb']) * 1024.0 * 1024.0 / int(run['entry_bytes'])
    stash_times_32KB[stash_entries] = parse_time_string_to_s(run['median_middle'])

data_32KB = parse_output('setup-measure-32KB.dat')
for run in data_32KB:
    data_gb.append(int(run['data_gb']))
    setup_time = parse_time_string_to_s(run['setup_time'])
    optimal_stash, optimal_total_time, optimal_amortized_setup_time, optimal_online_time = find_optimal_stash(setup_time, stash_times_32KB, data_gb[-1])
    offline_comm_MB.append(data_gb[-1] * 1024  / float(optimal_stash))
    optimal_stash_mb = int(round(optimal_stash * 32 * 1024 / 1024.0 / 1024.0))
    online_comm_MB.append(get_online_comm_by_stash_mb(32 * 1024, optimal_stash_mb) / 1024.0 / 1024.0)
    if data_gb[-1] == 50*1024:
        print("Offline comm (MB): ", offline_comm_MB[-1])
        print("Online comm (MB): ", online_comm_MB[-1])
        print("Total comm (MB): ", offline_comm_MB[-1] + online_comm_MB[-1])
        print("Optimal stash: ", optimal_stash)
data_tb = [x / 1024.0 for x in data_gb]
print(data_gb)

fig = plt.figure(figsize = (8,8))
ax = fig.add_subplot(111)
labels = ["Online", "Offline"]
colors=["#FDBF6F", "#A6CEE3", ]
#ax.plot(entries_128KB, setup_times_128KB, marker='o', label='128KB')
#ax.plot(entries_1KB, setup_times_1KB, marker='o', label='1KB')
#ax.plot(data_gb, total_times, marker='o', label='Total time')
ax.stackplot(data_tb,  online_comm_MB, offline_comm_MB, labels=labels, colors=colors)
ax.plot(data_tb, online_comm_MB, marker='o', color="#FF7F00")
ax.plot(data_tb, [x + y for x, y in zip(offline_comm_MB, online_comm_MB)], marker='o', color="#1F78B4")
ax.spines['bottom'].set_position('zero')
ax.spines['left'].set_position('zero')
#ax.plot(data_gb, dpf_baseline_core_secs, label='DPF core-seconds')
#ax.plot(data_gb, offline_times, marker='o', label='Offline time')
#ax.plot(data_gb, online_times, marker='o', label='Online time')
ax.set_xlabel("Data size (TB)",fontsize=7.5)
ax.set_ylabel("Server-server comm. (MB)",fontsize=7.5)
plt.legend(loc='lower center', bbox_to_anchor=(0.5, 1.02), ncol=1, fontsize=7, labelspacing=0, reverse=True)
#ax.set_xticks([0, 100000000, 200000000, 300000000, 400000000, 500000000])
#ax.set_xticklabels(["0","100M","200M", "300M", "400M", "500M"])
#ax.set_yticks([0,60,120,180])#
#ax.set_yticklabels(["0", "1", "2", "3"])

remove_chart_junk(plt,ax,xticks=True,ticks=True,grid=True)
custom_style.save_fig(fig, out_name, [1.7, 1.7])
