import matplotlib.pyplot as plt
import custom_style
from custom_style import remove_chart_junk
import sys
import numpy as np
import math
from parse import parse_output, parse_time_string_to_s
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


stash_data_32KB = parse_output('stash-measure-32KB.dat')
for run in stash_data_32KB:
    stash_entries = int(run['stash_mb']) * 1024.0 * 1024.0 / int(run['entry_bytes'])
    stash_times_32KB[stash_entries] = parse_time_string_to_s(run['median_middle'])

data_32KB = parse_output('setup-measure-32KB.dat')
for run in data_32KB:
    data_gb.append(int(run['data_gb']))
    setup_time = parse_time_string_to_s(run['setup_time'])
    optimal_stash, optimal_total_time, optimal_amortized_setup_time, optimal_online_time = find_optimal_stash(setup_time, stash_times_32KB, data_gb[-1])
    total_times.append(optimal_total_time)
    offline_times.append(optimal_amortized_setup_time * cores)
    online_times.append(optimal_online_time * cores)
    core_secs.append(optimal_total_time * cores)
    dpf_baseline_core_secs.append(get_dpf_baseline_core_sec(data_gb[-1]))
    if data_gb[-1] == 50*1024:
        print("Total setup time: ", setup_time)
        print("Offline time: ", optimal_amortized_setup_time)
        print("Online time: ", optimal_online_time)
        print("Total time: ", optimal_total_time)
        print("Optimal stash: ", optimal_stash)
data_tb = [x / 1024.0 for x in data_gb]
print(data_gb)
print(total_times)
print(core_secs)
print(dpf_baseline_core_secs)

fig = plt.figure(figsize = (8,8))
ax = fig.add_subplot(111)
labels = ["Offline", "Online"]
colors=["#A6CEE3", "#FDBF6F"]
#ax.plot(entries_128KB, setup_times_128KB, marker='o', label='128KB')
#ax.plot(entries_1KB, setup_times_1KB, marker='o', label='1KB')
#ax.plot(data_gb, total_times, marker='o', label='Total time')
ax.stackplot(data_tb, offline_times, online_times, labels=labels, colors=colors)
ax.plot(data_tb, offline_times, marker='o', color="#1F78B4")
ax.plot(data_tb, [x + y for x, y in zip(offline_times, online_times)], marker='o', color="#FF7F00")
ax.spines['bottom'].set_position('zero')
ax.spines['left'].set_position('zero')
#ax.plot(data_gb, dpf_baseline_core_secs, label='DPF core-seconds')
#ax.plot(data_gb, offline_times, marker='o', label='Offline time')
#ax.plot(data_gb, online_times, marker='o', label='Online time')
ax.set_xlabel("Data size (TB)",fontsize=7.5)
ax.set_ylabel("Core-seconds",fontsize=7.5)
plt.legend(loc='lower center', bbox_to_anchor=(0.5, 1.02), ncol=1, fontsize=7, labelspacing=0)
#ax.set_xticks([0, 100000000, 200000000, 300000000, 400000000, 500000000])
#ax.set_xticklabels(["0","100M","200M", "300M", "400M", "500M"])
#ax.set_yticks([0,60,120,180])#
#ax.set_yticklabels(["0", "1", "2", "3"])

remove_chart_junk(plt,ax,xticks=True,ticks=True,grid=True)
custom_style.save_fig(fig, out_name, [1.7, 1.7])
