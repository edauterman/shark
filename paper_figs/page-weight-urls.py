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

average_weight = 2609 # from https://httparchive.org/reports/page-weight (mobile)
small_weight = 160
medium_weight = 2720
large_weight = 4.70*1024

vals = []
with open('page-weight-urls.dat', 'r') as f:
    lines = f.readlines()
    for line in lines:
        url = line.split()[0]
        weight = float(line.split()[1])
        vals.append((url, weight))

vals.sort(key=lambda x: x[1])
urls = [r"\texttt{" + x[0] + "}" for x in vals]
weights = [x[1] for x in vals]

fig = plt.figure(figsize = (8,8))
ax = fig.add_subplot(111)
#ax.plot(entries_128KB, setup_times_128KB, marker='o', label='128KB')
#ax.plot(entries_1KB, setup_times_1KB, marker='o', label='1KB')
#ax.plot(data_gb, total_times, marker='o', label='Total time')
purple="#7B3294"
green="#008837"
bar_blue="#B0B0B0"
ax.bar(urls, weights, color=bar_blue)
ax.axhline(y=average_weight, color=green, linestyle='--', label='Median page weight')
ax.axhline(y=small_weight, color=purple, linestyle='--', label='Small page weight')
ax.axhline(y=medium_weight, color=purple, linestyle='--', label='Medium page weight')
ax.axhline(y=large_weight, color=purple, linestyle='--', label='Large page weight')
ax.text(
    9.02, average_weight,              # x position in data coords
    "Median",
    va='center',          # put text just above the line
    ha='left',
    color=green,
    fontsize=7,
)
ax.text(
    9.02, small_weight,              # x position in data coords
    "Small",
    va='center',          # put text just above the line
    ha='left',
    color=purple,
    fontsize=7,
)
ax.text(
    9.02, medium_weight,              # x position in data coords
    "Medium",
    va='center',          # put text just above the line
    ha='left',
    color=purple,
    fontsize=7,
)
ax.text(
    9.02, large_weight,              # x position in data coords
    "Large",
    va='center',          # put text just above the line
    ha='left',
    color=purple,
    fontsize=7,
)
#ax.plot(data_gb, dpf_baseline_core_secs, label='DPF core-seconds')
#ax.plot(data_gb, offline_times, marker='o', label='Offline time')
#ax.plot(data_gb, online_times, marker='o', label='Online time')
ax.set_ylabel("Page weight (KB)",fontsize=7.5)
plt.xticks(rotation=45, ha="right", rotation_mode="anchor", fontsize=7)
#ax.set_yticks([0,1000,2000,3000,4000,5000])
#ax.set_xticks([0, 100000000, 200000000, 300000000, 400000000, 500000000])
#ax.set_xticklabels(["0","100M","200M", "300M", "400M", "500M"])
#ax.set_yticks([0,60,120,180])#
#ax.set_yticklabels(["0", "1", "2", "3"])

remove_chart_junk(plt,ax,xticks=True,ticks=True,grid=True)
custom_style.save_fig(fig, out_name, [2.2, 2.2])
