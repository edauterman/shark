import matplotlib.pyplot as plt
import custom_style
from custom_style import remove_chart_junk
import sys
import numpy as np
import math
from parse import parse_output, parse_time_string_to_s
from optimal_stash import *
from dpf_baseline import *
import matplotlib.transforms as mtransforms

out_name = sys.argv[1]
print(("Out: %s") % (out_name))

vals = []
with open('prior-work.dat', 'r') as f:
    lines = f.readlines()
    for line in lines:
        name = line.split(' - ')[0]
        db_size = float(line.split(' - ')[1])
        time = float(line.split(' - ')[2])
        vals.append((name, db_size, time))
vals.sort(key=lambda x: x[1], reverse=True)
names = [x[0].strip() for x in vals]
db_sizes = [x[1] for x in vals]
times = [x[2] for x in vals]
print(vals)

fig = plt.figure(figsize = (8,8))
ax = fig.add_subplot(111)
ax.set_xscale('log',base=10)
#ax.set_yscale('log',base=10)
#ax.plot(entries_128KB, setup_times_128KB, marker='o', label='128KB')
#ax.plot(entries_1KB, setup_times_1KB, marker='o', label='1KB')
#ax.plot(data_gb, total_times, marker='o', label='Total time')
purple="#7B3294"
green="#008837"
bar_blue="#B0B0B0"
print(db_sizes)
print([i+1 for i in range(len(names))])
print(names)
#ax.barh([i+1 for i in range(len(names))], db_sizes, color=bar_blue)
y = range(len(names))

ax.barh(y, db_sizes, color=bar_blue)

for i in range(len(names)):
    ax.text(db_sizes[i], i, int(db_sizes[i]), fontsize=7, ha='left', va='center')

ax.set_yticks(list(y))
ax.set_yticklabels(names)

for i in range(len(names)):
    ax.text(db_sizes[i], i, int(db_sizes[i]), fontsize=7, ha='left', va='center')

# use numeric ticks, but hide their labels
ax.set_yticks(y)
ax.set_yticklabels([])
ax.tick_params(axis='y', length=0)

# draw custom left labels in axes-x / data-y coordinates
trans = mtransforms.blended_transform_factory(ax.transAxes, ax.transData)

for i, name in enumerate(names):
    ax.text(
        -0.02, y[i], name,
        transform=trans,
        ha='right', va='center',
        clip_on=False,
        fontweight='bold' if name == "Shark" else 'normal',
        fontsize=7,
    )

fig.subplots_adjust(left=0.28)

#for tick in ax.get_yticklabels():
#    tick.set_horizontalalignment('right')
    #if tick.get_text() == "Shark":
    #    tick.set_fontweight('bold')
ax.tick_params(axis='y', pad=2)
#ax.scatter(db_sizes, times, color=bar_blue)
#ax.set_xscale('log')
#ax.set_yscale('log')
ax.set_xlabel("PIR database size (GB)")
#ax.set_ylabel("PIR database size (GB)")
ax.set_xticks([1, 10, 100, 1000, 10000, 100000])
#ax.set_xticklabels(["100", "1000", "10K", "100K", "1M"])
#ax.set_yticks([0.01, 0.1, 1, 10, 100, 1000, 10000])
#ax.set_yticklabels(["0.01", "0.1", "1", "10", "100", "1000", "10K"])
#for val in vals:
#    print(val)
#    ax.text(val[1], val[2], val[0], fontsize=7)

#for i in [1, 10, 100, 1000, 10000, 100000]:
#    ax.axvline(x=i, color='gray', linestyle='--', linewidth=0.5)
ax.xaxis.grid(which='major', color='0.8', linestyle=':')
remove_chart_junk(plt,ax,xticks=True,ticks=True,grid=False)
custom_style.save_fig(fig, out_name, [3.5, 1.8])
