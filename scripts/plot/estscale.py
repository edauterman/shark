import matplotlib.pyplot as plt
import sys
import numpy as np
import math
from math import ceil
import re

ENTRYBYTES =  65536

def get_oram_estimates(dbgb):
    dbgb = [4, 16, 64, 256, 1024, 4096]
    start_qtime = 0.5 
    qtimes = [start_qtime]
    for i in range(len(dbgb) - 1):
        qtimes.append(qtimes[i] * 2)
    return qtimes

# based on 10GB/s
def get_dpf_estimates(dbgb):
    dbgb = [4, 16, 64, 256, 1024, 4096]
    gbps = 10.0
    qtimes = [float(sz)/gbps for sz in dbgb]
    return qtimes
    
def plot():
    dbgb = [4, 16, 64, 256, 1024, 4096]
    dpftimes = get_dpf_estimates(dbgb)
    oramtimes = get_oram_estimates(dbgb)
    print(dpftimes)
    print(oramtimes)

    fig = plt.figure(figsize = (8,8))
    ax = fig.add_subplot(111)
    ax.loglog(dbgb, dpftimes, label="Estimated linear scan (10GB/s)")
    ax.loglog(dbgb, oramtimes, label="Estimated ORAM")

    ax.set_xlabel("Database size (GB) with entry size %d B" % ENTRYBYTES)
    ax.set_ylabel("Estimated amortized query time (s)")
    ax.set_xticks(dbgb)
    ax.set_xticklabels(dbgb)
    ax.legend(loc='upper left')
    plt.savefig(("estscale_%d.png") % ENTRYBYTES)

plot()

