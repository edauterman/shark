import matplotlib.pyplot as plt
import sys
import numpy as np
import math
from math import ceil
import re

ENTRYBYTES =  16384 

# Define a function to parse the file contents
def parse_file(file_path):
    arr1 = []
    arr2 = []
    # Open the file and read its content
    with open(file_path, 'r') as file:
        lines = file.readlines()
        for line in lines:
            parts = line.split()
            if len(parts) == 2:
                arr1.append(int(parts[0].strip()))
                arr2.append(int(parts[1].strip()))
    return arr1, arr2



def plot(times, dbentries, entrybytes):
    dbsizes = [float(dbentries[i] * entrybytes) / float(1<<30) for i in range(len(dbentries))]
    print(dbsizes)

    fig = plt.figure(figsize = (8,8))
    ax = fig.add_subplot(111)
    print(times)
    ax.plot(dbsizes, times)

    ax.set_xlabel("Database size (GB) with entry size %d B" % entrybytes)
    ax.set_ylabel("Amortized query time (ms)")
    ax.set_xticks(dbsizes)
    ax.set_xticklabels(dbsizes)
    ax.legend(loc='upper left')
    plt.savefig(("querytime_%d.png") % ENTRYBYTES)

in_name = sys.argv[1]
print(("In: %s") % (in_name))

(dbentries, times) = parse_file(in_name)
plot(times, dbentries, ENTRYBYTES)

