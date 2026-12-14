import json
import numpy as np

def find_individual_percentiles(data):
    percentiles = [10, 20, 30, 40, 50, 60, 70, 80, 90, 95, 99, 100]
    max_size = max([len(tree) for (url, tree) in data.items()])
    cols = []
    for i in range(max_size):
        col = []
        for (url, tree) in data.items():
            if i < len(tree):
                col.append(tree[i])
            else:
                col.append(0)
        cols.append(col)
        pvals = np.percentile(col, percentiles)
        print("Slot %d: " % i)
        for i in range(len(percentiles)):
            print("%d: %.2f" % (percentiles[i], pvals[i]))
    lens = [len(tree) for (url, tree) in data.items()]
    pvals = np.percentile(lens, percentiles)
    print("Lengths:")
    for i in range(len(percentiles)):
        print("%d: %.2f" % (percentiles[i], pvals[i]))

def extend_trees(curr_trees, possible_tree_vals):
    extended_trees = []
    cutoff_width = 50
    hit_cutoff = False
    for val in possible_tree_vals:
        write_val = val
        if hit_cutoff:
            continue
        if val > cutoff_width:
            write_val = cutoff_width
            hit_cutoff = True
        if len(curr_trees) == 0:
            extended_trees.append([write_val])
        else:
            for curr_tree in curr_trees:
                extended_trees.append(curr_tree + [write_val])
    #print(extended_trees)
    return extended_trees

def percent_trees_satisfied(tree, data):
    satisfied = 0
    for (url, data_tree) in data.items():
        ok = True
        overflow = 0
        for i in range(len(data_tree)):
            if i >= len(tree):
                ok = False
                break
            if data_tree[i] > tree[i] - overflow:
                overflow = data_tree[i] - (tree[i] - overflow)
            else:
                overflow = 0
        if ok and overflow == 0:
            satisfied += 1

    return float(satisfied) / float(len(data))

def main():
    with open("request_tree.json", "r") as f:
        content = f.read().replace("'", '"') # hacky fix for bad json
        data = json.loads(content)

    percentiles = [10, 20, 30, 40, 50, 60, 70, 80, 90, 95, 99, 100]

    # Find all possible tree values
    possible_tree_vals = []
    cutoff_depth = 20
    cutoff_width = 50
    for i in range(0, cutoff_depth):
        curr_level = []
        for _, tree in data.items():
            if len(tree) > i:
                curr_level.append(tree[i])
        sorted_level = sorted(curr_level)
        possible_tree_vals.append(sorted_level)
    #print(possible_tree_vals)
    
    # Check all possible trees and see percentiles, break tie by tree depth
    prev_trees = []
    prev_percentile = 0.0
    for i in range(0, cutoff_depth):
        print("Depth %d" % i)
        curr_trees = extend_trees(prev_trees, possible_tree_vals[i])
        prev_trees = curr_trees
        # Get percent satisfied by tree
        for tree in curr_trees:
            percentile = percent_trees_satisfied(tree, data)
            if percentile > prev_percentile:
                print("Percentile %f:" % percentile)
                print(tree)
                prev_percentile = percentile




        

if __name__ == "__main__":
    main()