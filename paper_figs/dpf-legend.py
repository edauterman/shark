import matplotlib.pyplot as plt
import custom_style
from custom_style import remove_chart_junk
import sys
import numpy as np
import math
from parse import parse_output, parse_time_string_to_s
from optimal_stash import *
from dpf_baseline import *
from matplotlib.lines import Line2D

out_name = sys.argv[1]
print(("Out: %s") % (out_name))



fig = plt.figure(figsize = (8,8))

legend_labels = ["Shark core-seconds", "Linear scan core-seconds"]
legend_styles = ["-", "--"]
legend_colors = ["tab:blue", "red"]
legend_elements = []
legend_elements.append(Line2D([0], [0], color=legend_colors[1], linestyle=legend_styles[1], label=legend_labels[1]))
legend_elements.append(Line2D([0], [0], color=legend_colors[0], linestyle=legend_styles[0], label=legend_labels[0]))

fig.legend(handles=legend_elements, ncol=1, fontsize=7, labelspacing=0)

custom_style.save_fig(fig, out_name, [1.0, 0.4], pad=0.05)
