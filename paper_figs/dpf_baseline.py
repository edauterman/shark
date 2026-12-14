

# Assumptions: batch together queries for same page load, so looking at cost of just 1 scan

"""
gb_per_core_sec = 5381.0 / 1024.0  # GB per core from SimplePIR

# Using c7i series, cost per vCPU core
cost_per_vcpu_hour = 0.08925

data_tb_list = [100, 1024]

for data_tb in data_tb_list:
    data_gb = data_tb * 1024
    core_sec = data_gb / gb_per_core_sec
    cost_per_query = core_sec / 60.0 / 60.0 * cost_per_vcpu_hour
    print(f"Data size: {data_tb} TB, Core-seconds: {core_sec:.2f}, Cost per query: ${cost_per_query:.2f}")
"""

def get_dpf_baseline_core_sec(data_gb):
    simplepir_gb_per_core_sec = 5381.0 / 1024.0
    return float(data_gb) / float(simplepir_gb_per_core_sec)

def get_dpf_baseline_cost(data_tb, fetched):

    # Doing same trick of 1/4 probability of hashing to same location as in lightweb by 4xing output space for DPF

    # From lightweb on c5.large

    # Eval for 2^22 DPF
    eval_dpf_22_sec = 0.167

    # Eval for 2^33 DPF
    eval_dpf_33_sec = eval_dpf_22_sec * 2**11 * 4

    # for 100TB
    eval_dpf_30_sec = eval_dpf_22_sec * 2**8 * 4

    scan_1_gb = .103

    cost_per_hour = 0.085

    #data_tb_list = [100, 1024]
    #fetched_list = [[7, 35, 70, 140], [71, 142]]

    data_gb = data_tb * 1024
    eval_dpf_sec = eval_dpf_30_sec if data_tb == 100 else eval_dpf_33_sec
    core_sec = (data_gb * scan_1_gb + (eval_dpf_sec * fetched)) * 2
    cost_per_query = core_sec / 60.0 / 60.0 * cost_per_hour
    print(f"Data size: {data_tb} TB, Core-seconds: {core_sec:.2f}, Cost per query: ${cost_per_query:.2f}")
    return cost_per_query

data_tb_list = [100, 1024]
fetched_list = [[7, 35, 70, 140], [71, 142]]

for i, data_tb in enumerate(data_tb_list):
    for fetched in fetched_list[i]:
        print(f"Data size: {data_tb} TB, Fetched: {fetched}, Cost per query: ${get_dpf_baseline_cost(data_tb, fetched):.2f}")
