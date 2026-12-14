import math
from scipy.special import stirling2

m = 10 # balls
n = 50 # bins
r = 2 # rounds

"""
def prob_bin_not_overflow(m_):
    return (m_ * (1/n) * ((1 - 1/n) ** (m_ - 1))) + ((1 - 1/n) ** m_)

def prob_all_bins_not_overflow_base(m_):
    print("prob_bin_not_overflow is", prob_bin_not_overflow(m_))
    return n * prob_bin_not_overflow(m_)

def prob_all_bins_overflow(m_, overflow):
    if overflow == 0:
        print("overflow is 0")
        return prob_all_bins_not_overflow_base(m_)
    sum = 0.0
    for i in range(1,overflow+1):
        approx = ((math.e * n / i) ** i)
        first = prob_bin_not_overflow(m_) ** (n-1)
        second = (1 - prob_bin_not_overflow(m_)) ** (i)
        sum += (approx * first * second)
    return sum
"""

def prob_all_bins_overflow(m_, overflow):
    stirling = 1.0
    if overflow > 0:
        stirling = (n * math.e / overflow) ** overflow
    stirling = stirling2(m_,m_-overflow)
    fact = math.factorial(m_-overflow)
    comb = math.comb(n, m_-overflow)
    denom = n ** m_
    val = stirling * fact * comb / denom
    print("Base val for m= ", m_, "and overflow= ", overflow, "is ", val)
    return val

def final_prob(m_, r_, overflow):
    if r_ == 1:
        print("r is 0")
        return prob_all_bins_overflow(m_, overflow)
    sum = 0.0
    for k in range(m_, r_*m_+1):
        p = prob_all_bins_overflow(k, overflow)
        print("p = ", p)
        x = 0.0
        print("iterate over k=", k, " to ", (r_-1)*m_+1)
        for j in range(k, (r_-1)*m_+1):
            if k - m_ > 0:
                x += final_prob(j, r_-1, k-m_)
            print("x = ", x)
        p *= x
        print("Adding in p: ", p)
        sum += p
    return sum

print(final_prob(m, r, 0))

    
