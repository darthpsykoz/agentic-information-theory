"""Floating-point evaluation (prior-art positioning only, not a numbered result) of the first-order
Markov lower bound of Iyengar, Siegel, Wolf, IEEE Trans. Magn. 47(1), 2011 (arXiv:1010.4603, bound L_2^{M1}):
for a symmetric first-order chain with flip probability beta and a fair coin (p = 1/2),
    C_Ising >= H(Y_i | Y_{i-1}, X_{i-2}) - beta,
valid because, for first-order inputs, Y_1^{i-2} is independent of Y_i given (Y_{i-1}, X_{i-2}).
Grid search over beta in (0,1), step 1e-3.  Output: (0.51111838..., 0.307).
Usage: python3 isw_first_order.py
"""
import math


def H(d):
    return -sum(q * math.log2(q) for q in d.values() if q > 0)


best = (0.0, 0.0)
for i in range(1, 1000):
    b = i / 1000
    J = {}
    for x0 in (0, 1):
        for x1 in (0, 1):
            for x2 in (0, 1):
                pr = 0.5 * (b if x1 != x0 else 1 - b) * (b if x2 != x1 else 1 - b)
                for z1 in (0, 1):
                    for z2 in (0, 1):
                        y1 = x1 if x1 == x0 else z1
                        y2 = x2 if x2 == x1 else z2
                        J[(x0, y1, y2)] = J.get((x0, y1, y2), 0) + pr / 4
    M = {}
    for k, q in J.items():
        M[k[:2]] = M.get(k[:2], 0) + q
    v = H(J) - H(M) - b
    if v > best[0]:
        best = (v, b)
print(best)
