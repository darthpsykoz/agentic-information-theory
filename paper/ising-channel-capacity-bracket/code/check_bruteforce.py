"""Independent brute-force check of the open-loop dual bound identity.

For an order-m test kernel Q and every input string x^n (x_0 = 0 fixed), compute
D(P_{Y^n|x^n} || Q^n) by explicit enumeration of all outputs y^n with positive
probability, where Q^n(y^n) = 2^{-m} * prod_{t>m} Q(y_t | y_{t-m}^{t-1}).
Compare with m + sum_{t>m} r_Q(x_{t-m-1}^t) - #flips in the first m steps
(the de Bruijn path reward used by the certificate), and check
max_x D / n <= rho + (m + span(h)) / n.
"""
import sys, itertools, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ising_core import reward, maxmeancycle_ub

def run(m, n, Lq):
    r = reward(Lq, m)
    up, lo, h = maxmeancycle_ub(r, m)
    Q = np.exp2(-Lq).reshape(-1, 2)
    worst = -np.inf
    maxerr = 0.0
    for xs in itertools.product([0, 1], repeat=n):
        x = (0,) + xs
        # enumerate outputs
        outs = [((), 1.0)]
        for t in range(1, n + 1):
            new = []
            for y, p in outs:
                if x[t] == x[t - 1]:
                    new.append((y + (x[t],), p))
                else:
                    new.append((y + (0,), p / 2)); new.append((y + (1,), p / 2))
            outs = new
        D = 0.0
        for y, p in outs:
            lq = m * 1.0  # uniform on first m outputs
            for t in range(m, n):
                c = 0
                for b in y[t - m:t]:
                    c = 2 * c + b
                lq += -np.log2(Q[c, y[t]])
            D += p * (np.log2(p) + lq)
        # path reward
        flips_first = sum(x[t] != x[t - 1] for t in range(1, m + 1))
        pr = m - flips_first
        for t in range(m + 1, n + 1):
            wv = 0
            for b in x[t - m - 1:t + 1]:
                wv = 2 * wv + b
            pr += r[wv]
        maxerr = max(maxerr, abs(pr - D))
        worst = max(worst, D)
    span = h.max() - h.min()
    print(f"m={m} n={n}: max|D - path reward| = {maxerr:.2e}; max_x D/n = {worst/n:.6f}; "
          f"rho = {up:.6f}; rho+(m+span)/n = {up + (m + span)/n:.6f}")
    assert worst / n <= up + (m + span) / n + 1e-9

if __name__ == '__main__':
    rng = np.random.default_rng(1)
    for m in [2, 3]:
        q = rng.uniform(0.2, 0.8, 2 ** m)
        Lq = -np.log2(np.stack([q, 1 - q], axis=1)).reshape(-1)
        run(m, 12, Lq)
