"""Optimise complement-symmetric order-m Markov inputs for the n-th order sandwich lower bound
(heuristic search; the chosen parameters are then evaluated by markov_lb.sandwich).
Usage: [OBJ=up] python3 opt_markov.py m n_opt out.npy [warm.npy]
"""
import sys, numpy as np
from scipy.optimize import minimize
from markov_lb import sandwich, stationary_Z, mismatch_rate, block_entropies

def sandwich_fast(P, m, n):
    pi = stationary_Z(P, m)
    Hs = block_entropies(P, m, n, pi)
    return None, Hs[n] - Hs[n - 1] - mismatch_rate(P, m, pi)

def P_of(a, m):
    nc = 1 << m
    p1 = np.empty(nc)
    half = nc // 2
    s = 1 / (1 + np.exp(-a))
    # contexts c < half (oldest bit 0) free; complement c^mask gets 1-p
    p1[:half] = s
    p1[(nc - 1) ^ np.arange(half)] = 1 - s
    return np.stack([1 - p1, p1], 1)

if __name__ == '__main__':
    m, n = int(sys.argv[1]), int(sys.argv[2]); out = sys.argv[3]
    half = (1 << m) // 2
    if len(sys.argv) > 4:
        Pw = np.load(sys.argv[4]); mw = int(np.log2(Pw.shape[0]))
        c = np.arange(half)
        p = Pw[c & ((1 << mw) - 1), 1]           # ignore oldest bits
        a0 = np.log(np.clip(p, 1e-6, 1 - 1e-6) / np.clip(1 - p, 1e-6, 1))
    else:
        a0 = np.zeros(half)
    import os
    which = 1 if os.environ.get('OBJ') == 'up' else 0      # OBJ=up: cheaper upper estimate
    f = lambda a: -sandwich_fast(P_of(a, m), m, n)[which] if which else -sandwich(P_of(a, m), m, n)[0]
    res = minimize(f, a0, method='Powell', options=dict(maxiter=20000, xtol=1e-4, ftol=1e-10))
    P = P_of(res.x, m)
    np.save(out, P)
    print(m, n, -res.fun, np.round(P[:, 1], 4).tolist(), flush=True)
