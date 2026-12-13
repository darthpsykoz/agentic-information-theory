"""Less-noisy sandwich converse for the fair BSC(p)/BEC(e) Heegard-Berger example.

Bound (Claim 4 of the attempt file):  for any virtual channel W_{e',zeta} (reveal X w.p. 1-e',
otherwise BSC(zeta)(X)) with 0<=e'<=e, 0<=zeta<=1/2 and BSC(p) less noisy than W at the
uniform input,
    R(D1,D2) >= WZ1(D1) + e'(1 - h(zeta * t)) + (e-e')(1 - h(t)),   t = D2/e <= 1/2.
Less-noisy test (uniform input): psi(s) <= psi(1/2) on [0,1/2], where
    psi(s) = h(p*s) - h(p) - (1-e')h(s) - e'(h(zeta*s) - h(zeta)).
Floating point grid search; not a certificate.
"""
import numpy as np
from hb_tools import h, star, wz1, wz2

S = np.concatenate([np.linspace(0, 0.5, 20001), np.geomspace(1e-12, 1e-3, 400)])

def estar(p):
    s = S[(S > 0) & (S < 0.5)]
    return float(np.max((h(star(p, s)) - h(s)) / (1 - h(s))))

def ln_ok(p, ep, zeta, tol=1e-12):
    psi = h(star(p, S)) - h(p) - (1 - ep) * h(S) - ep * (h(star(zeta, S)) - h(zeta))
    psi_half = 1 - h(p) - (1 - ep) - ep * (1 - h(zeta))
    return bool(np.all(psi <= psi_half + tol))

def feasible_frontier(p, e, nz=101):
    """For each e' on a grid, the smallest zeta (most informative W) passing the LN test."""
    out = []
    for ep in np.linspace(0, e, 61):
        zs = np.linspace(0, 0.5, nz)
        ok = [z for z in zs if ln_ok(p, ep, z)]
        if ok:
            # refine by bisection between last failing and first passing
            z1 = min(ok); z0 = max(0.0, z1 - 0.5 / (nz - 1))
            if z1 > 0 and not ln_ok(p, ep, z0):
                for _ in range(30):
                    m = 0.5 * (z0 + z1)
                    if ln_ok(p, ep, m): z1 = m
                    else: z0 = m
            out.append((ep, z1))
    return out

def bound(p, e, D1, D2, frontier):
    t = min(D2 / e, 0.5)
    best = 0.0
    for ep, z in frontier:
        best = max(best, ep * (1 - h(star(z, t))) + (e - ep) * (1 - h(t)))
    return wz1(p, D1) + float(best)

if __name__ == "__main__":
    for p in [0.05, 0.11, 0.2]:
        print("p=%.2f  e*(p)=%.6f  h(p)=%.6f  4p(1-p)=%.6f" % (p, estar(p), h(p), 4 * p * (1 - p)))
