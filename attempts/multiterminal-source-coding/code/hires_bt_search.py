"""High-resolution (small-D) Berger-Tung search for DSBS(p), 2026-12-12 claude-opus-5-5.

Minimizes the BT Lagrangian  I(X1X2;U1U2) + lam*(D1+D2)  over posterior-mean laws
(mixtures of K zero-mean two-point laws per encoder; Claim 1 of the 2026-12-01 attempt),
and compares with (i) the Shannon lower bound 1+h(p)-2h(D) (centralized, operational
converse) and (ii) independent BSC quantizers.

usage: python3 hires_bt_search.py p lam K restarts seed
"""
import sys
import numpy as np
from scipy.optimize import minimize
from bt_posterior_lib import h, bt_point, twopoint_mix


def sig(x):
    return 1 / (1 + np.exp(-x))


def unpack(th, K):
    al = sig(th[:K]); be = sig(th[K:2 * K]); c = np.exp(th[2 * K:3 * K]); c = c / c.sum()
    return twopoint_mix(al, be, c)


def lag(th, K, rho, lam):
    a, wa = unpack(th[:3 * K], K); b, wb = unpack(th[3 * K:], K)
    R, _, _, D1, D2 = bt_point(a, wa, b, wb, rho)
    return R + lam * (D1 + D2)


def main():
    p = float(sys.argv[1]); lam = float(sys.argv[2]); K = int(sys.argv[3])
    restarts = int(sys.argv[4]); seed = int(sys.argv[5])
    rng = np.random.default_rng(seed)
    rho = 1 - 2 * p
    Ds = np.linspace(1e-9, 0.25, 2_000_001)
    slb = (1 + h(p) - 2 * h(Ds) + 2 * lam * Ds).min()
    q = 2 * Ds * (1 - Ds)
    bsc = (1 + h(p * (1 - q) + (1 - p) * q) - 2 * h(Ds) + 2 * lam * Ds).min()
    best = np.inf; bx = None
    for _ in range(restarts):
        th = rng.normal(size=6 * K) * 2
        th[:2 * K] += 3; th[3 * K:5 * K] += 3
        r = minimize(lag, th, args=(K, rho, lam), method='Nelder-Mead',
                     options={'maxiter': 20000, 'xatol': 1e-12, 'fatol': 1e-15})
        r = minimize(lag, r.x, args=(K, rho, lam), method='BFGS')
        if r.fun < best:
            best, bx = r.fun, r.x
    a, wa = unpack(bx[:3 * K], K); b, wb = unpack(bx[3 * K:], K)
    R, _, _, D1, D2 = bt_point(a, wa, b, wb, rho)
    print(f"p={p} lam={lam} K={K} SLB={slb:.9f} BSC={bsc:.9f} BTsearch={best:.9f}"
          f"  (R={R:.6f}, D1={D1:.3e}, D2={D2:.3e})")
    print("  A atoms", np.round(a, 6), "w", np.round(wa, 6))
    print("  B atoms", np.round(b, 6), "w", np.round(wb, 6))


if __name__ == '__main__':
    main()
