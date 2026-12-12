#!/usr/bin/env python3
"""Floating-point scan (NOT a certificate): KKT slacks D(W_r||Q)-C r and ratio bounds
M_r = max_s W_r(s)/Q(s) at a near-optimal prior, used only to choose what to certify."""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.special import logsumexp
from dup_certify import ipm, logW, smax_for

for pf in [float(a) for a in (sys.argv[1:] or
           "0.58 0.6 0.65 0.7 0.75 0.8 0.85 0.9 0.95 0.99".split())]:
    Cg = 0.69 * (0.29 + 0.71 * (1 - pf) ** 1.6)
    Rmax = int(min(170, max(45, math.ceil(34 / Cg))))
    P, C, viol = ipm(pf, Rmax)
    LW = logW(pf, Rmax, smax_for(pf, Rmax))
    with np.errstate(divide='ignore'):
        lQ = logsumexp(np.log(P)[:, None] + LW, axis=0)
    mu = (P * np.arange(1, Rmax + 1)).sum()
    out = []
    for r in range(2, 9):
        fin = np.isfinite(LW[r - 1])
        Mr = np.exp(LW[r - 1][fin] - lQ[fin]).max()
        out.append((r, round(float(viol[r - 1]), 5), round(float(Mr), 2)))
    print(pf, round(C, 6), round(mu, 3), out, flush=True)
