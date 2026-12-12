"""Finite-m blocks in LAN scaling: xbar = s/sqrt(m), sigma = s*sqrt(T/m).
usage: python3 lan_block_scan.py p m1,m2,.. [errors]
"""
import sys, warnings, numpy as np
from block_chernoff import affinities
from gauss_block import law
warnings.filterwarnings("ignore")
p = float(sys.argv[1]); errors = int(sys.argv[3]) if len(sys.argv) > 3 else 3
for m in [int(s) for s in sys.argv[2].split(",")]:
    best = (np.inf, None)
    for s in [0.5, 0.75, 1.0, 1.5]:
        for T in [0.5, 1.0, 1.5, 2.0, 3.0]:
            xs, ws = law(s / np.sqrt(m), s * np.sqrt(T / m), 9)
            AB, AE = affinities(p, m, xs, ws, errors)
            v = np.log(AB) - np.log(AE)
            if v < best[0]:
                best = (v, (s, T))
    print(p, m, best, flush=True)
