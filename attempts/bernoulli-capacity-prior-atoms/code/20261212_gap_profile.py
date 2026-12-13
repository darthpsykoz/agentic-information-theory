#!/usr/bin/env python3
"""Per-gap profile of a saved symmetric solution: for each gap j between consecutive atoms
in [0, 1/2] report the scaled angle tau = sqrt(n) * 2 arcsin sqrt(theta) of its left atom,
its scaled width h_j = sqrt(n) * (t_{j+1} - t_j), its depth d_j = max_gap (V - f)
(float64, 400 points per gap), and the product h_j^2 * ln(1/d_j), which the Gaussian-comb
heuristic predicts to be ~ 2 pi^2 = 19.74 in the bulk.

Usage: python 20261212_gap_profile.py n OUT_n<n>.npy
"""
import sys, os, math, importlib.util
import numpy as np

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("sc", os.path.join(here, "20261212_symmetric_continuation.py"))
sc = importlib.util.module_from_spec(spec)
argv = sys.argv; sys.argv = argv[:1]; spec.loader.exec_module(sc); sys.argv = argv

n = int(argv[1]); th, om = np.load(argv[2])
logQ = sc.logQ_of(n, th, om)
V = float(om @ sc.f_eval(n, th, logQ))
t = sc.ang(th[th <= 0.5])
print(f"n={n} k={len(th)} V={V:.15f}")
print(" j   tau_j     h_j      depth_j     h^2*ln(1/d)")
rows = []
for j in range(len(t) - 1):
    g = np.linspace(t[j], t[j + 1], 402)[1:-1]
    d = -(sc.f_eval(n, sc.th_of(g), logQ) - V).min()
    h = math.sqrt(n) * (t[j + 1] - t[j])
    rows.append((j, math.sqrt(n) * t[j], h, d, h * h * math.log(1 / d) if d > 0 else float('nan')))
    print(f"{j:2d} {rows[-1][1]:8.4f} {h:8.4f} {d:11.3e} {rows[-1][4]:10.3f}")
