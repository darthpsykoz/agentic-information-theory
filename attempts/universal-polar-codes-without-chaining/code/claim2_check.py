#!/usr/bin/env python3
"""Referee check of codex Claim 2 (dichotomy behind 'every finite kernel has R_G < C').

For random G in GL_n(F_2), n in {3,4,5,6}, H in {0.2, 0.5, 0.8}, seed 7, 400 kernels each:
either the exact first-level BSC and BEC entropy vectors differ (then the first-level
converse gives R_G < C), or every first-level entropy equals H (then no polarization
ever happens and R_G = 0).  Prints counts; any 'violation' would refute the dichotomy.
"""
import numpy as np
import first_level_envelope as fl

fl.rng = np.random.default_rng(7)
for H in [0.2, 0.5, 0.8]:
    for n in [3, 4, 5, 6]:
        differ = flat = viol = 0
        gaps = []
        for _ in range(400):
            G = fl.random_gl(n)
            hb, he = fl.first_level(G, H)
            if np.max(np.abs(hb - he)) > 1e-9:
                differ += 1
                gaps.append(np.maximum(hb, he).sum() - n * H)
            elif np.max(np.abs(hb - H)) < 1e-9:
                flat += 1
            else:
                viol += 1
        print(f"H={H} n={n}: differ={differ} flat(all H_i=H)={flat} violations={viol} "
              f"min positive excess={min(gaps) if gaps else None:.3e}")
