"""For each p, the largest gap between the amplitude-damping curve AD(p, D) and the
best chord from (0, h(p)) to a point of the same curve (an achievable time-sharing
rate, hence an upper bound on R_Q).  A positive gap at D means: IF E_p^(1)(rho, D)
= AD(p, D) (Conjecture A), then R_Q(rho, D) < E_p^(1)(rho, D).
Usage: python3 ad_hull_gap.py   (grid of 200001 points in s; fixed p list)"""
import numpy as np


def h(x):
    x = np.clip(x, 1e-300, 1 - 1e-16)
    return -x * np.log2(x) - (1 - x) * np.log2(1 - x)


for p in [0.5, 0.55, 0.6, 0.7, 0.8, 0.9, 0.95, 0.99]:
    s = np.linspace(0, 1, 200001)
    D = 1 - (p + (1 - p) * s) ** 2
    R = np.where(s > 0, h((1 - p) * s * s), 0.0)
    m = D > 1e-12
    sl = (h(p) - R[m]) / D[m]
    j = sl.argmax(); slope = sl[j]; D1 = D[m][j]           # steepest chord from (0, h(p)) touches at D1
    w = m & (D <= D1)                                     # chord bounds R_Q only on [0, D1]
    gap = R[w] - (h(p) - slope * D[w])                    # AD minus chord
    k = gap.argmax()
    print(f"p={p}: chord slope {slope:.4f} to D1={D1:.4f}; max gap {gap[k]:.4f} at D={D[w][k]:.4f}"
          f" (AD={R[w][k]:.4f}, chord={h(p) - slope * D[w][k]:.4f})")
