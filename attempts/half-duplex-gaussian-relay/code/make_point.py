"""Build the explicit relay constellation used for the certified point (float optimisation only;
the certificate in certify_gap.py re-checks everything rigorously)."""
import numpy as np, sys
from lattice_input import constellation, best_D, I_VY, c
from line_gain import C_det, LOG2
r, g = 3162.0, 0.35
D, (g0, De) = best_D(g, r, x0=(4.37, 2.055))
pts, w = constellation(g, r, g0, De)
pts = pts * (1 - 1e-9)                      # tiny shrink so the exact rational power is <= r
keep = w > 1e-30
pts, w = pts[keep], w[keep]
print("D =", D / LOG2, "bits; g0, Delta =", g0, De, "; points:", len(pts))
best = None
for adb in np.arange(78.0, 81.01, 0.1):
    a = 10 ** (adb / 10)
    R = min(g * c(a / g), D)
    gain = (R - C_det(a, r)[0]) / LOG2
    if best is None or gain > best[0]:
        best = (gain, adb, a)
print("best float gain %.5f bits at a = %.1f dB (a = %.4g)" % best)
keep = np.abs(pts) <= 6.2 * np.sqrt(r / (1 - g))   # prune far points (mass ~2.5e-10)
np.savez("point_r3162_g035_pruned.npz", x=pts[keep], p=w[keep])
