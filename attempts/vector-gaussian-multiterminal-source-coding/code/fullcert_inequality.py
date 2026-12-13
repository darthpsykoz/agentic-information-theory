"""Checks of the scalar inequalities in the proof of the vector-scalar theorem (Claim 6) of
2026-12-13-claude-opus-5-5-full-certificate.md.  These are sanity checks of a written proof, not the proof.

Variables: s in (0,1), sigma = sqrt(s), l1, l2 >= 0, x^2 = 1 - l1 - s*l2 > 0, y^2 = 1 - l2 - s*l1 >= 0,
  A = sigma*(2 - l1 - l2) - x*y,   B = (sigma*x - y) * sqrt(l1 / (x^2 + l1)).
(a) A <= sigma;  (b) A+^2 + B+^2 < 1;  (c) dA/dl2 >= 0 and d(sigma x - y)/dl2 > 0 where sigma x > y (fixed l1);
(d) exact rational check: Phi(l) - f(l) = 4 s (1-s) l  for the m2 = 0 endpoint (f <= Phi < 1 by the cube identity);
(e) Lemma |c1| < 1: random KKT data, |L1 C + C L2| vs 2 sigma/(1+sigma^2) (observed bound, not claimed).
Usage: python3 fullcert_inequality.py
"""
import numpy as np
from fractions import Fraction as Fr

rng = np.random.default_rng(0)
N = 3_000_000
s = rng.uniform(0, 1, N) ** rng.choice([1.0, 0.2, 0.02], N); sig = np.sqrt(s)
l1 = rng.uniform(0, 1, N); l2 = rng.uniform(0, 1, N)
x2 = 1 - l1 - s * l2; y2 = 1 - l2 - s * l1
ok = (x2 > 1e-12) & (y2 >= 0)
s, sig, l1, l2, x2, y2 = s[ok], sig[ok], l1[ok], l2[ok], x2[ok], y2[ok]
x, y = np.sqrt(x2), np.sqrt(y2)
A = sig * (2 - l1 - l2) - x * y
B = (sig * x - y) * np.sqrt(l1 / (x2 + l1))
print(f"(a) samples={len(s)}  max(A - sigma)={np.max(A - sig):.2e}  (<= 0 expected)")
V = np.maximum(A, 0) ** 2 + np.maximum(B, 0) ** 2
print(f"(b) max(A+^2 + B+^2)={V.max():.9f}  (< 1 expected; sup -> 1 only as s -> 1)")
pos = y > 1e-9
dA = -sig + x / (2 * np.where(pos, y, 1)) + s * y / (2 * x)
reg = pos & (sig * x > y)
dg = -sig * s / (2 * x) + 1 / (2 * np.where(pos, y, 1))
print(f"(c) min dA/dl2 (y>0)={dA[pos].min():.2e} (>= 0);  min d(sigma x - y)/dl2 on sigma x > y: {dg[reg].min():.2e} (> 0)")
# (d) exact identity on a rational grid (both sides are polynomials after clearing 1 - s + s^2 l > 0)
bad = 0
for si in range(1, 12):
    for li in range(0, 12):
        S, L = Fr(si, 12), Fr(li, 12)
        den = 1 - S + S * S * L
        f = S * (1 - (1 - S) * L) ** 2 + S * (1 - S) * L * (1 - (1 + S) * L) / den
        Phi = S * (1 + (1 - S) * L) ** 2 + S * (1 - S) * L * (1 - (1 + S) * L) / den
        bad += (Phi - f != 4 * S * (1 - S) * L)
print(f"(d) Phi - f == 4 s (1-s) l on 132 rational points: {'all exact' if bad == 0 else str(bad) + ' failures'}")
# (e) |c1| < 1 on random KKT data built from block-diagonal M (normalised, C diagonal)
worst = 0
for _ in range(20000):
    d = int(rng.integers(1, 5)); c = rng.uniform(0, 1, d) ** rng.choice([1, 0.1]); C = np.diag(c)
    def rM():
        k = int(rng.integers(0, d + 1)); v = rng.standard_normal((d, k)); return rng.uniform(0, 1.5) * v @ v.T / max(np.trace(v @ v.T), 1e-12) if k else np.zeros((d, d))
    M1, M2 = rM(), rM(); w = 1 - np.outer(c ** 2, c ** 2); so = np.outer(c, c)
    L1 = (np.diag(1 - c ** 2) - M1 + so * M2) / w; L2 = (np.diag(1 - c ** 2) - M2 + so * M1) / w
    if min(np.linalg.eigvalsh(L1).min(), np.linalg.eigvalsh(L2).min()) < 0: continue
    n1 = np.linalg.norm(L1 @ C + C @ L2, 2); sm = c.max()
    worst = max(worst, n1 / (2 * sm / (1 + sm ** 2)) if sm > 0 else 0)
print(f"(e) max |L1 C + C L2| / (2 sigma/(1+sigma^2)) over valid samples = {worst:.6f} (<= 1 observed; Lemma only needs |c1| < 1)")
