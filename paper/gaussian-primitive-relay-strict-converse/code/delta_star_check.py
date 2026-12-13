"""Sanity check of the asymptotic slack Delta* (Remark 1 and Lemma 9 of the paper): brute-force max over w of
   1/2 ln(1+min((a+w)S12,S13)) - 1/2 ln(1 + w S12/(1+S12)) - U0
vs the two closed forms, on random non-DF triples; plus the two exact rational identities
(fractions). Float brute force = sanity check only; the identities are exact.
Usage: python3 delta_star_check.py
"""
import math, random
from fractions import Fraction as F

random.seed(7)
worst = 0.0; minD = 1e9; n = 0
for _ in range(4000):
    S13 = 10 ** random.uniform(-2, 2); S23 = 10 ** random.uniform(-2, 2)
    M = S13 + S23 + S13 * S23
    S12 = M * random.uniform(0.001, 0.999)
    a = (M + S12 * S23) / (M * (1 + S23)); U0 = 0.5 * math.log((1 + S12) / (a * (1 + S23)))
    f = lambda w: 0.5 * math.log1p(min((a + w) * S12, S13)) - 0.5 * math.log1p(w * S12 / (1 + S12)) - U0
    ws = [0.0] + [10 ** (k / 400) for k in range(-4000, 1601)]
    if a * S12 < S13: ws.append(S13 / S12 - a)
    brute = max(f(w) for w in ws)
    if a * S12 < S13:
        cf = 0.5 * math.log1p(S12 * S23 * (1 + S12) / (M * (1 + S23) * (1 + S13 + (1 - a) * S12)))
    else:
        cf = 0.5 * math.log1p(S13 * (M - S12) / (M * (1 + S12)))
    worst = max(worst, abs(brute - cf) / max(cf, 1e-300)); minD = min(minD, cf); n += 1
print(f"{n} random non-DF triples: max relative |brute - closed form| = {worst:.2e}; min Delta* = {minD:.3e} (>0)")

ok = True
g = [F(1, 10), F(1, 3), F(1), F(2), F(7), F(10)]
for S13 in g:
    for S23 in g:
        M = S13 + S23 + S13 * S23
        for S12 in [M * F(k, 7) for k in range(1, 7)]:
            a = (M + S12 * S23) / (M * (1 + S23))
            ok &= a * (M + 1) - (1 + S13) - (1 - a) * S12 == S12 * S23 * (1 + S12) / (M * (1 + S23))
            ok &= (1 + S13) * a * (1 + S23) - (1 + S12) == S13 * (M - S12) / M
print("exact identities on 216 rational triples:", ok)
