"""Referee check (independent of overlapping_inverse_tests.py) of the 1/19 certificate.

Claim audited: at p = 1/4, D = d = 1/19, with 17 overlapping length-4 alternating
inverse tests inside a block of 20 letters and t = 23/500,
    G(1/19) >= E_{P_20} ln(1 - t T) / 20 > 0.00003960 nats.

Method (different from the attempt's DP):
  * brute-force enumeration of all 2^20 binary words with numpy integer arithmetic;
  * each word's T is an exact rational with denominator 17^4 (alpha=18/17, beta=1/17);
  * the words are grouped exactly by (17^4 T, number of source flips F);
  * each logarithm is evaluated with Python's decimal module at 80 digits
    (decimal's ln is correctly rounded); an explicit slack of 1e-70 per group
    is added in the conservative direction, which dominates all rounding.
Also: scan t on a grid to report the best scalar t for this test.
"""

from decimal import Decimal, getcontext
from fractions import Fraction as Fr
import numpy as np

getcontext().prec = 80

n, m = 20, 4
p = Fr(1, 4)
d = Fr(1, 19)
z = 1 - 2 * d
alpha, beta = (1 - d) / z, d / z
assert alpha == Fr(18, 17) and beta == Fr(1, 17)

# window value as a function of mismatches j with the alternating pattern 0101
def g(j):
    return alpha ** (m - j) * (-beta) ** j + alpha ** j * (-beta) ** (m - j)

scale = 17 ** 4
gint = [g(j) * scale for j in range(m + 1)]
assert all(v.denominator == 1 for v in gint)
gint = np.array([int(v) for v in gint], dtype=np.int64)
print("17^4 * window values by mismatch count:", gint.tolist())

words = np.arange(1 << n, dtype=np.int64)
bits = ((words[:, None] >> np.arange(n)) & 1).astype(np.int64)  # bits[:, i]
F = (bits[:, 1:] != bits[:, :-1]).sum(axis=1)
pattern = np.arange(m) % 2
Tint = np.zeros(1 << n, dtype=np.int64)
for i in range(n - m + 1):
    j = (bits[:, i:i + m] != pattern).sum(axis=1)
    Tint += gint[j]

# exact group masses: P(x) = (1/2) p^F (1-p)^(19-F) = 3^(19-F) / (2 * 4^19)
keys, counts = np.unique(np.stack([Tint, F], axis=1), axis=0, return_counts=True)
print("distinct (T, F) groups:", len(keys))
total = sum(Fr(int(c) * 3 ** (19 - int(f)), 2 * 4 ** 19) for (_, f), c in zip(keys, counts))
assert total == 1

def lower_bound(t):
    """Rigorous lower bound on E ln(1 - t T) / 20 (Decimal), or None if 1-tT<=0."""
    acc = Decimal(0)
    slack = Decimal(10) ** -70
    for (ti, f), c in zip(keys, counts):
        arg = 1 - t * Fr(int(ti), scale)
        if arg <= 0:
            return None
        w = Fr(int(c) * 3 ** (19 - int(f)), 2 * 4 ** 19)
        lg = (Decimal(arg.numerator) / Decimal(arg.denominator)).ln()
        wd = Decimal(w.numerator) / Decimal(w.denominator)
        # conservative: shrink by slack (covers rounding of quotient, ln, product)
        acc += wd * lg - slack
    return acc / 20

t0 = Fr(23, 500)
Tmax = Fr(int(Tint.max()), scale)
Tmin = Fr(int(Tint.min()), scale)
print("T range:", float(Tmin), float(Tmax), " 1 - t*Tmax =", float(1 - t0 * Tmax))
assert 1 - t0 * Tmax > 0
lb = lower_bound(t0)
print("rigorous lower bound at t=23/500:", lb)
assert lb > Decimal("0.00003960")
print("PASS: G(1/19) > 0.00003960 nats via this test")

# exact first two moments of T (cross-check of the second-moment logic)
P = np.array([3.0 ** (19 - f) / (2 * 4.0 ** 19) for f in keys[:, 1]])
Tf = keys[:, 0] / scale
ET = float((counts * P * Tf).sum())
ET2 = float((counts * P * Tf ** 2).sum())
print(f"E T = {ET:.6e}, E T^2 = {ET2:.6e}, quadratic estimate M^2/(2V)/20 = {ET**2/(2*ET2)/20:.6e}")

print("1/Tmax =", float(1 / Tmax))
grid = [(lower_bound(Fr(k, 2000)), k) for k in range(60, 100)]
best = max((v, k) for v, k in grid if v is not None)
print("best t on grid k/2000:", best[1], "/2000 ->", float(best[0]))
