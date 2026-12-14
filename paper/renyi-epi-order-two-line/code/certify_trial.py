"""Exact certificate for the trial density v (degree-42 even polynomial profile).

Checks, in exact rational arithmetic (fractions) and with mpmath interval
arithmetic (mpmath.iv) for pi and trigonometric constants, every finite
property of the trial density v that the paper uses:
  p(1) = 0, p >= 0 and p nonincreasing on [0,1], .629 < r < .630,
  .72388 < J(v) < .72389, the Euler-Lagrange residual sup <= 1.15e-47,
  ||v + x v'||_2 < 1.11, the trace remainder < .01, the Fourier cap constants
  and ||W - v||_2 < .004, the quadratic-bound constant kappa = .42,
  and the outward-rounded enclosure of c*(2,1) = 1/(2 j^2).

Conventions. v(x) = p(x/r)/(m r) on [-r, r], m = int_{-1}^1 p,
r = int p^2 / m^2, so int v = int v^2 = 1.  In the variable t = x/r,
    (v*v)(r t)   = P2(t) / (m^2 r),      P2 = p*p   (support [-2,2])
    (v*v*v)(r t) = P3(t) / (m^3 r),      P3 = p*p*p (support [-3,3])
so that J(v) = int (v*v)^2 = int P2^2 / (m^2 int p^2).  The convolutions are
computed by exact symbolic integration of p(s) Q(t-s) with t-dependent limits.

Run:  python3 -I certify_trial.py      (needs mpmath; about 10 s)
"""
from fractions import Fraction as Fr
from math import comb, factorial
import sys

import mpmath
from mpmath import iv

# ---------------------------------------------------------------- polynomials
# A polynomial is a list of Fractions, ascending powers.


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(n)]


def pscale(a, c):
    return [c * x for x in a]


def pmul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def peval(a, x):
    s = Fr(0)
    for c in reversed(a):
        s = s * x + c
    return s


def pint(a, lo, hi):
    return sum(c * (Fr(hi) ** (i + 1) - Fr(lo) ** (i + 1)) / (i + 1)
               for i, c in enumerate(a))


def pderiv(a):
    return [i * a[i] for i in range(1, len(a))] or [Fr(0)]


def linpow(alpha, beta, n):
    """(alpha + beta t)^n as a polynomial in t."""
    return [comb(n, k) * Fr(alpha) ** (n - k) * Fr(beta) ** k
            for k in range(n + 1)]


def conv_piece(p, q, lo, hi, sign):
    """Polynomial in t equal to int_{s=lo(t)}^{hi(t)} p(s) q(sign*(t-s)) ds.

    lo, hi are pairs (alpha, beta) meaning alpha + beta t.  sign = +1 uses
    q(t - s), sign = -1 uses q(s - t).
    """
    # q(sign*(t-s)) = sum_k q_k sign^k sum_j C(k,j) t^j (-s)^(k-j)
    # bivariate coefficients c[j][l] of t^j s^l
    dj = len(q)
    ds = len(p) + len(q)
    c = [[Fr(0)] * ds for _ in range(dj)]
    for k, qk in enumerate(q):
        if qk == 0:
            continue
        sk = qk * (sign ** k)
        for j in range(k + 1):
            base = sk * comb(k, j) * (-1) ** (k - j)
            for i, pi_ in enumerate(p):
                if pi_ == 0:
                    continue
                c[j][k - j + i] += base * pi_
    out = [Fr(0)]
    for j in range(dj):
        for l in range(ds):
            if c[j][l] == 0:
                continue
            # int s^l ds from lo to hi = (hi^(l+1) - lo^(l+1))/(l+1)
            term = padd(linpow(*hi, l + 1), pscale(linpow(*lo, l + 1), -1))
            term = pscale(term, c[j][l] / (l + 1))
            out = padd(out, [Fr(0)] * j + term)
    return out


def bernstein_range(a, lo, hi):
    """Min and max Bernstein coefficients of polynomial a on [lo, hi]."""
    lo, hi = Fr(lo), Fr(hi)
    n = len(a) - 1
    # coefficients of a(lo + (hi-lo) u) in u
    b = [Fr(0)] * (n + 1)
    for i, c in enumerate(a):
        if c == 0:
            continue
        for k, w in enumerate(linpow(lo, hi - lo, i)):
            b[k] += c * w
    coeffs = [sum(b[i] * Fr(comb(j, i), comb(n, i)) for i in range(j + 1))
              for j in range(n + 1)]
    return min(coeffs), max(coeffs)


def sup_abs(a, lo, hi, depth=0):
    """Rigorous upper bound for sup |a| on [lo, hi] by Bernstein subdivision."""
    mn, mx = bernstein_range(a, lo, hi)
    bound = max(abs(mn), abs(mx))
    if depth >= 3:
        return bound
    mid = (Fr(lo) + Fr(hi)) / 2
    return min(bound, max(sup_abs(a, lo, mid, depth + 1),
                          sup_abs(a, mid, hi, depth + 1)))


# ---------------------------------------------------------------- the trial
# The trial is read from trial_degree42.txt (even coefficients of t^(2i) as
# integers over 10^60).  Another file may be given with --trial FILE.
import os
TRIAL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "trial_degree42.txt")
if "--trial" in sys.argv:
    TRIAL = sys.argv[sys.argv.index("--trial") + 1]
_lines = [ln.strip() for ln in open(TRIAL)]
DEN = int(_lines[0].split("10^")[1])
COEFF = [int(ln) for ln in _lines[1:] if ln]
p = []
for i, c in enumerate(COEFF):
    p += [Fr(c, 10**DEN)] + ([Fr(0)] if i < len(COEFF) - 1 else [])
assert len(p) == 2 * len(COEFF) - 1

results = {}

assert peval(p, 1) == 0, "p(1) must vanish"
# p decreasing on [0,1]: p'(t) <= 0 there (Bernstein max of p' <= 0, with p'(0)=0)
mn, mx = bernstein_range(pderiv(p), 0, 1)
results["max Bernstein coeff of p' on [0,1]"] = float(mx)
assert mx <= 0
# p >= 0 on [0,1]
mn, mx = bernstein_range(p, 0, 1)
assert mn >= 0

m = pint(p, -1, 1)
I2 = pint(pmul(p, p), -1, 1)
r = I2 / m**2
assert Fr(629, 1000) < r < Fr(630, 1000)
results["r"] = float(r)

# P2 = p*p on [0,2]: s from t-1 to 1, p(s) p(t-s)
P2 = conv_piece(p, p, (Fr(-1), Fr(1)), (Fr(1), Fr(0)), +1)
# sanity: total mass of p*p equals m^2
assert 2 * pint(P2, 0, 2) == m * m
# J(v) = int P2^2 / (m^2 int p^2)
J = 2 * pint(pmul(P2, P2), 0, 2) / (m * m * I2)
mpmath.mp.dps = 50
results["J(v)"] = mpmath.mpf(J.numerator) / J.denominator
mpmath.mp.dps = 15
assert Fr(72388, 100000) < J < Fr(72389, 100000)

# P3 on [0,1]: s in [-1,t] uses P2(t-s); s in [t,1] uses P2(s-t)
P3a = padd(conv_piece(p, P2, (Fr(-1), Fr(0)), (Fr(0), Fr(1)), +1),
           conv_piece(p, P2, (Fr(0), Fr(1)), (Fr(1), Fr(0)), -1))
# P3 on [1,3]: s in [t-2, 1] uses P2(t-s)
P3b = conv_piece(p, P2, (Fr(-2), Fr(1)), (Fr(1), Fr(0)), +1)
# consistency: continuity at t = 1 and total mass m^3
assert peval(P3a, 1) == peval(P3b, 1)
assert 2 * (pint(P3a, 0, 1) + pint(P3b, 1, 3)) == m**3
# second identity for J: int v T_v dx = int p P3 dt / (m^4 r) must equal J
assert 2 * pint(pmul(p, P3a), 0, 1) / m**4 / r == J

# residual R(t) = T_v(rt) - J (1 + v(rt)) / 2 on [0,1]
Rres = padd(pscale(P3a, 1 / (m**3 * r)),
            padd([-J / 2], pscale(p, -J / (2 * m * r))))
eps_rig = sup_abs(Rres, 0, 1)
results["rigorous sup|residual| on support (Bernstein, depth 3)"] = float(eps_rig)
assert eps_rig < Fr(2, 10**18)
# a fine float scan of the residual (diagnostic only)
mpmath.mp.dps = 60
Rf = [mpmath.mpf(c.numerator) / c.denominator for c in Rres]
scan = max(abs(mpmath.polyval(Rf[::-1], mpmath.mpf(k) / 4000)) for k in range(4001))
results["scanned max|residual| (diagnostic)"] = scan

# ||v + x v'||^2 = int ((t p)')^2 dt / (m^2 r)
tp = [Fr(0)] + p
dil = pint(pmul(pderiv(tp), pderiv(tp)), -1, 1) / (m * m * r)
assert dil < Fr(111, 100) ** 2
results["||v+xv'||"] = float(dil) ** .5

# ------------------------------------------------- trace estimate for (5)
L = Fr(3, 2)
# B = int (L - |x|)_+ A(x) dx, A(rt) = P2(t)/(m^2 r); 2r < L
B = 2 * r * pint(pmul(P2, [L, -r]), 0, 2) / (m * m * r)
# C = int_{-L/2}^{L/2} T_v = 2 r [int_0^1 P3a + int_1^{L/(2r)} P3b] / (m^3 r)
assert 1 < L / (2 * r) < 3
C = 2 * (pint(P3a, 0, 1) + pint(P3b, 1, L / (2 * r))) / m**3
trace = L / 2 + Fr(1, 4) - B / L - (J - 2 * C / L + B / L**2) / (1 - 1 / L)
results["trace remainder"] = float(trace)
assert 0 < trace < Fr(1, 100)

# ------------------------------------------------- the enclosure of c*(2,1)
# The paper uses the rounded residual bound EPS = 1.15e-47 >= eps_rig.
EPS = Fr(115, 10**49)
assert eps_rig <= EPS
# quadratic bound (6): J - 6(.183)^2 - 4(.183)(.117) - (.117)^2 > kappa = 0.42
kappa = Fr(42, 100)
assert J - 6 * Fr(183, 1000)**2 - 4 * Fr(183, 1000) * Fr(117, 1000) - Fr(117, 1000)**2 > kappa
# (7): ||u - v||_2 <= 4 EPS sqrt(L) / kappa  and  j - J(v) <= 4 L EPS^2 / kappa
dist2 = (4 * EPS / kappa) ** 2 * L          # square of 4 EPS sqrt(L)/kappa
assert dist2 < Fr(14, 10**47) ** 2
results["||u - v||_2 <"] = "1.4e-46"
gap = 4 * L * EPS**2 / kappa
assert gap < Fr(19, 10**94)
results["j - J(v) <= 4 L EPS^2/kappa ="] = float(gap)
hi_c = 1 / (2 * J * J)
lo_c = 1 / (2 * (J + gap)**2)
# the imbalance exclusion uses the witness value 0.954187 > c*(2,1)
assert hi_c < Fr(954175, 10**6) < Fr(954187, 10**6)
mpmath.mp.dps = 110
results["1/(2J(v)^2)  (upper end, exact rational shown to 100 places)"] = mpmath.nstr(mpmath.mpf(hi_c.numerator) / hi_c.denominator, 100)
results["1/(2(J(v)+gap)^2)  (lower end)"] = mpmath.nstr(mpmath.mpf(lo_c.numerator) / lo_c.denominator, 100)
# number of decimal places on which both ends agree (floor agreement)
k = 30
while True:
    a_ = (10**(k + 1) * lo_c.numerator) // lo_c.denominator
    b_ = (10**(k + 1) * hi_c.numerator) // hi_c.denominator
    if a_ != b_:
        break
    k += 1
results["certified decimal places (floor agreement)"] = k
common = (10**k * lo_c.numerator) // lo_c.denominator
results["certified digits"] = "0." + str(common).zfill(k)
# outward-rounded endpoints with ND decimals: lower end DOWN, upper end UP
ND = k + 2
lo_out = (10**ND * lo_c.numerator) // lo_c.denominator             # floor
hi_out = -((-10**ND * hi_c.numerator) // hi_c.denominator)         # ceiling
assert Fr(lo_out, 10**ND) <= lo_c < hi_c <= Fr(hi_out, 10**ND)
results[f"outward-rounded lower end ({ND} places)"] = "0." + str(lo_out).zfill(ND)
results[f"outward-rounded upper end ({ND} places)"] = "0." + str(hi_out).zfill(ND)
results["width of enclosure"] = float(hi_c - lo_c)
# the 92-digit string printed in the paper
PAPER = ("954174469321769313366388846153986022057541432583017812433322849979368785387599314309504125")
if "--trial" not in sys.argv:
    assert k >= len(PAPER) and str(common).zfill(k)[:len(PAPER)] == PAPER

# --------------------------------------- Fourier constants with mpmath.iv
iv.dps = 40
P = Fr(206, 100)
z = iv.mpf('1.914')
s, c = iv.sin(z), iv.cos(z)
bI = (s - z * c) / iv.pi
qI = (z / 2 - 3 * s * c / 2 + z * c * c) / iv.pi


def to_fr(x):
    """Exact rational value of an mpf (sign handled explicitly)."""
    sign, man, exp, _ = mpmath.mpf(x)._mpf_
    val = Fr(man) * Fr(2) ** exp
    return -val if sign else val


bl, bh = to_fr(bI.a), to_fr(bI.b)
ql, qh = to_fr(qI.a), to_fr(qI.b)
cl, ch = to_fr(c.a), to_fr(c.b)
assert bl > Fr(504, 1000)
Xc = ch + (bh * P + qh / bl) / 2          # cap constant term (U = 1)
assert Xc < Fr(703358, 10**6)
assert Fr(519903, 10**6) < bl * P / 2 and bh * P / 2 < Fr(519904, 10**6)
results["cap constant c+(Pb+q/b)/2"] = float(Xc)

# cosine moment of v: int v cos(2 pi x / P) = (1/m) int_{-1}^1 p(t) cos(kappa t) dt,
# kappa = 2 pi r / P.  Taylor series with Lagrange remainder in interval arithmetic.
kap = 2 * iv.pi * iv.mpf(r.numerator) / iv.mpf(r.denominator) / iv.mpf('2.06')
mom = [pint([Fr(0)] * n + p, -1, 1) / m for n in range(0, 61)]
tot = iv.mpf(0)
for n in range(0, 60, 2):
    tot += (-1) ** (n // 2) * kap ** n / mpmath.factorial(n) * iv.mpf(mom[n].numerator) / iv.mpf(mom[n].denominator)
# remainder: |cos tail| <= kap^60/60! and v is a probability density
tail = kap ** 60 / mpmath.factorial(60)
tot = tot + iv.mpf([-1, 1]) * tail
cosmom_lo = to_fr(tot.a)
# ||W - v||^2 = ||W||^2 + 1 - 2<W,v>,  ||W||^2 = q/(P b^2), <W,v> = int v h/(P b) >= (cosmom - c)/(P b)
assert cosmom_lo - ch > 0
Wv2 = qh / (P * bl * bl) + 1 - 2 * (cosmom_lo - ch) / (P * bh)
results["||W-v|| upper"] = float(Wv2) ** .5
assert Wv2 < Fr(4, 1000) ** 2

for k_, v_ in results.items():
    print(f"{k_:55s} {v_}")
print("ALL ASSERTIONS PASSED")
