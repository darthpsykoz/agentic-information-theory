"""Exact checks of the localization, scale-detection, quadratic-bound and
iteration constants of the paper, for the trial density in trial_degree42.txt.

Polynomial sign conditions on intervals are decided exactly with sympy's
Sturm-sequence root counting (Poly.count_roots) plus exact endpoint values.
Transcendental constants use mpmath interval arithmetic (mpmath.iv).
Facts about v itself (J(v), r, residual, trace remainder, Fourier cap
constants) are certified in certify_trial.py; the numerical inputs taken from
there are the rational bounds .72388 < J(v) < .72389, .629 < r < .630 and
||u - v||_2 < 1.4e-46.

Run:  python3 -I certify_scale_localization.py     (needs sympy, mpmath; ~30 s)
"""
from fractions import Fraction as Fr
import sys
from math import comb

import sympy as sp
from mpmath import iv

R_ = sp.Rational


def positive_on(expr, var, a, b):
    """Exact: expr > 0 on the closed interval [a, b] (expr polynomial)."""
    P = sp.Poly(sp.expand(expr), var)
    if P.count_roots(a, b) != 0:
        return False
    return P.eval(a) > 0 and P.eval(b) > 0


def poly_min_max(expr, var, a, b):
    P = sp.Poly(sp.expand(expr), var)
    crit = [rt for rt in sp.Poly(P.diff(var), var).real_roots()
            if a <= rt <= b]
    vals = [P.eval(a), P.eval(b)] + [P.eval(c) for c in crit]
    return min(vals, key=lambda v: float(v)), max(vals, key=lambda v: float(v))


x, t, w, e = sp.symbols('x t w e')

# ---------------------------------------------------------------- the trial v
import os
TRIAL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "trial_degree42.txt")
if "--trial" in sys.argv:
    TRIAL = sys.argv[sys.argv.index("--trial") + 1]
_lines = [ln.strip() for ln in open(TRIAL)]
DEN = int(_lines[0].split("10^")[1])
COEFF = [int(ln) for ln in _lines[1:] if ln]
p_t = sum(R_(c, 10**DEN) * t**(2 * i) for i, c in enumerate(COEFF))
m = sp.integrate(p_t, (t, -1, 1))
r = sp.integrate(p_t**2, (t, -1, 1)) / m**2
v_x = sp.expand(p_t.subs(t, x / r) / (m * r))
assert sp.integrate(v_x, (x, -r, r)) == 1
assert sp.integrate(v_x**2, (x, -r, r)) == 1
mu = [sp.integrate(x**k * v_x, (x, -r, r)) for k in range(11)]

# ---------------------------------------------------------------- D and tests
dcoef = [975883, -7732474, 13615983, -10062217, 3407775, -437435]
D_x = sum(R_(c, 10**6) * x**(2 * i) for i, c in enumerate(dcoef))
Rad = R_(155, 100)
L = R_(3, 2)
normD2 = sp.integrate(D_x**2, (x, -Rad, Rad))
print("||D||^2 =", float(normD2))
assert normD2 < R_(591, 1000)

# Support check: for x in I and y in supp v, |x - y| <= 3/4 + r < 1.55 * s_min
smin = R_(40, 41)
assert R_(3, 4) + r < Rad * smin
assert 2 * R_(3, 4) < Rad * smin          # supp (q*q) for q on I

# m_v(s) = <D_s, v*v> = sum_i d_i w^i E (X+Y)^i, X,Y iid v (computed from the
# moments of v).
dd = {2 * i: R_(c, 10**6) for i, c in enumerate(dcoef)}
mv = 0
for i, di in dd.items():
    Emom = sum(comb(i, j) * mu[j] * mu[i - j] for j in range(i + 1))
    mv += di * w**i * Emom
# d m / ds with w = 1/s:  dm/ds = -w^2 dm/dw
slope = sp.expand(-w**2 * sp.diff(mv, w))
lo_w, hi_w = R_(40, 41), R_(40, 39)
smin_, smax_ = poly_min_max(slope - (R_(289, 1000) + R_(3, 10) * w), w, lo_w, hi_w)
print("min over w' of slope - (.589 + .3(w'-1)) =", float(smin_))
assert positive_on(slope - (R_(289, 1000) + R_(3, 10) * w), w, lo_w, hi_w)

# Projection error ||D_s*v - alpha v - beta||^2 on I = [-3/4, 3/4]
K = 0
for i, di in dd.items():
    K += di * w**i * sum(comb(i, j) * x**j * (-1)**(i - j) * mu[i - j]
                         for j in range(i + 1))
K = sp.expand(K)
alpha = R_(984, 1000) - R_(400, 1000) * w
beta = -R_(62, 1000) - R_(160, 1000) * w
err = (sp.integrate(sp.expand((K - beta)**2), (x, -L / 2, L / 2))
       - 2 * alpha * sp.integrate(sp.expand((K - beta) * v_x), (x, -r, r))
       + alpha**2)
err = sp.expand(err)
emin, emax = poly_min_max(err, w, lo_w, hi_w)
print("max over w' of projection error =", float(emax) ** .5)
assert positive_on(R_(26, 1000)**2 - err, w, lo_w, hi_w)
# alpha range used in (10)
assert all(abs(alpha.subs(w, ww)) < R_(6, 10) for ww in (lo_w, hi_w))

# ------------------------------------------------- Fourier gap polynomial in e
P = R_(206, 100)
X = R_(703358, 10**6) + R_(519904, 10**6) * e
Y = R_(703358, 10**6) - R_(519903, 10**6) * e
S = (P * (1 + e) - 1) / 2
Rr = (P * (1 - e) - 1) / 2
Jlo = R_(72388, 100000)
gap = X**2 * Y**2 + (S - X**2) * (Rr - Y**2) - (P * Jlo * (1 - R_(3, 2) * e**2) - 1) / 2
gmin, gmax = poly_min_max(gap, e, 0, R_(1, 40))
print("max gap on e in [0,1/40] =", float(gmax))
assert positive_on(R_(86, 100000) - gap, e, 0, R_(1, 40))
assert positive_on(S - X**2, e, 0, R_(1, 40))
assert positive_on(Rr - Y**2, e, 0, R_(1, 40))

# ------------------------------------------------- support length bound
# For e in [0, 1/40): w = V^2/(U^2+V^2), M >= Jlo (1 - 1.5 e^2).
Mlo = Jlo * (1 - R_(3, 2) * e**2)
U, V = 1 + e, 1 - e
wt = V**2 / (U**2 + V**2)
Lf = (1 / Mlo - wt / U) / (1 - wt)
Lg = (1 / Mlo - (1 - wt) / V) / wt
worst = max(max(float(Lf.subs(e, R_(k, 40000))), float(Lg.subs(e, R_(k, 40000))))
            for k in range(0, 1001))
print("max support-length bound over e grid =", worst)
# rigorous: numerators of 2.06 - Lf, 2.06 - Lg as polynomials in e are positive
for Lx in (Lf, Lg):
    num, den = sp.fraction(sp.together(P - Lx))
    assert positive_on(num * den, e, 0, R_(1, 40))   # sign(num/den) = sign(num*den)

# ------------------------------------------------- the .73 radius bound
iv.dps = 30
cosval = iv.cos(2 * iv.pi * iv.mpf('0.73') / iv.mpf('2.06'))
print("cos(2 pi .73/2.06) in", cosval)
assert cosval.b < -0.60
a0 = R_(688, 1000)
tailE = R_(556, 1000) - a0**2
assert tailE < R_(84, 1000)
# (f*g*g)(.73) <= (1 + 2 cos * f1 g1^2 + 2 tail) / P with f1, g1 >= .688,
# tail <= sup_{k>=2}|f_k| * sum_{k>=2} g_k^2 <= sqrt(.084) * .084
val = (1 - 2 * R_(6, 10) * a0**3 + 2 * sp.sqrt(R_(84, 1000))**3) / P
print("(f*g*g)(.73) <=", float(val))
assert val < R_(33, 100)
assert Jlo * (1 - R_(3, 2) / 1600) * R_(475, 1000) > R_(34, 100)
assert R_(73, 100) * R_(1025, 1000) < R_(3, 4)

# ------------------------------------------------- scalar chain for (11)
# M <= j - .21(U a^2 + V b^2) - 2e<D,Z> + 2 e^2 ||D||^2 and
# <D,Z> >= 2(.588) e - .054(a+b) - 1.6(a^2+b^2), e < 1/40, U, V >= .975
a_, b_ = sp.symbols('a b', nonnegative=True)
quad_e2 = -2 * 2 * R_(588, 1000) + 2 * R_(591, 1000)          # coefficient of e^2
quad_ab = R_(42, 100) * R_(975, 1000) / 2 - 2 * R_(16, 10) / 40  # >= this
lin = 2 * R_(54, 1000)
jmax = R_(724, 1000)
c_e = -(quad_e2) - R_(3, 2) * jmax       # remaining e^2 coefficient after j(1-1.5e^2)
print("e^2 margin", float(c_e), " a^2+b^2 coeff", float(quad_ab), " cross", float(lin))
assert c_e > R_(8, 100) and quad_ab > R_(12, 100)
# negative definiteness of -c e^2 + lin e (a+b) - q (a^2+b^2) with a^2+b^2 >= (a+b)^2/2
assert lin**2 < 4 * R_(8, 100) * (R_(12, 100) / 2)
# (10): |alpha| + sqrt(1.025 * .591 * 1.5) < 1.6
assert R_(6, 10) + sp.sqrt(R_(1025, 1000) * R_(591, 1000) * L) < R_(16, 10)

# ------------------------------------------------- transfer from v to u
delta = R_(14, 10**47)                 # ||u - v||_2 (certify_trial.py)
sqL = sp.sqrt(L)
# |m_u'(s) - m_v'(s)| <= sup_{|y|<=1.5, s in [.975,1.025]} |y D'(y/s)/s^2| * ||u*u - v*v||_1
# with ||u*u - v*v||_1 <= 2 ||u - v||_1 <= 2 sqrt(L) delta.  Crude multiplier bound:
Dp = sp.diff(D_x, x)
mult = sum(abs(cf) * (R_(3, 2) / R_(39, 40))**k for (k,), cf in sp.Poly(Dp, x).terms())
mult = mult * R_(3, 2) / R_(39, 40)**2
assert mult < 2400
transfer_slope = mult * 2 * sqL * delta
assert transfer_slope < R_(1, 1000)            # slope .589 -> .588
# projection error transfer: (sqrt(1.025)||D|| sqrt(L) + |alpha|) delta < .001
assert (sp.sqrt(R_(1025, 1000) * R_(591, 1000)) * sqL + R_(6, 10)) * delta < R_(1, 1000)
print("multiplier bound", float(mult), "; transfer costs negligible")

# ------------------------------------------------- quadratic bound constants
assert sp.sqrt(3) / 2 < R_(867, 1000)
assert R_(1, 10) + R_(867, 1000) * R_(95, 1000) + 3 * delta < R_(183, 1000)
assert sqL * R_(95, 1000) < R_(117, 1000)
assert 1 - R_(1, 3) == R_(2, 3) and 1 - 1 / L == R_(1, 3)
# localization: ||f - W|| from the cap gap .00163 and Pb/2 > .519903
assert R_(86, 100000) / R_(53, 100) < R_(163, 100000)
assert R_(163, 100000) / R_(519903, 10**6) < R_(565, 10000)**2
assert 2 * R_(688, 1000) * (2 * R_(688, 1000)**2 - R_(556, 1000)) > R_(53, 100)
assert R_(703358, 10**6) - R_(519903, 10**6) / 40 - R_(2, 1000) >= R_(688, 1000)
dil = R_(111, 100) * R_(1, 40) / sp.sqrt(R_(975, 1000))
tot = (R_(565, 10000) + R_(4, 1000) + dil) / sp.sqrt(R_(975, 1000))
print("||F - v|| <", float(tot))
assert tot < R_(9, 100)
assert R_(9, 100) + delta < R_(95, 1000)
# the e-range: U/V < 1.05 with U + V = 2 gives e < 1/41 < 1/40
assert R_(105, 100) * (1 - R_(1, 40)) < 1 + R_(1, 40)
# w = V^2/(U^2+V^2) >= .475 for e <= 1/40
assert R_(39, 40)**2 / (R_(41, 40)**2 + R_(39, 40)**2) > R_(475, 1000)

# ------------------------------------------------- iteration constants
jlo = R_(72388, 100000)
a0 = R_(1, 1000)
c1 = R_(1, 10) + R_(867, 1000) * a0 + 3 * delta            # ||u*h|| <= c1 a
assert c1 <= R_(101, 1000)
first = 4 / jlo * (3 * R_(101, 1000) + 3 * sqL * a0 + L * a0**2)
assert first <= 2
c2 = R_(1, 10) + R_(867, 1000) * 2 * a0 + 3 * delta        # ||u*k|| <= c2 b'
assert c2 <= R_(102, 1000)
second = 4 / jlo * (3 * R_(101, 1000) * R_(102, 1000) + 3 * sqL * a0 + L * a0**2)
print("iteration contraction factor <=", float(second))
assert second < R_(2, 10)
print("ALL ASSERTIONS PASSED")
