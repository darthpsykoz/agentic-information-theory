"""Independent referee check of the scale-detection, Fourier-localization and
scalar steps of the 2026-12-14 order-two attempt.

Written from scratch; it does not import order_two.py.  Polynomial sign
conditions on intervals are decided EXACTLY with sympy's Sturm-sequence root
counting (Poly.count_roots) plus one exact evaluation, not with Bernstein
bounds as in the attempt.  Transcendental constants use mpmath.iv.

Run:  python3 -I referee_scale_test.py     (needs sympy, mpmath; ~20 s)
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
COEFF = [
    10**24, -1413466268442299147016398, 504474341208190397271366,
    -102272195835815280977123, 12200581704897906495865,
    -991583432664012847078, 57561167336429452617, -2520012789509456088,
    85941079556764057, -2349586388864954, 52617692712870,
    -982982736028, 15550185589, -210984695,
]
DEN = 24
if "--trial" in sys.argv:
    # alternative trial written by referee_search_trial.py
    _lines = [ln.strip() for ln in open(sys.argv[sys.argv.index("--trial") + 1])]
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

# m_v(s) = <D_s, v*v> = sum_i d_i w^i E (X+Y)^i, X,Y iid v (a different
# route from the attempt's K_i moments).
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
print("ALL ASSERTIONS PASSED")
