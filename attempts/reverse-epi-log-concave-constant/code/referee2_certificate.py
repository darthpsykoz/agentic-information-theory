"""Referee-2 independent check of the scalar step (3) of 2026-12-13-codex-scheduled.md.

Derives the polynomial from inequality (3) with sympy (not from the target's script),
then certifies positivity with exact rational Bernstein coefficients on a domain split
that differs from the target's, and finally compares the true (logarithmic) form of (3)
on a dense float grid.

Run with a Python that has sympy:  python referee2_certificate.py
"""
from fractions import Fraction as Fr
from math import comb
import sympy as sp

y, X, u, v = sp.symbols('y x u v')
r = 1 + y
L = (r + 2) / 3
d = 1 - X**2 / 9
c = (1 - X) * d          # t*r at the endpoint s = r/d, since t=(1-x)/s=(1-x)d/r
A0 = r**2 + d**2
B0 = 2 * L**2 * d**2
# (3) at s=r/d:  1 + log(A0/B0) >= (r + (1-L^2) c/(r+c)) / L.
# Lower bound log z >= 2(z-1)/(z+1) (z>=1) turns LHS into (3A0-B0)/(A0+B0).
lhs_rat = (3 * A0 - B0) / (A0 + B0)
rhs = (r + (1 - L**2) * c / (r + c)) / L
P = sp.expand(sp.cancel((lhs_rat - rhs) * (A0 + B0) * L * (r + c)))
P = sp.Poly(P, y, X)

# sanity: A0 >= B0 on the domain  <=>  r^2 >= d^2 (2L^2-1);  check 7r^2-8r+1 = (7r-1)(r-1)
assert sp.expand(9 * (r**2 - (2 * L**2 - 1)) - (7 * r - 1) * (r - 1)) == 0

# low-order structure at the origin
coeffs = dict(P.terms())
print('constant, linear terms:', coeffs.get((0, 0), 0), coeffs.get((1, 0), 0), coeffs.get((0, 1), 0))
q = [coeffs.get((2, 0), 0), coeffs.get((1, 1), 0), coeffs.get((0, 2), 0)]
print('quadratic part  a*y^2 + b*y*x + c*x^2 :', q, ' disc b^2-4ac =', q[1]**2 - 4 * q[0] * q[2])


def bernstein_min(expr, order_u):
    """Exact tensor Bernstein coefficients of expr(u,v)/u^order_u on [0,1]^2."""
    pp = sp.Poly(sp.expand(expr), u, v)
    terms = {}
    for (i, j), a in pp.terms():
        assert i >= order_u, 'not divisible'
        terms[(i - order_u, j)] = Fr(int(sp.numer(a)), int(sp.denom(a)))
    n = max(i for i, j in terms)
    m = max(j for i, j in terms)
    best = None
    for a in range(n + 1):
        for b in range(m + 1):
            s = sum(cf * Fr(comb(a, i), comb(n, i)) * Fr(comb(b, j), comb(m, j))
                    for (i, j), cf in terms.items() if i <= a and j <= b)
            best = s if best is None or s < best else best
    return (n, m), best


Pexpr = P.as_expr()
k = sp.Rational(27, 100)       # x <= 1 - 2/e < 27/100
# Split different from the target: corner triangles of side 1/5, then strips.
h = sp.Rational(1, 5)
pieces = [
    ('tri x<=y<=1/5', {y: h * u, X: h * u * v}, 2),
    ('tri y<=x<=1/5', {y: h * u * v, X: h * u}, 2),
    ('y in[0,1/5], x in[1/5,k]', {y: h * u, X: h + (k - h) * v}, 0),
]
cuts = [h, sp.Rational(1, 2), sp.Rational(3, 4), 1, sp.Rational(5, 4)]
for lo, hi in zip(cuts, cuts[1:]):
    pieces.append((f'y in[{lo},{hi}], x in[0,k]', {y: lo + (hi - lo) * u, X: k * v}, 0))
allpos = True
for name, sub, order in pieces:
    deg, mn = bernstein_min(Pexpr.subs(sub, simultaneous=True), order)
    print(f'{name:28s} deg={deg} min Bernstein coeff = {float(mn):.6g}')
    allpos &= mn > 0
print('ALL BERNSTEIN COEFFICIENTS POSITIVE:', allpos)

# Float comparison of the true log form of (3) and of P on a dense grid
import numpy as np
fP = sp.lambdify((y, X), Pexpr, 'numpy')
YY, XX = np.meshgrid(np.linspace(0, 1.25, 1251), np.linspace(0, 0.27, 271))
rr = 1 + YY; LL = (rr + 2) / 3; dd = 1 - XX**2 / 9; cc = (1 - XX) * dd
gap3 = 1 + np.log((rr**2 + dd**2) / (2 * LL**2 * dd**2)) - (rr + (1 - LL**2) * cc / (rr + cc)) / LL
mask = (YY**2 + XX**2) > 1e-6
print('min over grid of gap(3)/(y^2+x^2):', float((gap3[mask] / (YY[mask]**2 + XX[mask]**2)).min()))
print('min over grid of P/(y^2+x^2):', float((fP(YY, XX)[mask] / (YY[mask]**2 + XX[mask]**2)).min()))
# Also the s-monotonicity constant (L^2-1)/(4L) at L=17/12
Lm = sp.Rational(17, 12)
print('max RHS slope in log s (L^2-1)/(4L) =', (Lm**2 - 1) / (4 * Lm), float((Lm**2 - 1) / (4 * Lm)))
