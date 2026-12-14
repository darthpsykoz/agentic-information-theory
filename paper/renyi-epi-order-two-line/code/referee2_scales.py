#!/usr/bin/env python3
"""Independent Pass-2 referee check of Lemma 7(f)-(g) and of the scalar chains.

Written from scratch by the Pass-2 referee; shares no code with certify_*.py.
Method: exact rational polynomials (python-flint fmpq_poly) bounded on many
subintervals by an exact Taylor-shift bound |P(c+hy)| <= sum |coeffs| (y in [-1,1]),
plus arb ball arithmetic for the rational functions.  (The drafter used Sturm
sequences; this is a different decision procedure.)

Run: python3 -I referee2_scales.py
"""
import os
from fractions import Fraction as Fr
from math import comb
from flint import fmpq, fmpq_poly, arb, ctx

ctx.prec = 300
HERE = os.path.dirname(os.path.abspath(__file__))
F = fmpq

def load_trial():
    ns = [int(l) for l in open(os.path.join(HERE, "trial_degree42.txt"))
          if l.strip() and not l.startswith("#")]
    co = [F(0)] * 43
    for i, n in enumerate(ns):
        co[2 * i] = F(n, 10**60)
    return fmpq_poly(co)

def integ(P, a, b):
    Q = P.integral(); return Q(b) - Q(a)

def poly_max(P, lo, hi, n=400):
    """rigorous upper bound of P on [lo,hi] (exact rationals)."""
    best = None
    for i in range(n):
        a = lo + (hi - lo) * F(i, n); b = lo + (hi - lo) * F(i + 1, n)
        c = (a + b) / 2; h = (b - a) / 2
        Ps = P(fmpq_poly([c, h])).coeffs()
        ub = Ps[0] + sum(abs(x) for x in Ps[1:]) if Ps else F(0)
        best = ub if best is None or ub > best else best
    return best

def fl(q): return float(Fr(int(q.p), int(q.q)))

E = fmpq_poly([0, 1])
Lam = F(206, 100)
X = F(703358, 10**6) + F(519904, 10**6) * E
Y = F(703358, 10**6) - F(519903, 10**6) * E
S = (Lam * (1 + E) - 1) / 2
R = (Lam * (1 - E) - 1) / 2
H = X * X * Y * Y + (S - X * X) * (R - Y * Y)
Me = F(72388, 100000) * (1 - F(3, 2) * E * E)
e1 = F(1, 40)
gap = poly_max(H - (Lam * Me - 1) / 2, F(0), e1)
print("max_e H_e - (Lam M_e - 1)/2 <=", fl(gap))
assert gap < F(86, 100000)
assert poly_max(X * X - S, F(0), e1) < 0 and poly_max(Y * Y - R, F(0), e1) < 0
# support-length bounds (rational functions) by arb on subintervals
worst = arb(0)
for i in range(400):
    e = arb(F(i, 16000).p) / arb(F(i, 16000).q)
    e = e.union(arb(F(i + 1, 16000).p) / arb(F(i + 1, 16000).q))
    M = arb("0.72388") * (1 - arb(1.5) * e * e)
    om = (1 - e) ** 2 / ((1 + e) ** 2 + (1 - e) ** 2)
    l1 = (1 / M - om / (1 + e)) / (1 - om)
    l2 = (1 / M - (1 - om) / (1 - e)) / om
    assert l1 < arb("2.06") and l2 < arb("2.06")
    worst = max(worst.upper(), l1.upper(), l2.upper())
print("support-length bounds <=", worst)

# ----- Lemma 7(g)
p = load_trial()
T = fmpq_poly([0, 1])
m = integ(p, -1, 1); r = integ(p * p, -1, 1) / (m * m)
nu = [r ** k * integ(p * T ** k, -1, 1) / m for k in range(12)]   # moments of v
d = [F(x, 10**6) for x in (975883, -7732474, 13615983, -10062217, 3407775, -437435)]
Dp = fmpq_poly(sum(([d[i], 0] for i in range(6)), [])[:-1])
lim = F(155, 100)
D2 = integ(Dp * Dp, -lim, lim)
print("||D||^2 =", fl(D2)); assert D2 < F(591, 1000)
mu = [sum(comb(2 * i, k) * nu[k] * nu[2 * i - k] for k in range(2 * i + 1)) for i in range(6)]
W = fmpq_poly([0, 1])   # w = 1/s
slope = fmpq_poly([0])
for i in range(1, 6):
    slope += -2 * i * d[i] * mu[i] * W ** (2 * i + 1)
wlo, whi = 1 / F(1025, 1000), 1 / F(975, 1000)
smin = -poly_max(-(slope - F(589, 1000) - F(3, 10) * (W - 1)), wlo, whi)
print("min_s m_v'(s) - .589 - .3(1/s-1) >=", fl(smin)); assert smin > 0
# projection error ||D_s*v - lam v - mu||^2_{L2(I)} as polynomial in w
# (D_s*v)(x) = sum_i d_i w^{2i} sum_k C(2i,k) x^{2i-k} (-1)^k nu_k   (polynomial: |x-y|<=1.38<1.511)
G = {}  # G[j] = coefficient polynomial in w of x^j
for i in range(6):
    for k in range(2 * i + 1):
        j = 2 * i - k
        G[j] = G.get(j, fmpq_poly([0])) + d[i] * comb(2 * i, k) * (-1) ** k * nu[k] * W ** (2 * i)
lam = F(984, 1000) - F(4, 10) * W
muw = -F(62, 1000) - F(16, 100) * W
G[0] = G[0] - muw
half = F(3, 4)
# int_I x^j dx
ix = lambda j: 0 if j % 2 else 2 * half ** (j + 1) / (j + 1)
GG = fmpq_poly([0]); Gv = fmpq_poly([0])
for j1, c1 in G.items():
    Gv += c1 * nu[j1]
    for j2, c2 in G.items():
        GG += c1 * c2 * ix(j1 + j2)
Err = GG - 2 * lam * Gv + lam * lam * 1   # int v^2 = 1
emax = poly_max(Err, wlo, whi)
print("max projection error <=", fl(emax) ** 0.5); assert emax < F(26, 1000) ** 2
# multiplier |y D'(y/s)|/s^2 <= sup_{z<=1.5/0.975} |z D'(z)| / 0.975
zD = T * Dp.derivative()
zmax = max(poly_max(zD, F(0), F(15, 10) / F(975, 1000)), poly_max(-zD, F(0), F(15, 10) / F(975, 1000)))
print("multiplier bound <=", fl(zmax / F(975, 1000))); assert zmax / F(975, 1000) < 2400

# ----- scalar chains (exact rationals / arb)
sq = lambda x: arb(fl(x)).sqrt() if False else arb(x.p).sqrt() / arb(x.q).sqrt()
L = F(3, 2)
# Lemma 9
dH = 2 * F(688, 1000) * (2 * F(688, 1000) ** 2 - F(556, 1000)); assert dH > F(53, 100)
assert S(e1) < F(556, 1000)
assert Y(e1) - F(2, 1000) >= F(688, 1000)
assert F(86, 100000) / F(53, 100) < F(163, 100000)
assert (F(163, 100000) / F(519903, 10**6)) < F(565, 10000) ** 2
assert F(556, 1000) - F(688, 1000) ** 2 < F(84, 1000)
v73 = (1 - 2 * arb("0.60") * arb("0.688") ** 3 + 2 * arb("0.084") ** 1.5) / arb("2.06")
assert v73 < arb("0.33")
assert F(475, 1000) * F(72388, 100000) * (1 - F(3, 2) * e1 ** 2) > F(34, 100)
om = (1 - e1) ** 2 / ((1 + e1) ** 2 + (1 - e1) ** 2); assert om >= F(475, 1000)
assert F(73, 100) * F(1025, 1000) < F(7483, 10000)
assert arb("1.11") * arb("0.025") / arb("0.975").sqrt() < arb("0.0282")
assert (arb("0.0565") + arb("0.004") + arb("0.0282")) / arb("0.975").sqrt() < arb("0.09")
# (1-e^2)/sqrt(1+e^2) >= 1 - 1.5 e^2  <=>  (1-e^2)^2 >= (1-1.5e^2)^2 (1+e^2)  for e<=1/40
assert (1 - F(3, 2) * E * E) ** 2 * (1 + E * E) - (1 - E * E) ** 2 == fmpq_poly([0, 0, 0, 0, F(-7, 4), 0, F(9, 4)])  # = e^4(9e^2/4 - 7/4) <= 0
# Lemma 11
assert arb(3).sqrt() + arb(L.p / L.q if False else 1.5).sqrt() < 3
assert F(1, 10) + F(867, 1000) * F(95, 1000) + 3 * F(1, 10**40) < F(183, 1000)
assert arb(1.5).sqrt() * arb("0.095") <= arb("0.117")
kap = F(72388, 100000) - 6 * F(183, 1000) ** 2 - 4 * F(183, 1000) * F(117, 1000) - F(117, 1000) ** 2
print("kappa margin", fl(kap)); assert kap > F(42, 100)
# Prop 1
a_ub = 4 * F(115, 10**49) * arb(1.5).sqrt() / arb("0.42"); assert a_ub < arb("1.4e-46")
# Lemma 12
assert arb("1.55") * arb("0.975") > arb("1.5")
assert 4800 * arb(1.5).sqrt() * arb("1.4e-46") < arb("1e-3")
assert (arb("1.025") * arb("0.591")).sqrt() * arb(1.5).sqrt() + arb("0.6") < 10 and \
       ((arb("1.025") * arb("0.591")).sqrt() * arb(1.5).sqrt() + arb("0.6")) * arb("1.4e-46") < arb("1e-3")
for s in (arb("0.975"), arb("1.025")):
    lam_s = arb("0.984") - arb("0.4") / s; assert abs(lam_s) < arb("0.6")
assert (arb("1.025") * arb("0.591") * arb(1.5)).sqrt() < 1
# Prop 2: coefficients
assert F(42, 100) * F(975, 1000) / 2 == F(20475, 100000)
# ||Z||^2 >= 4e<D,Z> - 4e^2||D||^2 with <D,Z> >= 1.176e - .054(a+b) - 1.6(a^2+b^2), ||D||^2<.591
assert (4 * F(1176, 1000) - 4 * F(591, 1000)) / 2 == F(117, 100)
assert F(3, 2) * F(724, 1000) + F(8, 100) <= F(117, 100)
assert F(20475, 100000) - F(32, 10) * e1 >= F(12, 100)
assert F(108, 1000) ** 2 < 4 * F(8, 100) * F(6, 100)
# Theorem 3 contraction
j_lo = F(72388, 100000)
assert F(1, 10) + F(867, 1000) * F(1, 1000) + 3 * F(1, 10**40) <= F(101, 1000)
b1 = 4 / arb(j_lo.p / 1) * arb(j_lo.q) * (3 * arb("0.101") + 3 * arb(1.5).sqrt() * arb("1e-3") + arb(1.5) * arb("1e-6"))
assert b1 < 2
assert F(1, 10) + F(867, 1000) * F(2, 1000) + 3 * F(1, 10**40) <= F(102, 1000)
con = 4 / (arb(j_lo.p) / arb(j_lo.q)) * (3 * arb("0.101") * arb("0.102") + 3 * arb(1.5).sqrt() * arb("1e-3") + arb(1.5) * arb("1e-6"))
print("contraction factor <=", con.upper()); assert con < arb("0.192")
print("ALL REFEREE-2 SCALE/LOCALIZATION CHECKS PASSED")
