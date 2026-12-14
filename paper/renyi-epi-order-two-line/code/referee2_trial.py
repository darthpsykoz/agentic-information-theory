#!/usr/bin/env python3
"""Independent Pass-2 referee re-certification of the trial-density facts.

Written from scratch by the Pass-2 referee; shares no code with certify_*.py.
Uses python-flint only: fmpq_poly (exact rationals), fmpz_poly.complex_roots
(rigorous root isolation) and arb/acb (rigorous ball arithmetic, incl. acb.integral).

Checks: Lemma 7(a)-(e), the value J(v), the residual eps of Lemma 7(c) by an
exact Taylor-shift bound on 512 subintervals (a different method from the
Bernstein bound of the drafter), the trace remainder, the Fourier-cap constants,
and the outward-rounded 94-place endpoints and 92 certified places of Theorem 2.

Run: python3 -I referee2_trial.py   (needs python-flint >= 0.6)
"""
import os, sys
from fractions import Fraction as Fr
from flint import fmpq, fmpq_poly, fmpz_poly, arb, acb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
ctx.prec = 600

def load_trial():
    ns = [int(l) for l in open(os.path.join(HERE, "trial_degree42.txt"))
          if l.strip() and not l.startswith("#")]
    assert len(ns) == 22 and ns[0] == 10**60
    co = [fmpq(0)] * 43
    for i, n in enumerate(ns):
        co[2 * i] = fmpq(n, 10**60)
    return fmpq_poly(co)

def integ(P, a, b):
    Q = P.integral()
    return Q(a) - Q(b) if False else Q(b) - Q(a)

def q2f(q):
    return Fr(int(q.p), int(q.q))

p = load_trial()
T = fmpq_poly([0, 1])
assert p(fmpq(1)) == 0, "p(1) != 0"

# monotonicity / positivity of p on [0,1]: p' = t*g(t); count real roots of p' in (0,1)
dp = p.derivative()
den = dp.denom()
dpz = fmpz_poly([int((c * den).p) for c in dp.coeffs()])
real_in = []
for z in dpz.complex_roots():
    root = z[0] if isinstance(z, tuple) else z
    if root.imag == 0:
        x = root.real
        if x.upper() > 0 and x.lower() < 1:
            real_in.append(x)
# only the root at t=0 may touch [0,1]
for x in real_in:
    assert x.contains(0) and abs(x).upper() < 1e-100, ("p' root in (0,1)?", x)
assert dp(fmpq(1, 2)) < 0
print("p' has no root in (0,1], p'(1/2)<0  => p nonincreasing, p>=p(1)=0 on [0,1]")

m = integ(p, -1, 1)
r = integ(p * p, -1, 1) / (m * m)
print("r =", float(q2f(r)))
assert fmpq(629, 1000) < r < fmpq(630, 1000)

# Taylor coefficients a_k(s): p(s - tau) = sum_k a_k(s) tau^k
deg = p.degree()
a = []
D = p
fact = 1
for k in range(deg + 1):
    if k > 0:
        D = D.derivative(); fact *= k
    a.append(D * fmpq((-1) ** k, fact))

# P2 on [0,2]: int_{s-1}^{1} p(tau) p(s-tau) dtau
sm1 = fmpq_poly([-1, 1])
P2 = fmpq_poly([0])
for k in range(deg + 1):
    Mk = (p * T ** k).integral()
    P2 += a[k] * (Mk(fmpq(1)) - Mk(sm1))
assert integ(P2, 0, 2) * 2 == m * m, "mass identity for p*p fails"
I2 = 2 * integ(P2 * P2, 0, 2)
J = I2 / (m * m * integ(p * p, -1, 1))
print("J(v) =", arb(J.p) / arb(J.q))
assert fmpq(72388, 100000) < J < fmpq(72389, 100000)

# P3 on [0,1] and on [1,2]  (P3 = P2 * p with P2 even)
N = [(P2 * T ** k).integral() for k in range(deg + 1)]
sp1 = fmpq_poly([1, 1]); oms = fmpq_poly([1, -1])
P3a = fmpq_poly([0])   # s in [0,1]
P3b = fmpq_poly([0])   # s in [1,3] with tau in [s-1, 2]
for k in range(deg + 1):
    P3a += a[k] * ((N[k](sp1) - N[k](fmpq(0))) + (-1) ** k * (N[k](oms) - N[k](fmpq(0))))
    P3b += a[k] * (N[k](fmpq(2)) - N[k](sm1))
# continuity at s=1 and the identity int p P3 = m^4 r J
assert P3a(fmpq(1)) == P3b(fmpq(1))
assert 2 * integ(p * P3a, 0, 1) == m ** 4 * r * J

# residual on |x|<=r, i.e. s in [0,1]:  P3/(m^3 r) - J/2 (1 + p/(m r))
R = P3a * (1 / (m ** 3 * r)) - fmpq_poly([J / 2]) - p * (J / (2 * m * r))
NSUB = 512
best = fmpq(0)
for i in range(NSUB):
    c = fmpq(2 * i + 1, 2 * NSUB); h = fmpq(1, 2 * NSUB)
    Rs = R(fmpq_poly([c, h]))          # R(c + h y), y in [-1,1]
    bnd = sum(abs(co) for co in Rs.coeffs())
    if bnd > best:
        best = bnd
print("rigorous sup|residual| on [0,r] (Taylor shift, 512 pieces) <=", float(q2f(best)))
EPS = fmpq(115, 10 ** 49)
assert best <= EPS

# ||v + x v'||^2 = int (p + t p')^2 / (m^2 r)
w = p + T * dp
nvxv = integ(w * w, -1, 1) / (m * m * r)
assert nvxv < fmpq(111, 100) ** 2
print("||v+xv'|| =", float(q2f(nvxv)) ** 0.5)

# trace remainder (Lemma 7(d)); L = 3/2, I = [-3/4,3/4]
L = fmpq(3, 2)
B = L - 2 * r * integ(T * P2, 0, 2) / (m * m)          # int (L-|x|) A
s0 = fmpq(3, 4) / r                                      # in (1, 2)
assert 1 < s0 < 2
C = 2 * (integ(P3a, 0, 1) + integ(P3b, 1, s0)) / m ** 3  # int_I T_v
rem = L / 2 + fmpq(1, 4) - B / L - (J - 2 * C / L + B / L ** 2) / (1 - 1 / L)
print("trace remainder =", float(q2f(rem)))
assert rem < fmpq(1, 100)

# Fourier cap constants (Lemma 7(e))
Lam = arb("2.06"); z = arb("1.914"); pi = arb.pi()
Bc = (z.sin() - z * z.cos()) / pi
Qc = (z / 2 - arb(3) / 2 * z.sin() * z.cos() + z * z.cos() ** 2) / pi
cap = z.cos() + (Lam * Bc + Qc / Bc) / 2
print("cap constant =", cap.str(12), " LambdaB/2 =", (Lam * Bc / 2).str(12))
assert cap < arb("0.703358")
assert arb("0.519903") < Lam * Bc / 2 < arb("0.519904")
assert (2 * pi * arb("0.73") / Lam).cos() < arb("-0.60")
# <v, cos(2 pi x/Lam)> = (1/m) int_{-1}^{1} p(t) cos(2 pi r t / Lam) dt  (rigorous acb.integral)
rr = arb(r.p) / arb(r.q); mm = arb(m.p) / arb(m.q)
pco = [arb(c.p) / arb(c.q) for c in p.coeffs()]
def f_int(t, analytic):
    s = acb(0)
    for c in reversed(pco):
        s = s * t + c
    return s * (2 * acb.pi() * acb(rr) * t / acb(Lam)).cos()
vcos = acb.integral(f_int, -1, 1).real / mm
Wv_low = (vcos - z.cos()) / (Lam * Bc)
WW = Qc / (Lam * Bc ** 2)
dist2 = WW + 1 - 2 * Wv_low
print("||W - v|| <=", dist2.sqrt().upper())
assert dist2 < arb("0.004") ** 2

# Theorem 2: enclosure c* in [1/(2(J+4L eps^2/0.42)^2), 1/(2J^2)]
up = 1 / (2 * J * J)
lo = 1 / (2 * (J + 4 * L * EPS ** 2 / fmpq(42, 100)) ** 2)
assert 4 * L * EPS ** 2 / fmpq(42, 100) < fmpq(19, 10 ** 94)
digs = "9541744693217693133663888461539860220575414325830178124333228499793687853875993143095041250923"
lm = fmpq(int(digs), 10 ** 94)
lp = fmpq(int(digs[:-2] + "74"), 10 ** 94)
assert lm <= lo and up <= lp, "printed endpoints not outward"
# they are the 94-place floor/ceil
assert lo - lm < fmpq(1, 10 ** 94) and lp - up < fmpq(1, 10 ** 94)
# 92 certified places: floor(10^92 lo) == floor(10^92 up)
fl = lambda q: (q.p * 10 ** 92) // q.q
assert fl(lo) == fl(up)
print("92 places:", "0." + str(fl(lo)).zfill(92))
assert ("0." + str(fl(lo)).zfill(92)) == "0." + digs[:92]
# the 93rd digits differ (so 92 is what the enclosure gives)
f93 = lambda q: (q.p * 10 ** 93) // q.q
print("93rd-place floors equal?", f93(lo) == f93(up))
print("upper bound c* <= 1/(2J^2) < 0.954175:", up < fmpq(954175, 10 ** 6))
assert up < fmpq(954175, 10 ** 6)
print("ALL REFEREE-2 TRIAL CHECKS PASSED")
