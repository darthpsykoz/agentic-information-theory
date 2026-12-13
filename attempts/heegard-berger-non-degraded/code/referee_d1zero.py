"""Referee (2026-12-13): independent check of Claims 4-5 of the 2026-12-12 claude-opus-5-5 attempt.
Part A: 60-digit Decimal evaluation of the closed forms at D1 = 0 (t = D2/e):
   new_simple(t) = h(p) + (e - h(p))(1 - h(t))
   MM(0,et)      = max{h(p), e(1 + h(z) - h(z*t))},  z = p/e
Decimal's ln is correctly rounded at the working precision, so every printed digit below the
40th place is exact; margins are >= 1e-3, so the signs are certified.
Part B: the interval [t0, 1/2] on which MM(0,et) = h(p) (bisection in Decimal).
Part C: coupling domination behind 'MM at alpha=0 is the full minimax bound': for random
   erasure-conditional channels with errors t0,t1 <= z, solve for a post-processing that
   yields a BSC(z) and check it is a valid stochastic matrix."""
from decimal import Decimal as D, getcontext
import random
getcontext().prec = 60
L2 = D(2).ln()

def h(x):
    x = D(x)
    if x <= 0 or x >= 1:
        return D(0)
    return -(x * x.ln() + (1 - x) * (1 - x).ln()) / L2

def st(a, b):
    return a + b - 2 * a * b

def forms(p, e, t):
    p, e, t = D(p), D(e), D(t)
    z = p / e
    mm = max(h(p), e * (1 + h(z) - h(st(z, t))))
    ns = h(p) + (e - h(p)) * (1 - h(t))
    return ns, mm

print("Part A")
for (p, e, t) in [("0.11", "0.6", D(1) / D(30)), ("0.11", "0.6", "0.2"), ("0.11", "0.75", "0.25")]:
    ns, mm = forms(p, e, t)
    print(" p=%s e=%s t=%.6f  new_simple=%.12f  MM=%.12f  margin=%.6e" % (p, e, float(D(t)), ns, mm, ns - mm))

print("Part B: t0 with MM(0,et)=h(p) exactly on [t0,1/2]")
for (p, e) in [("0.11", "0.52"), ("0.11", "0.6"), ("0.11", "0.75"), ("0.05", "0.3"), ("0.2", "0.9")]:
    pD, eD = D(p), D(e)
    assert eD > h(pD)
    z = pD / eD
    f = lambda t: eD * (1 + h(z) - h(st(z, D(t)))) - h(pD)   # decreasing in t on [0,1/2]
    lo, hi = D(0), D("0.5")
    assert f(hi) < 0
    if f(lo) <= 0:
        t0 = D(0)
    else:
        for _ in range(80):
            m = (lo + hi) / 2
            if f(m) > 0: lo = m
            else: hi = m
        t0 = hi
    print(" p=%s e=%s h(p)=%.6f  e*h(p/e)=%.6f  t0=%.6f" % (p, e, h(pD), eD * h(z), t0))

print("Part C: post-processing of erasure-conditional channel to BSC(z)")
random.seed(1)
worst = 1.0
for _ in range(200000):
    z = random.uniform(0.001, 0.499)
    t0, t1 = random.uniform(0, z), random.uniform(0, z)
    # post-process y -> y' with P(flip | y=0) = f0, P(flip | y=1) = f1; need
    # P(y' != 0 | x=0) = (1-t0) f0 + t0 (1-f1) = z ;  P(y' != 1 | x=1) = (1-t1) f1 + t1 (1-f0) = z
    a11, a12, b1 = (1 - t0), -t0, z - t0
    a21, a22, b2 = -t1, (1 - t1), z - t1
    det = a11 * a22 - a12 * a21
    f0 = (b1 * a22 - a12 * b2) / det
    f1 = (a11 * b2 - b1 * a21) / det
    worst = min(worst, f0, f1, 1 - f0, 1 - f1)
print(" min over 2e5 random instances of min(f0,f1,1-f0,1-f1) =", worst, "(>= 0 means valid)")
