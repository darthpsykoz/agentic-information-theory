#!/usr/bin/env python3
"""Independent Pass-2 referee certificate for the imbalance lemma (Appendix A).

Written from scratch by the Pass-2 referee; shares no code with certify_imbalance.py.
Differences from the drafter's certificate: adaptive bisection of [1.05, 4.6]
instead of a fixed box list; cap parameters zeta chosen separately for f and g by a
float golden-section search and then rounded to the grid Z/4096; constants
enclosed with python-flint arb balls; every decision is an exact rational
inequality between rationals obtained by outward rounding of arb balls.

The test implements Steps 3-7 of Appendix A verbatim:
  far boxes : H = XY + p min(q, Y)                         (Step 5)
  near boxes: H = XY + pq - Delta  (when Step 6 applies)    (Step 6)
  exclusion : C0 (1+2H)^2 (1+l^2) < (U l)^2,  C0 = 0.954187 (Step 7)

Run: python3 -I referee2_imbalance.py
"""
from fractions import Fraction as Fr
import math
from flint import arb, ctx

ctx.prec = 200
C0 = Fr(954187, 10**6)
TAU = Fr(3, 1000)

def up(x):  # rational >= arb ball
    return Fr(str(x.upper().mid().str(40, radius=False))) + Fr(1, 10**35)
def dn(x):
    return Fr(str(x.lower().mid().str(40, radius=False))) - Fr(1, 10**35)

def consts(zeta, Wn):
    """rational (cap upper bound, B lower bound, D lower bound) for zeta=Fr, W=Fr."""
    z = arb(zeta.numerator) / zeta.denominator
    W = arb(Wn.numerator) / Wn.denominator
    pi = arb.pi()
    s, c = z.sin(), z.cos()
    B = (s - z * c) / pi
    Q = (z / 2 - arb(3) / 2 * s * c + z * c * c) / pi
    cap = c + (B * W + Q / B) / 2
    P1 = c + Q / B
    P2 = s ** 3 / (3 * pi * B)
    tot = (Q / B ** 2 - 1) / 2
    Dl = min(dn(P2 * P2), dn(tot - P1 * P1 - P2 * P2))
    return up(cap), dn(B), Dl

def best_zeta(W):
    f = lambda z: math.cos(z) + ((math.sin(z) - z * math.cos(z)) / math.pi * W
                  + (z / 2 - 1.5 * math.sin(z) * math.cos(z) + z * math.cos(z) ** 2)
                  / (math.sin(z) - z * math.cos(z))) / 2
    a, b = 0.3, 3.0
    g = (math.sqrt(5) - 1) / 2
    for _ in range(80):
        c1, c2 = b - g * (b - a), a + g * (b - a)
        if f(c1) < f(c2): b = c2
        else: a = c1
    return Fr(round((a + b) / 2 * 4096), 4096)

def fconsts(z, W):
    s, c = math.sin(z), math.cos(z)
    B = (s - z * c) / math.pi
    Q = (z / 2 - 1.5 * s * c + z * c * c) / math.pi
    P1, P2 = c + Q / B, s ** 3 / (3 * math.pi * B)
    return c + (B * W + Q / B) / 2, B, min(P2 * P2, (Q / B ** 2 - 1) / 2 - P1 * P1 - P2 * P2)

def Hval(l, lp, U, x, b, D, y, c, E, exact):
    """two-term bound of Steps 5-6; returns (H, mode) or (None, None)."""
    T = TAU if exact else float(TAU)
    S = (U - 1) / 2
    R = (U * lp - 1) / 2
    X, Y = x * x, y * y
    p, q = S - X, R - Y
    if not (0 < p < X and q > 0 and x > 0 and y > 0):
        return None, None
    H, mode = X * Y + p * min(q, Y), "far"
    a = (2 * x - T) * (2 * (y - T) ** 2 - R)
    d = (2 * y - T) * (2 * (x - T) ** 2 - S)
    if x > T and y > T and D > 0 and E > 0 and 2 * D < p and 2 * E < q and a > 0 and d > 0:
        m, n = q - E, p - D
        Delta = min(T * a, T * d, D * m * a * b / (a * b + m) + E * n * d * c / (d * c + n))
        if X * Y + p * q - Delta < H:
            H, mode = X * Y + p * q - Delta, "near"
    return H, mode

def margin_f(l, lp, U, zf, zg):
    x, b, D = fconsts(zf, U)
    y, c, E = fconsts(zg, U * lp)
    H, _ = Hval(l, lp, U, x, b, D, y, c, E, False)
    return -1e9 if H is None else (U * l) ** 2 - float(C0) * (1 + 2 * H) ** 2 * (1 + l * l)

def golden(fun, a, b, it=50):
    g = (math.sqrt(5) - 1) / 2
    for _ in range(it):
        c1, c2 = b - g * (b - a), a + g * (b - a)
        if fun(c1) > fun(c2): b = c2
        else: a = c1
    return (a + b) / 2

def test_box(l, lp, U):
    lf, lpf, Uf = float(l), float(lp), float(U)
    zf, zg = float(best_zeta(Uf)), float(best_zeta(Uf * lpf))
    for _ in range(3):   # coordinate ascent of the float margin (heuristic choice only)
        zf = golden(lambda z: margin_f(lf, lpf, Uf, z, zg), zf - 0.4, zf + 0.4)
        zg = golden(lambda z: margin_f(lf, lpf, Uf, zf, z), zg - 0.4, zg + 0.4)
    zf, zg = Fr(round(zf * 4096), 4096), Fr(round(zg * 4096), 4096)
    x, b, D = consts(zf, U)          # rigorous rational bounds
    y, c, E = consts(zg, U * lp)
    H, mode = Hval(l, lp, U, x, b, D, y, c, E, True)
    if H is None:
        return False, None
    return C0 * (1 + 2 * H) ** 2 * (1 + l * l) < (U * l) ** 2, mode

def certify(lo, hi):
    stack = [(lo, hi)]
    done = []
    while stack:
        l, lp = stack.pop()
        ok = False
        for U in [Fr(19, 10) + Fr(k, 20) for k in range(13)]:
            ok, mode = test_box(l, lp, U)
            if ok:
                done.append((l, lp, U, mode)); break
        if not ok:
            if lp - l < Fr(1, 10**6):
                raise SystemExit("FAILED near t = %s" % float(l))
            mid = (l + lp) / 2
            stack += [(mid, lp), (l, mid)]
    return done

# Step 1: t > 4.6 excluded by t^2/(1+t^2) > C0
assert Fr(46, 10) ** 2 / (1 + Fr(46, 10) ** 2) > C0
# Step 2: support constants
assert 2 * math.sqrt(2) - 1 < 1.83 and Fr(183, 100) / Fr(19, 10) < 1
boxes = certify(Fr(105, 100), Fr(46, 10))
boxes.sort()
# coverage check
assert boxes[0][0] == Fr(105, 100) and boxes[-1][1] == Fr(46, 10)
for (a1, b1, _, _), (a2, b2, _, _) in zip(boxes, boxes[1:]):
    assert b1 == a2
assert all(U >= Fr(19, 10) for _, _, U, _ in boxes)
near = sum(1 for bx in boxes if bx[3] == "near")
print("boxes:", len(boxes), " using Step 6:", near, " Step 5 only:", len(boxes) - near)
print("largest near-box right end:", float(max((bx[1] for bx in boxes if bx[3] == "near"), default=0)))
print("IMBALANCE t in [1.05, 4.6] EXCLUDED (independent referee certificate)")
