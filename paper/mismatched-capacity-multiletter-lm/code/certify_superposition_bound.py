#!/usr/bin/env python3
"""Certified evaluation of two published dual lower bounds for the binary-input
channel and metric (9) of Scarlett, Somekh-Baruch, Martinez and Guillen i Fabregas,
IEEE Trans. Inf. Theory 61(10), 2015 (arXiv:1508.02374v1).

  W = [[0.97, 0.03, 0   ],      q = [[1, 1,   1   ],
       [0.10, 0.10, 0.80]]           [1, 0.5, 1.36]]

(a) The LM dual (their (4)) at Q = (0.75597, 0.24403), s = 9.031844,
    a = (0.355033, -0.355033): certified >= 0.136874 nats.
(b) The superposition-coding duals (their (7)-(8)) on the two-letter product channel,
    with Q = (0.749, 0.251), the input distribution (46)-(49) and the parameters
    (52)-(56): certified R1-bound >= 0.2403966 and R0-bound(R1 = 0.2403966)
    >= 0.0356005, hence (R0 + R1)/2 >= 0.137998 nats.

All inputs are exact decimal strings.  Arithmetic is interval arithmetic on Python's
decimal module at 60 significant digits: +, -, *, / are rounded outward with
ROUND_FLOOR / ROUND_CEILING contexts, and every exp/ln value (correctly rounded to
half an ulp by the decimal module) is widened outward by a relative 1e-55, which
exceeds 2 ulps.  Only the Python standard library is used.  Each assertion compares a
certified lower endpoint with the published constant.

Usage: python3 certify_superposition_bound.py      (runtime well under a second)
"""
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
import itertools

P = 60
LO = Context(prec=P, rounding=ROUND_FLOOR)
HI = Context(prec=P, rounding=ROUND_CEILING)
NE = Context(prec=P, rounding=ROUND_HALF_EVEN)
REL = D("1e-55")


class I:
    """Closed interval [lo, hi] with Decimal endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = D(lo)
        self.hi = D(lo) if hi is None else D(hi)
        assert self.lo <= self.hi

    def __add__(self, o):
        o = o if isinstance(o, I) else I(o)
        return I(LO.add(self.lo, o.lo), HI.add(self.hi, o.hi))

    def __sub__(self, o):
        o = o if isinstance(o, I) else I(o)
        return I(LO.subtract(self.lo, o.hi), HI.subtract(self.hi, o.lo))

    def __mul__(self, o):
        o = o if isinstance(o, I) else I(o)
        lows = [LO.multiply(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        highs = [HI.multiply(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return I(min(lows), max(highs))

    def __truediv__(self, o):
        o = o if isinstance(o, I) else I(o)
        assert o.lo > 0, "division by an interval that is not strictly positive"
        lows = [LO.divide(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        highs = [HI.divide(a, b) for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return I(min(lows), max(highs))


def _down(v):
    return LO.subtract(v, LO.multiply(abs(v), REL)) if v != 0 else v


def _up(v):
    return HI.add(v, HI.multiply(abs(v), REL)) if v != 0 else v


def iexp(x):
    return I(_down(NE.exp(x.lo)), _up(NE.exp(x.hi)))


def iln(x):
    assert x.lo > 0
    return I(_down(NE.ln(x.lo)), _up(NE.ln(x.hi)))


ZERO = I(0)

W = [[D("0.97"), D("0.03"), D("0")], [D("0.1"), D("0.1"), D("0.8")]]
q = [[D("1"), D("1"), D("1")], [D("1"), D("0.5"), D("1.36")]]
LNQ = [[iln(I(v)) for v in row] for row in q]   # log q, as intervals


def logq(xs, ys):
    t = ZERO
    for x, y in zip(xs, ys):
        t = t + LNQ[x][y]
    return t


def wprob(xs, ys):
    p = D(1)
    for x, y in zip(xs, ys):
        p = p * W[x][y]          # exact: products of short decimals at 60 digits
    return p


# ---------- (a) single-letter LM dual, (4) of the source ----------
def lm_dual(Q, s, a):
    s = I(s)
    tot = ZERO
    for x in range(2):
        for y in range(3):
            if W[x][y] == 0:
                continue
            den = ZERO
            for xb in range(2):
                den = den + I(Q[xb]) * iexp(s * LNQ[xb][y] + I(a[xb]))
            num_log = s * LNQ[x][y] + I(a[x])
            tot = tot + I(Q[x] * W[x][y]) * (num_log - iln(den))
    return tot


lm = lm_dual([D("0.75597"), D("0.24403")], "9.031844", ["0.355033", "-0.355033"])
print("LM dual at (13),(44),(45):            [%s, %s]" % (str(lm.lo)[:16], str(lm.hi)[:16]))
assert lm.lo >= D("0.136874")

# ---------- (b) superposition duals (7)-(8) on the 2-letter product ----------
X2 = [(0, 0), (0, 1), (1, 0), (1, 1)]
Y2 = list(itertools.product(range(3), repeat=2))
Q0, Q1 = D("0.749"), D("0.251")
QU = [I(1) - I(Q1) * I(Q1), I(Q1) * I(Q1)]
QX_U = [[I(Q0) * I(Q0) / QU[0], I(Q0) * I(Q1) / QU[0], I(Q0) * I(Q1) / QU[0], ZERO],
        [ZERO, ZERO, ZERO, I(1)]]
SUPP = [[True, True, True, False], [False, False, False, True]]   # support of Q_{X|U}


def inner(u, y, s, a):
    """sum_xbar Q_{X|U}(xbar|u) q2(xbar,y)^s e^{a(u,xbar)} (interval)."""
    t = ZERO
    for j, xb in enumerate(X2):
        if SUPP[u][j]:
            t = t + QX_U[u][j] * iexp(s * logq(xb, y) + I(a[u][j]))
    return t


def r1_dual(s, a):
    s = I(s)
    tot = ZERO
    for u in range(2):
        for i, x in enumerate(X2):
            if not SUPP[u][i]:
                continue
            for y in Y2:
                w = wprob(x, y)
                if w == 0:
                    continue
                term = s * logq(x, y) + I(a[u][i]) - iln(inner(u, y, s, a))
                tot = tot + QU[u] * QX_U[u][i] * I(w) * term
    return tot


def r0_dual(rho, s, a, R1):
    rho, s = I(rho), I(s)
    tot = ZERO
    for u in range(2):
        for i, x in enumerate(X2):
            if not SUPP[u][i]:
                continue
            for y in Y2:
                w = wprob(x, y)
                if w == 0:
                    continue
                den = ZERO
                for ub in range(2):
                    den = den + QU[ub] * iexp(rho * iln(inner(ub, y, s, a)))
                term = rho * (s * logq(x, y) + I(a[u][i])) - iln(den)
                tot = tot + QU[u] * QX_U[u][i] * I(w) * term
    return tot - rho * I(R1)


a7 = [["0.4817048", "-0.2408524", "-0.2408524", "0"], ["0", "0", "0", "0"]]
a8 = [["0.7186926", "-0.0488036", "-0.0488036", "0"], ["0", "0", "0", "-0.6210855"]]
R1, R0 = D("0.2403966"), D("0.0356005")
r1 = r1_dual("9.4261226", a7)
r0 = r0_dual("0.7587516", "9.3419338", a8, R1)
print("R1 dual (7) at (52)-(53):             [%s, %s]" % (str(r1.lo)[:16], str(r1.hi)[:16]))
print("R0 dual (8) at (54)-(56), R1=%s: [%s, %s]" % (R1, str(r0.lo)[:16], str(r0.hi)[:16]))
assert r1.lo >= R1 and r0.lo >= R0
half = (R0 + R1) / 2
print("certified: (R0+R1)/2 = %s >= 0.137998 nats" % half)
assert half >= D("0.137998")
print("ALL CERTIFIED")
