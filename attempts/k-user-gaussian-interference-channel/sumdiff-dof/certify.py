"""Rigorous certificate for DoF(H_{-1}) >= 1.13346.

By Stotz-Bolcskei (IEEE T-IT 2016, Thm. 4), for H_{-1} = [[1,0,0],[1,-1,0],[1,1,1]],
    DoF(H_{-1}) = 2 - inf_{U,V indep. discrete, H(U-V)>0} H(U+V)/H(U-V),
so ANY independent pair (U,V) gives DoF(H_{-1}) >= 2 - H(U+V)/H(U-V).

We take U, V i.i.d. on {0,...,6} with the exact rational pmf P below (numerators over
10**12; entry 0 absorbs the remainder so the pmf sums to exactly 1).  The pmfs
of U+V and U-V are computed EXACTLY with Fractions; each entropy term -p log2 p is
then enclosed between exact rationals (artanh series for ln with an explicit tail
bound), so the printed upper bound on the ratio is rigorous; no floating point is
used in the certificate (floats appear only in the printout).

Run:  python3 certify.py
"""
from fractions import Fraction

# ---- rigorous rational enclosures of logarithms (no floating point) -------------
NTERMS = 40

def _artanh_series(t, n=NTERMS):
    """Partial sum 2*sum_{j<n} t^(2j+1)/(2j+1) and a bound on |tail| for |t|<=1/3."""
    s = Fraction(0); tp = t; t2 = t * t
    for j in range(n):
        s += 2 * tp / (2 * j + 1)
        tp *= t2
    tail = 2 * abs(tp) / ((2 * n + 1) * (1 - t2))  # |sum_{j>=n}| <= this
    return s, tail

_s, _r = _artanh_series(Fraction(1, 3))
LN2_LO, LN2_HI = _s, _s + _r            # ln 2 = 2 artanh(1/3), all terms positive

def neg_log2_bounds(x):
    """Rational lo <= -log2(x) <= hi for rational 0 < x <= 1."""
    k = 0
    while x * 2**k < Fraction(1, 2):
        k += 1
    y = x * 2**k                          # y in [1/2, 1]
    t = (y - 1) / (y + 1)                 # t in [-1/3, 0]
    s, tail = _artanh_series(t)           # all terms <= 0: ln y in [s - tail, s]
    a_lo, a_hi = -s, -s + tail            # -ln y in [a_lo, a_hi], a_lo >= 0
    return k + a_lo / LN2_HI, k + a_hi / LN2_LO

class Iv:
    def __init__(self, lo, hi): self.a, self.b = lo, hi
    def __repr__(self): return f"[{float(self.a):.12f}, {float(self.b):.12f}]"

DEN = 10**12
# pmf on 0..6: the optimizer output of `python3 refine.py 6 -1 1 iid`, rounded to
# numerators over 10**12 (entry 0 is then reset so that the pmf sums to 1 exactly).
NUM = [933_214_778_000, 62_189_293_500, 4_351_574_010, 233_502_838,
       10_435_688, 402_653, 13_149]
NUM[0] = DEN - sum(NUM[1:])
P = [Fraction(n, DEN) for n in NUM]
assert sum(P) == 1 and all(p > 0 for p in P)

def conv(p, q, sign):
    out = {}
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            k = i + sign * j
            out[k] = out.get(k, Fraction(0)) + a * b
    return out

def entropy_interval(pmf):
    lo = hi = Fraction(0)
    for p in pmf.values():
        if p == 0:
            continue
        l, h = neg_log2_bounds(p)
        lo += p * l; hi += p * h
    return Iv(lo, hi)

S = conv(P, P, +1)
D = conv(P, P, -1)
assert sum(S.values()) == 1 and sum(D.values()) == 1
HS = entropy_interval(S)
HD = entropy_interval(D)
ratio = Iv(HS.a / HD.b, HS.b / HD.a)
print("pmf numerators / 1e12:", NUM)
print("H(U+V) in", HS)
print("H(U-V) in", HD)
print("ratio  in", ratio)
lb = 2 - ratio.b  # rigorous lower bound on DoF(H_{-1})
print("DoF(H_-1) >=", float(lb))
assert lb > Fraction(113346, 100000)
# Stotz-Bolcskei's distribution for comparison (eps = 0.08 on {0,1,2,3}).
e = Fraction(8, 100)
Q = [e**3, e**2, e, 1 - e - e**2 - e**3]
hs, hd = entropy_interval(conv(Q, Q, +1)), entropy_interval(conv(Q, Q, -1))
print("Stotz-Bolcskei: ratio in", Iv(hs.a / hd.b, hs.b / hd.a), "-> DoF >=", float(2 - hs.b / hd.a))
print("CERTIFIED: DoF(H_-1) > 1.13346")
