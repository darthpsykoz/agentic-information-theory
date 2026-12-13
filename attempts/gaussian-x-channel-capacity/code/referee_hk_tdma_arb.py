"""Referee re-certification (independent of hk_tdma_certificate.py) of
    sup_{x,y>=0} G*(x,y) <= T*   at alpha=1/2, P=10,
using Arb ball arithmetic (python-flint) and a DIFFERENT exclusion geometry:
  * tail: x>=150 or y>=150 handled analytically (see referee file);
  * near-TDMA boxes F1=[17,30]x[0,3/2] and mirror F2: dG*/dy < 0 there (Arb B&B on an
    upper bound of dG*/dy) and G*(x,0)=ln(1+x)-lam*x <= T* for x>=17 (tangent at x=20);
  * B&B on [0,150]^2 minus F1,F2 with monotone corner bounds, evaluated in Arb.
Also reports the exact-arithmetic slack on the edges of the original E1=[17,23]x[0,1].
Usage: python referee_hk_tdma_arb.py [alpha_num alpha_den P]   (default 1 2 10)
Requires python-flint (pip install python-flint)."""
import sys
from flint import arb, fmpq, ctx
ctx.prec = 200
an, ad, Pv = (int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (1, 2, 10)
a = fmpq(an * an, ad * ad); P = fmpq(Pv); lam = 1 / (1 + 2 * P); m = a / lam
A, LAM, M = arb(a), arb(lam), arb(m)
T = arb(1 + 2 * P).log() - 2 * arb(P) * LAM


def up(z):  # rigorous upper endpoint of an arb ball
    return z.mid() + z.rad()


def phi_hi(s):  # s: fmpq exact. phi(s)=ln s (s>=m), ln m-1+s/m (s<m); exact branch since s,m rational
    return arb(s).log() if s >= m else M.log() - 1 + arb(s) / M


def G_hi(x0, x1, y0, y1):
    return (phi_hi(1 + x1 + a * y1) - arb(1 + a * y0).log() + phi_hi(1 + y1 + a * x1)
            - arb(1 + a * x0).log() - LAM * arb(x0 + y0))


def dGy_hi(x0, x1, y0, y1):  # upper bound of a*phi'(1+x+ay) - a/(1+ay) + phi'(1+y+ax) - lam
    return (A / arb(max(1 + x0 + a * y0, m)) - A / arb(1 + a * y1)
            + 1 / arb(max(1 + y0 + a * x0, m)) - LAM)


X = fmpq(150)
F1 = (fmpq(17), fmpq(30), fmpq(0), fmpq(3, 2)); F2 = (F1[2], F1[3], F1[0], F1[1])


def inside(b, f):
    return b[0] >= f[0] and b[1] <= f[1] and b[2] >= f[2] and b[3] <= f[3]


# 1) derivative on F1
stack = [F1]; nd = 0; worst_d = None
while stack:
    b = stack.pop(); u = up(dGy_hi(*b))
    if u < 0:
        nd += 1; worst_d = u if worst_d is None or u > worst_d else worst_d; continue
    x0, x1, y0, y1 = b; xm = (x0 + x1) / 2; ym = (y0 + y1) / 2
    if x1 - x0 < fmpq(1, 10**6): raise SystemExit("derivative FAIL %s" % (b,))
    stack += [(x0, xm, y0, ym), (xm, x1, y0, ym), (x0, xm, ym, y1), (xm, x1, ym, y1)]
print("dG*/dy < 0 on F1: boxes", nd, "max upper bound", worst_d)
# on the segment y=0, x in [17,30]: 1+ax >= m and 1+x >= m so G*(x,0)=ln(1+x)-lam x <= T* (tangent at x=1/lam-1=20)
assert 1 + a * 17 >= m and 1 + 17 >= m
# 2) branch and bound
stack = [(fmpq(0), X, fmpq(0), X)]; nb = 0; worst = None
while stack:
    b = stack.pop()
    if inside(b, F1) or inside(b, F2): continue
    s = T - G_hi(*b)
    lo = s.mid() - s.rad()
    if lo > 0:
        nb += 1
        if worst is None or lo < worst[0]: worst = (lo, b)
        continue
    x0, x1, y0, y1 = b
    if x1 - x0 < fmpq(1, 10**7) and y1 - y0 < fmpq(1, 10**7): raise SystemExit("B&B FAIL %s" % (b,))
    if x1 - x0 >= y1 - y0:
        xm = (x0 + x1) / 2; stack += [(x0, xm, y0, y1), (xm, x1, y0, y1)]
    else:
        ym = (y0 + y1) / 2; stack += [(x0, x1, y0, ym), (x0, x1, ym, y1)]
print("B&B boxes certified", nb, "min certified box slack (nats)", worst[0], "box", [float(t) for t in worst[1]])
print("T* =", T)
# 3) tail constant
E = M.log() - 1 + 1 / M; g150 = arb(151).log() - LAM * 150
print("tail: g(150)+T*+2E =", g150 + T + 2 * E, "< T* ?", up(g150 + T + 2 * E) < (T.mid() - T.rad()))
# 4) pointwise slacks at the edges of the attempt's E1=[17,23]x[0,1] (on y=0)
for xx in (17, 23):
    print("slack at (%d,0):" % xx, T - (arb(1 + xx).log() - LAM * xx))
