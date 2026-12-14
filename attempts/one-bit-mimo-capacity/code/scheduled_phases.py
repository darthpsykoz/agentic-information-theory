"""Exact interval checks for the equal-row-norm one-bit MIMO phase diagram.

Run with Python 3.9+ without -O. Reuse the adjacent four_points.py arithmetic.
"""
from fractions import Fraction as F
from functools import lru_cache

from four_points import I, NORMAL, L, log, sqrt


C = 4*NORMAL*NORMAL  # 2/pi
R0 = 1-C/2


def span(x, y):
    """Enclose a monotone function from its two endpoint enclosures."""
    return I(min(x.l, y.l), max(x.h, y.h))


def atanh(z):
    return log((1+z)/(1-z))/2


@lru_cache(None)
def point(s):
    # exp(-s/2) and its integral with s replaced by s*z^2, 0 <= z <= 1.
    assert 0 <= s <= 4
    term = F(1)
    e = j = F(0)
    for k in range(42):
        e += term
        j += term/(2*k+1)
        term *= -s/(2*k+2)
    e, j = I(e, e+term), I(j, j+term/85)
    q, qp = C*s*j*j, C*e*j
    if s:
        m = sqrt(q)
        T = atanh(m)/m
        Tq = (1/(1-q)-T)/(2*q)
        d = (1+(1-e/j)/s)/2
    else:
        T, Tq, d = I(1), I(F(1, 3)), I(F(2, 3))
    return q, qp, T, Tq, d, j/e, atanh(q), qp/(1-q*q)


def cell(a, b):
    _, qp, T, Tq, d, v, B, Bp = map(span, point(a), point(b))
    # N = -lambda'/q', M'/(s*q') = N - B' v.
    N = d*(T-B)+Bp-qp*Tq
    diff = N-Bp*v
    if a >= F('1.35'):
        return diff.h < 0
    if B.h >= R0.l or (T-B).l <= 0:
        return False
    if diff.h < 0:
        return True
    if N.l <= 0:
        return False
    # Compare squared lower bound for K*t/s with (M'/(-s*lambda'))^2.
    factor = (T+B)/(T-B)
    lower = factor*factor*(R0-B)*d*qp/(C*(F(1, 2)+2*B/3))
    return lower.l*N.l**2 > diff.h**2


def cover(a, b, depth=0):
    if cell(a, b):
        return 1
    assert depth < 18, (a, b)
    m = (a+b)/2
    return cover(a, m, depth+1)+cover(m, b, depth+1)


def boundary(s):
    q, qp, T, _, _, _, B, _ = point(s)
    A = 2*q*T+log(1-q)
    b = (A-s*qp*T)/(q-s*qp)
    price = qp*(T-b)
    return b-B, C*(1+b)/price, b, q


def tanh(x):
    assert 0 < x.l <= x.h < 2
    term = total = I(1)
    for k in range(1, 61):
        term = term*2*x/k
        total += term
    # The remaining sum is at most the final term, by geometric comparison.
    total += I(0, term.h)
    return (total-1)/(total+1)


def perturbation(lo, hi, K):
    p = I(lo, hi)
    q, qp, T, Tq, d, _, B, Bp = map(span, point(lo), point(hi))
    lam = qp*(T-B)
    lamp = qp*(-d*(T-B)+qp*Tq-Bp)
    # E = m'(sqrt(p))^2.  H and F are the angular coefficients of Q and G.
    E = p*qp*qp/q
    H = -p*qp-E
    Hp = (p*d-1)*qp+E
    F2 = -p*qp*T+E/(1-q)
    F2p = (p*d-1)*qp*T-p*qp*qp*Tq+E*(qp/(1-q)-1)/(1-q)
    h = K*lam-F2+B*H
    hp = K*lamp-F2p+Bp*H+B*Hp
    a = lam/h
    W = p*lam*a
    Wp = W*(1/p+2*lamp/lam-hp/h)
    b2 = p*(qp*(2*a-K*a*a)+H*a*a)/(1-q*q)
    p2 = (W-q*b2-p*Wp)/(q*Bp+p*lamp)
    k2 = ((C*Bp-K*lamp)*p2+C*b2-K*Wp+lam*lam/(lam-C*(1-B)))/lam
    assert F('-0.001397') < p2.l <= p2.h < F('-0.001395')
    assert F('3.57457') < k2.l <= k2.h < F('3.57459')
    print("Unequal-row quadratic coefficients passed")


def main():
    split = F('1.35')
    count = cover(F(0), split)+cover(split, F(4))
    assert point(split)[6].h < R0.l and point(F(4))[6].l > 2*L.h
    print("Derivative inequalities passed on", count, "rational intervals")
    lo = F('2.053758305871')
    hi = lo+F(1, 10**12)
    left, right = boundary(lo), boundary(hi)
    assert left[0].l > 0 > right[0].h
    K = span(left[1], right[1])
    rho = (K-1)/(K+1)
    assert F('12.6591159470') < K.l <= K.h < F('12.6591159471')
    assert F('0.85357763944') < rho.l <= rho.h < F('0.85357763946')
    print("Critical power, cost ratio and correlation passed")
    perturbation(lo, hi, K)
    lo = F('2.603999114611')
    hi = lo+F(1, 10**12)
    left, right = boundary(lo), boundary(hi)
    assert left[1].h < 16 < right[1].l
    powers = [s*tanh(b)/q for s, (_, _, b, q) in [(lo, left), (hi, right)]]
    p = span(*powers)
    assert F('2.42937272551') < p.l <= p.h < F('2.42937272553')
    print("K=16 ternary exit passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    main()
