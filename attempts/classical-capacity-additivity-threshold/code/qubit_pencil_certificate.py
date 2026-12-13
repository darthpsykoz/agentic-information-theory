"""Rational interval certificate for 2026-12-12-codex-scheduled.md.

Run with ordinary Python 3.9+. No floating point or third-party packages.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt


CAP = F(3, 7)
L = F(431, 20000)
M = F(149, 5000)
SCALE = 10**12


def root(x):
    """Lower bound with absolute error less than 1/SCALE."""
    return F(isqrt(x.numerator * SCALE**2 // x.denominator), SCALE)


def upper_root(x):
    return root(x) + F(1, SCALE)


@lru_cache(maxsize=32768)
def log_floor(i):
    """Enclose log(i/SCALE) by range reduction and the atanh series."""
    assert i > 0
    if i < SCALE:
        lo, hi = log_floor(2*i)
        a, b = log_floor(2*SCALE)
        return lo-b, hi-a
    if i > 2*SCALE:
        # In this certificate only ratios below 4 occur above 2.
        assert i <= 4*SCALE
        a, b = log_floor(2*SCALE)
        return a + log_floor(i//2)[0], b + log_floor((i+1)//2)[1]
    # 0 <= z <= 1/3. Round the first 14 summands down separately.
    u, v = i-SCALE, i+SCALE
    total = sum(2*SCALE*u**k // (k*v**k) for k in range(1, 28, 2))
    return F(total, SCALE), F(total+15, SCALE)


@lru_cache(maxsize=32768)
def log(x):
    i = x.numerator*SCALE // x.denominator
    return log_floor(i)[0], log_floor(i+1)[1]


def d(v, side):
    return (1+v)*log(1+v)[side] + (1-v)*log(1-v)[side]


@lru_cache(maxsize=32768)
def gain(P, t):
    # Lower bound the first pair's entropy gain.
    u = 2*root(P)/(1+P)
    return (1+P)/4 * (d(u, 0) - d(u*upper_root(1-t), 1))


def loss(v, k):
    # Upper bound the normalized second pair's loss.
    if 1-v >= k:
        return d(v, 1)
    log_k = log(k)[1 if v <= 1 else 0]  # Sign of the multiplier 1-v
    return (1+v)*log(1+v)[1] + (1-v)*(1+log_k) - k


def certify(P0, P1, t0, t1, r0, r1):
    # r = min(lambda_min/L, 1).
    c = F(2, 5)*(CAP-P0)
    b0, b1 = (1-P1)/4, (1-P0)/4
    y0 = P0*root(t0)/2
    y1 = upper_root(c*c*(1-t0) + P1*P1*t1/4)
    cost = b1*loss(y1/b0, L*r0/b1)
    if gain(P0, t0) > cost:
        return True
    x1 = upper_root((P1/4+c*c)*(1-t0))
    gap = max(0, min(2*y0, P0/2 - x1 + y0))
    s = max(0, (1-r1-c/y0)/2)
    return gain(P0, t0) + s*gap*log(M/(L*r1))[0] > cost


def check():
    assert 2*F(SCALE, 3**29)*F(9, 8)/29 < 1
    m = (1-upper_root(CAP))/2
    assert m/8 > L and m*m > M > L
    assert F(1, 28) > L
    assert log(F(4, 3))[1] < F(1, 3)
    stack = [((F(1, 3), CAP), (F(1, 4), F(1)), (F(1, 2), F(1)))]
    leaves = 0
    while stack:
        box = stack.pop()
        if certify(*box[0], *box[1], *box[2]):
            leaves += 1
            continue
        widths = [(hi-lo)*w for (lo, hi), w in zip(box, (14, 2, 1))]
        i = widths.index(max(widths))
        if widths[i] < F(1, 10**6):
            raise ArithmeticError(box)
        lo, hi = box[i]
        mid = (lo+hi)/2
        for half in ((lo, mid), (mid, hi)):
            stack.append(box[:i]+(half,)+box[i+1:])
    print(f"Certified {leaves} terminal boxes.")


if __name__ == "__main__":
    check()
