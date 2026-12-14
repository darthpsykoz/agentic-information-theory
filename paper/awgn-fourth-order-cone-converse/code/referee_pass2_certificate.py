#!/usr/bin/env python3
"""Independent second-referee certificate of every printed constant (mpmath interval arithmetic).

Independent of delta_certificate.py (Arb) and delta_rational_certificate.py: it uses mpmath's
interval context `iv` (outward-rounded endpoints), a bisection for t0 on the sign of
w(t) = e^{-2t} - 1 + t, and the convergent power series
    E_1(x) = -gamma - ln x + sum_{k>=1} (-1)^{k+1} x^k / (k k!),
whose tail after K terms is bounded by the first omitted term once the terms decrease
(alternating series).  Euler's gamma enters through mpmath's iv.euler, an outward-rounded
interval.  Every printed inequality is checked on interval endpoints (lower bounds against
the left endpoint, upper bounds against the right endpoint).
"""
from mpmath import iv, mpf

iv.prec = 200


def w(t):
    return iv.exp(-2 * t) - 1 + t


lo, hi = mpf("0.5"), mpf(1)
for _ in range(160):
    mid = (lo + hi) / 2
    v = w(iv.mpf(mid))
    if v.b < 0:
        lo = mid
    elif v.a > 0:
        hi = mid
    else:
        raise RuntimeError("sign not certified")
t0 = iv.mpf([lo, hi])


def E1(x, K=120):
    # x is an interval with 0 < x < 3; terms x^k/(k k!) decrease for k >= 3
    s = iv.mpf(0)
    term = iv.mpf(1)
    for k in range(1, K + 1):
        term = term * x / k  # x^k / k!
        s += (-1) ** (k + 1) * term / k
    tail = term * x / (K + 1) / (K + 1)  # bound on first omitted term
    s += iv.mpf([-tail.b, tail.b])
    return -iv.euler - iv.log(x) + s


Delta = -iv.log(t0) - 2 * E1(2 * t0)
# un-simplified two-piece form as a guard
Delta2 = (iv.exp(-2 * t0) / t0 - 2 * E1(2 * t0)) + (1 - iv.log(t0) - 1 / t0)
gamma = iv.euler
ln2 = iv.log(2)
checks = {
    "0.79681 < t0 < 0.79682": t0.a > mpf("0.79681") and t0.b < mpf("0.79682"),
    "0.05290 < Delta < 0.05291": Delta.a > mpf("0.05290") and Delta.b < mpf("0.05291"),
    "two-piece form agrees": Delta2.a > mpf("0.05290") and Delta2.b < mpf("0.05291"),
    "0.07632 < Delta/ln2 < 0.07633": (Delta / ln2).a > mpf("0.07632") and (Delta / ln2).b < mpf("0.07633"),
    "0.0916 < Delta/gamma < 0.0917 (=> 9.2%)": (Delta / gamma).a > mpf("0.0916") and (Delta / gamma).b < mpf("0.0917"),
    "0.5243 < gamma-Delta < 0.5244": (gamma - Delta).a > mpf("0.5243") and (gamma - Delta).b < mpf("0.5244"),
    "1-e^-2 < 0.8647": (1 - iv.exp(-2)).b < mpf("0.8647"),
    "t0 rounds to 0.797": t0.a > mpf("0.7965") and t0.b < mpf("0.7975"),
    "Delta/ln2 rounds to 0.0763": (Delta / ln2).a > mpf("0.07625") and (Delta / ln2).b < mpf("0.07635"),
}
print("t0      =", iv.nstr(t0, 25))
print("Delta   =", iv.nstr(Delta, 25))
print("Delta2  =", iv.nstr(Delta2, 25))
print("Delta/ln2 =", iv.nstr(Delta / ln2, 15), " Delta/gamma =", iv.nstr(Delta / gamma, 15))
for k, v in checks.items():
    print(("PASS " if v else "FAIL ") + k)
assert all(checks.values())
print("ALL PRINTED CONSTANTS CERTIFIED (mpmath interval arithmetic, outward rounding)")
