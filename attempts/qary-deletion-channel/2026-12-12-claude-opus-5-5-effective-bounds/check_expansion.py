# Independent numerical check of the large-alphabet expansion claimed in
# attempts/qary-deletion-channel/2026-12-12-codex-scheduled.md, Claim 2, eqs. (2)-(4).
# s solves (B + ln(e^s - 1)) s r'(s) = 1 on [2/B, 3/B];
# f(s) = B r(s) + h(u(s))/s should equal
#   ln B + 2 - ln 2 + (-ln B + ln 2 - 5/3)/B + O((ln B)^2/B^2).
from math import log, exp, expm1, log1p


def u(x):
    return -expm1(-x)


def r(x):
    if x < 1e-4:
        return x / 2 - x * x / 6 + x ** 3 / 24
    return 1 - u(x) / x


def rp(x):  # r'(x) = (1 - e^{-x}(1+x)) / x^2
    if x < 1e-4:
        return 0.5 - x / 3 + x * x / 8
    return (1 - exp(-x) * (1 + x)) / (x * x)


def h(v):
    return 0.0 if v in (0, 1) else -v * log(v) - (1 - v) * log1p(-v)


def f(B, x):
    return B * r(x) + h(u(x)) / x


def root(B):
    lo, hi = 2 / B, 3 / B
    F = lambda s: (B + log(expm1(s))) * s * rp(s) - 1
    assert F(lo) < 0 < F(hi)
    for _ in range(200):
        m = (lo + hi) / 2
        if F(m) < 0:
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


if __name__ == "__main__":
    for B in [1024, 4096, 2 ** 14, 2 ** 16, 2 ** 18, 2 ** 20]:
        s = root(B)
        fs = f(B, s)
        assert fs <= f(B, s * 1.001) and fs <= f(B, s * 0.999)
        approx = log(B) + 2 - log(2) + (-log(B) + log(2) - 5 / 3) / B
        print(f"B={B:8d} s*B={s*B:.6f} f(s)={fs:.10f} expansion={approx:.10f} "
              f"(f-exp)*B^2/(lnB)^2={(fs-approx)*B*B/log(B)**2:.4f}")
