# Effective (finite-q) versions of the two bounds in
# attempts/qary-deletion-channel/2026-12-12-codex-scheduled.md, Claim 2.
# All quantities in nats; ell = (ln 2) L(q).  B = ln q.
#
# Lower bound (repetition, codex eq. (8), with the flag term kept sharp):
#   ell >= LB(q) = max_s [ B (1 - r(s)) - h(u(s))/s - h(min(1/2, u(s)/(s q))) ].
#
# Upper bound (codex converse with free parameters s, w, t, see attempt file, Claim 3):
#   ell <= UB(q; s, w, t) = sup_{0 < x <= t} Phi(x) + (H(Pois(t)) + E G(K)) / t,
#   Phi(x) = ln(x/s) - 1 + A (1 - r(x)) + max(0, D - e^{-x}/(2x)) r(x),
#   Z = e^s - 1, A = B + ln Z, D = -ln w + ln Z,
#   G(k) = sum_{i=0}^{k-1} ln(1 + min(i, q) max(w - 1/q, 0)),  K ~ Pois(t).
# The sup is bounded rigorously (up to float rounding, covered by a 1e-9 margin)
# on a geometric grid: on [a, b], ln(x/s) <= ln(b/s); A(1 - r(x)) <= A(1 - r(a))
# (A > 0 is asserted, r increasing); max(0, D - e^{-x}/(2x)) is nondecreasing and
# nonnegative, r nondecreasing, so their product is <= its value at b.
# Below the first grid point x0, Phi(x) <= ln(x0/s) - 1 + A + max(0, D - e^{-x0}/(2 x0)) r(x0)
# (all three terms bounded at x0 the same way, with 1 - r <= 1).
from math import log, exp, expm1, log1p, lgamma, ceil
import numpy as np
from scipy.special import gammaln


def u(x):
    return -expm1(-x)


def r(x):
    if x < 1e-4:
        return x / 2 - x * x / 6 + x ** 3 / 24
    return 1 - u(x) / x


def rv(x):
    x = np.asarray(x, dtype=float)
    small = x < 1e-4
    xs = np.where(small, 1.0, x)
    big = 1 + np.expm1(-xs) / xs
    ser = x / 2 - x * x / 6 + x ** 3 / 24
    return np.where(small, ser, big)


def h(v):
    return 0.0 if v <= 0 or v >= 1 else -v * log(v) - (1 - v) * log1p(-v)


def lower(q, grid=4000):
    B = log(q)
    best, arg = -1e9, None
    for i in range(1, grid):
        s = 10 ** (-4 + 6 * i / grid)  # s in (1e-4, 1e2)
        val = B * (1 - r(s)) - h(u(s)) / s - h(min(0.5, u(s) / (s * q)))
        if val > best:
            best, arg = val, s
    return best, arg


def tail_terms(q, w, t):
    """Upper bound on H(Pois(t)) + E G(K) (nats), K ~ Pois(t).

    Truncation at kmax = t + 40 sqrt(t) + 200 leaves Poisson tail mass below
    1e-300; the omitted parts of H and E G are far below the 1e-6 margin."""
    kmax = int(ceil(t + 40 * (t ** 0.5) + 200))
    k = np.arange(kmax + 1, dtype=float)
    logp = -t + k * log(t) - gammaln(k + 1)
    p = np.exp(logp)
    HK = float(-(p * logp).sum())
    c = max(w - 1 / q, 0.0)
    inc = np.log1p(np.minimum(k, q) * c)          # increment from k to k+1
    G = np.concatenate(([0.0], np.cumsum(inc)[:-1]))  # G(k) = sum_{i<k} inc[i]
    EG = float((p * G).sum())
    assert abs(p.sum() - 1) < 1e-6  # lgamma rounding at large k
    return HK + EG + 1e-6


def sup_phi(q, s, w, t, pts=20000):
    B = log(q)
    Z = expm1(s)
    A = B + log(Z)
    D = -log(w) + log(Z)
    assert A > 0
    x0 = 1e-8
    best = log(x0 / s) - 1 + A + max(0.0, D - exp(-x0) / (2 * x0)) * r(x0)
    xs = np.geomspace(x0, t, pts + 1)
    xs[-1] = t
    a, b = xs[:-1], xs[1:]
    val = np.log(b / s) - 1 + A * (1 - rv(a)) + np.maximum(0.0, D - np.exp(-b) / (2 * b)) * rv(b)
    return max(best, float(val.max())) + 1e-9


def upper(q, s, w, t, pts=200000):
    return sup_phi(q, s, w, t, pts) + tail_terms(q, w, t) / t


def optimize_upper(q):
    """Coarse parameter search (grid of 4000 points), then a fine re-evaluation
    (200000 points) of the selected parameters; only the fine value is reported."""
    B = log(q)
    svals = [c / B for c in (0.5, 1, 1.5, 2, 2.5, 3, 4, 6)] + [0.05, 0.1, 0.2, 0.5, 1.0]
    svals = [s for s in svals if B + log(expm1(s)) > 0]
    best = (1e9, None)
    for logt in [0.5 * k for k in range(1, 27)]:
        t = exp(logt)
        for wexp in [0.5, 1, 1.5, 2, 2.5, 3, 4]:
            w = t ** (-wexp)
            tail = tail_terms(q, w, t) / t
            for s in svals:
                val = sup_phi(q, s, w, t, 4000) + tail
                if val < best[0]:
                    best = (val, (s, w, t))
    s, w, t = best[1]
    return upper(q, s, w, t), best[1]


if __name__ == "__main__":
    import sys
    LN2 = log(2)
    exps = [int(a) for a in sys.argv[1:]] or [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 32, 48, 64, 128, 256, 512]
    print("q | log2 q | LB bits (s) | UB bits (s,w,t) | log2 q - 1 + 0.4143 (Rahmati-Duman + Dalai)")
    for e in exps:
        q = 2 ** e
        lb, sl = lower(q)
        ub, par = optimize_upper(q)
        rd = e - 1 + 0.4143
        print(f"2^{e} | {e} | {lb/LN2:.4f} ({sl:.4g}) | {ub/LN2:.4f} "
              f"(s={par[0]:.6g}, w={par[1]:.6g}, t={par[2]:.6g}) | {rd:.4f}", flush=True)
