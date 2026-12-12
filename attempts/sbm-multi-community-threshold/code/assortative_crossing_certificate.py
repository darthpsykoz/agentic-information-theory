"""Exact-rational certificate: the published information-theoretic achievability
criteria for the symmetric q-community SBM do not cross Kesten-Stigum in the
assortative regime for q <= 10.

Notation (natural logs).  d = (a+(q-1)b)/q, lam = (a-b)/(q d) in (0,1).
F(x) = (1/q)[(1+(q-1)x)ln(1+(q-1)x) + (q-1)(1-x)ln(1-x)],  H(x) = F(x)/x^2.
Chord bound (H convex on [0,1], H(0+)=(q-1)/2, H(1)=ln q):
    H(lam) <= C(lam) := (1-lam)(q-1)/2 + lam ln q.
Survival s in (0,1) of Poisson(d) GW tree: d = -ln(1-s)/s; Abbe-Sandon's
f(tau,d) = (1-tau)/(1-tau/d) equals (s+(1-s)ln(1-s))/s^2 (tau = d(1-s)).

Part 0 (Theorem 1): first-moment crossing iff H(lam) > 2 ln q;
    assortative sup H = (q-1)/2, so crossing iff (q-1)/2 > 2 ln q (q >= 11);
    disassortative sup H = (q-1)^2 ln(q/(q-1)), crossing iff q >= 5.
Part I : 2 ln q * f(s) >= C(lam(s)), lam(s) = d(s)^(-1/2), for s in [S0, 1).
         (s in (0, S0] is handled analytically in the attempt file.)
Part II: C(lam) + 2 ln2 exp(-(1+(q-1)lam)/(q lam^2)) <= 2 ln q, lam in (0,1].
Part III: 2 ln2 exp(-1/q) <= ln q.

Run: python3 assortative_crossing_certificate.py   (pure stdlib, ~seconds)
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, floor, ceil

TERMS = 40
SCALE = 10 ** 40


def _log_series(x):
    """Enclose ln x for 1 <= x <= 2 via atanh series."""
    z = (x - 1) / (x + 1)
    sq = z * z
    power = z
    partial = Q(0)
    for i in range(TERMS):
        partial += 2 * power / (2 * i + 1)
        power *= sq
    tail = 2 * power / ((2 * TERMS + 1) * (1 - sq))
    return partial, partial + tail


LN2 = _log_series(Q(2))


def _round(lo, hi):
    return Q(floor(lo * SCALE), SCALE), Q(ceil(hi * SCALE), SCALE)


@lru_cache(maxsize=None)
def ln(x):
    """Rational enclosure (lo, hi) of ln x, x > 0 rational."""
    x = Q(x)
    assert x > 0
    e = 0
    while x < 1:
        x *= 2
        e -= 1
    while x > 2:
        x /= 2
        e += 1
    lo, hi = _log_series(x)
    sh = [e * v for v in LN2]
    return _round(lo + min(sh), hi + max(sh))


def exp_neg_upper(y):
    """Upper bound on exp(-y) for rational y >= 0: 1 / (Taylor partial sum of e^y)."""
    y = Q(y)
    assert y >= 0
    s, term = Q(1), Q(1)
    for k in range(1, 60):
        term = term * y / k
        s += term
    return 1 / s


def sqrt_lower(v, N=10 ** 30):
    v = Q(v)
    return Q(isqrt(floor(v * N * N)), N)


def d_upper(s):
    """Upper bound of d(s) = -ln(1-s)/s."""
    return -ln(1 - s)[0] / s


def f_lower(s):
    """Lower bound of f(s) = (s + (1-s) ln(1-s))/s^2."""
    return (s + (1 - s) * ln(1 - s)[0]) / (s * s)


def C_upper_at(q, lam_lo, lam_hi, lnq_hi):
    """C is affine in lam: max over [lam_lo, lam_hi] is at an endpoint."""
    def C(l):
        return (1 - l) * Q(q - 1, 2) + l * lnq_hi
    return max(C(lam_lo), C(lam_hi))


def part0():
    out = []
    for q in range(3, 16):
        lnq_lo, lnq_hi = ln(q)
        assort = Q(q - 1, 2) > 2 * lnq_hi
        assort_no = Q(q - 1, 2) < 2 * lnq_lo
        lr = ln(Q(q, q - 1))
        dis = (q - 1) ** 2 * lr[0] > 2 * lnq_hi
        dis_no = (q - 1) ** 2 * lr[1] < 2 * lnq_lo
        assert assort != assort_no and dis != dis_no  # decided rigorously
        out.append((q, assort, dis))
    return out


def part1(q, S0=Q(3, 10), n=4000):
    """Cover [S0, 1) by n uniform cells plus the last cell [1 - 1/n', 1)."""
    lnq_lo, lnq_hi = ln(q)
    worst = None
    # cells [s_i, s_{i+1}] with geometric refinement near 1
    pts = [S0 + (1 - S0) * Q(i, n) for i in range(n)]
    # refine last cell towards 1: s = 1 - 10^-k
    tail = [1 - Q(1, 10 ** k) for k in range(4, 13)]
    pts = [p for p in pts if p < tail[0]] + tail
    for s0, s1 in zip(pts, pts[1:]):
        # on [s0,s1]: f >= f(s0) (f increasing); lam = d^-1/2, d increasing in s,
        # so lam in [d(s1)^-1/2, d(s0)^-1/2] with d(s1) <= d_upper(s1), d(s0) >= 1.
        lam_lo = sqrt_lower(1 / d_upper(s1))
        lam_hi = Q(1)  # refined below: lam(s0) = d(s0)^(-1/2) <= 1/sqrt(d_lo)
        d_lo = -ln(1 - s0)[1] / s0  # -ln(1-s0) >= -(upper bound of ln(1-s0))
        if d_lo > 1:
            # lam_hi <= 1/sqrt(d_lo): get rational upper bound
            r = sqrt_lower(d_lo)
            lam_hi = min(Q(1), 1 / r)
        lhs = 2 * lnq_lo * f_lower(s0)
        rhs = C_upper_at(q, lam_lo, lam_hi, lnq_hi)
        slack = lhs - rhs
        if worst is None or slack < worst[0]:
            worst = (slack, s0, s1)
        assert slack > 0, (q, float(s0), float(s1), float(slack))
    # final cell [1 - 1e-12, 1): f >= f(s_last), C <= (q-1)/2 (lam >= 0)
    s_last = pts[-1]
    slack = 2 * lnq_lo * f_lower(s_last) - Q(q - 1, 2)
    assert slack > 0, (q, "final", float(slack))
    worst = min(worst, (slack, s_last, Q(1)))
    return worst


def part1_local(q, S0=Q(3, 10)):
    """Analytic bound for s in (0,S0]: needs
       (ln q)/3 >= ((q-1)/2 - ln q) * (1/4 + S0/(6(1-S0)))  (for q >= 4)."""
    lnq_lo, lnq_hi = ln(q)
    coeff = Q(q - 1, 2) - lnq_lo  # upper bound of (q-1)/2 - ln q
    if coeff <= 0:
        return True
    return lnq_lo / 3 >= coeff * (Q(1, 4) + S0 / (6 * (1 - S0)))


def part2(q, n=4000):
    lnq_lo, lnq_hi = ln(q)
    worst = None
    pts = [Q(i, n) for i in range(n + 1)]
    for l0, l1 in zip(pts, pts[1:]):
        # exponent y(lam) = (1+(q-1)lam)/(q lam^2) decreasing in lam -> exp(-y) <= exp(-y(l1))
        y1 = (1 + (q - 1) * l1) / (q * l1 * l1)
        e = exp_neg_upper(y1)
        lhs = C_upper_at(q, l0, l1, lnq_hi) + 2 * LN2[1] * e
        slack = 2 * lnq_lo - lhs
        if worst is None or slack < worst[0]:
            worst = (slack, l0, l1)
        assert slack > 0, (q, float(l0), float(l1), float(slack))
    return worst


def part3(q):
    return 2 * LN2[1] * exp_neg_upper(Q(1, q)) < ln(q)[0]


if __name__ == "__main__":
    print("Part 0: first-moment crossing (q, assortative?, disassortative?)")
    for row in part0():
        print("  ", row)
    for q in range(3, 11):
        w1 = part1(q)
        loc = part1_local(q)
        w2 = part2(q)
        p3 = part3(q)
        print(f"q={q}: PartI min slack {float(w1[0]):.3e} at s in [{float(w1[1]):.6f},{float(w1[2]):.6f}],"
              f" local(s<=0.3) {loc}; PartII min slack {float(w2[0]):.3e} at lam in"
              f" [{float(w2[1]):.4f},{float(w2[2]):.4f}]; PartIII {p3}")
        assert loc and p3
    print("ALL CHECKS PASSED: Abbe-Sandon Thm 2 / BMNN criteria do not cross KS for assortative q=3..10")
