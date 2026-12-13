"""Certified numerics for "A Spherical-Code Upper Bound for Perfect Hashing".

Requires mpmath (tested with mpmath 1.3.0).  Run from this directory:

    python3 certify_bounds.py > certify_bounds.out.txt

What is certified (all interval arithmetic with mpmath.iv at 256 bits; FK_k and every
comparison value are exact rationals):

(1) Proposition 1 / Table I.  For k = 4..13 let FK = k!/k^(k-1) and
        Phi(r) = r - (k-1) K(1 - r/FK),
        K(s) = (1+S)/(2S) log2((1+S)/(2S)) - (1-S)/(2S) log2((1-S)/(2S)),  S = sqrt(1-s^2).
    Phi is strictly increasing on (0, FK) and rho_k is its unique zero.  For decimals
    r_lo < r_hi we verify Phi(r_lo) < 0 < Phi(r_hi), hence rho_k in (r_lo, r_hi).  The check is
    done with two algebraically different forms of K (the sin-theta form above and the
    u-form K = (1+u)log2(1+u) - u log2 u, u = ((1-s^2)^(-1/2) - 1)/2); both must pass.
    The printed upper value in the paper is r_hi (an upper bound, rounded up).

(2) Comparison with earlier values (k=4: the author's preprint 0.309011 and DGR 0.31477).  Published values are themselves rounded upwards by their
    authors; we therefore compare r_hi against (published value - one unit in its last printed
    digit), which is a lower bound for the exact published bound.  "improves" means
    r_hi < published - ulp.  For k = 6 we certify the opposite: r_lo > published.

(3) Remark on R_6.  Exact rational separation probability P = 2815/46656 of six independent
    uniform draws from the inner code C(6,3,2) (ternary simplex code of dimension 2 with free
    binary components, 144 words of length 4), by exhaustive enumeration of the 9^6 tuples of
    simplex parts; then the certified lower bound  -(1/20) log2(1 - P)  >  0.0044890959.

(4) Uncertified floating-point values of 1 - rho_k/FK_k for k = 13, 20, 30 (used only in a
    heuristic remark).
"""
import itertools
from collections import Counter
from fractions import Fraction as Fr
from math import factorial

from mpmath import iv, mp

iv.prec = 256
mp.prec = 256
LN2 = iv.log(iv.mpf(2))


def ivq(q):
    q = Fr(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def K_sin(s):
    S = iv.sqrt(1 - s * s)
    A = (1 + S) / (2 * S)
    B = (1 - S) / (2 * S)
    return (A * iv.log(A) - B * iv.log(B)) / LN2


def K_u(s):
    u = (1 / iv.sqrt(1 - s * s) - 1) / 2
    return ((1 + u) * iv.log(1 + u) - u * iv.log(u)) / LN2


def FK(k):
    return Fr(factorial(k), k ** (k - 1))


def Phi(k, r, Kf):
    """Interval enclosure of r - (k-1) K(1 - r/FK)."""
    return ivq(r) - (k - 1) * Kf(ivq(1 - Fr(r) / FK(k)))


def root_float(k):
    lo, hi = Fr(0), FK(k)
    for _ in range(80):
        mid = (lo + hi) / 2
        if mp.mpf(Phi(k, mid, K_sin).mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo


def bracket(k, digits):
    """Decimal bracket with `digits` significant digits around rho_k."""
    x = root_float(k)
    e = 0
    while Fr(10) ** (e + 1) <= x:
        e += 1
    while Fr(10) ** e > x:
        e -= 1
    unit = Fr(10) ** (e - digits + 1)
    n = (x / unit).__floor__()
    r_lo, r_hi = n * unit, (n + 1) * unit
    for Kf in (K_sin, K_u):
        assert Phi(k, r_lo, Kf).b < 0, (k, "lower", Kf.__name__)
        assert Phi(k, r_hi, Kf).a > 0, (k, "upper", Kf.__name__)
    return r_lo, r_hi


# Best previously published upper bounds (value as printed, unit of last printed digit, source).
PUBLISHED = {
    4: (Fr("0.309011"), Fr("0.000001"), "author's earlier preprint (coupling + q=4 MRRW1); journal best 0.31477 [DGR 2020] checked below"),
    5: (Fr("0.16894"), Fr("0.00001"), "Della Fiore-Costa-Dalai (IEEE T-IT 2022), Table 1"),
    6: (Fr("0.08475"), Fr("0.00001"), "Della Fiore-Costa-Dalai, Table 1"),
    7: (Fr("0.04090"), Fr("0.00001"), "Della Fiore-Costa-Dalai, Table 1"),
    8: (Fr("0.01889"), Fr("0.00001"), "Della Fiore-Costa-Dalai, Table 1"),
    9: (Fr("8.4288e-3"), Fr("1e-7"), "Guruswami-Riazanov method, Della Fiore-Costa-Dalai Table 3"),
    10: (Fr("3.6287e-3"), Fr("1e-7"), "same"),
    11: (Fr("1.53895e-3"), Fr("1e-8"), "same"),
    12: (Fr("6.44678e-4"), Fr("1e-9"), "same"),
    13: (Fr("2.672760e-4"), Fr("1e-10"), "same"),
}

# Values of rho_k printed in Table I of the paper (rounded up from r_hi).
PRINTED = {4: "0.2925154", 5: "0.1664079", 6: "0.0852336", 7: "0.0408225", 8: "0.0186909",
           9: "8.29113e-3", 10: "3.59343e-3", 11: "1.530069e-3", 12: "6.424650e-4", 13: "2.667302e-4"}

print("(1)-(2) Certified brackets for rho_k and comparison with published bounds")
for k in range(4, 14):
    r_lo, r_hi = bracket(k, 9)
    pub, ulp, src = PUBLISHED[k]
    fk = FK(k)
    line = (f"k={k:2d}  FK={float(fk):.7g}  rho_k in ({float(r_lo):.9g}, {float(r_hi):.9g})"
            f"  1-rho/FK in ({float(1 - r_hi / fk):.4g}, {float(1 - r_lo / fk):.4g})"
            f"  printed={PRINTED[k]}  published={float(pub):.7g} [{src}]")
    printed = Fr(PRINTED[k])
    assert printed >= r_hi, (k, "printed value must be an upper bound")
    if k != 6:
        assert printed < pub - ulp, (k, "printed value must beat the published value")
    if r_hi < pub - ulp:
        gain = (pub - ulp - r_hi) / pub
        line += f"  IMPROVES (relative gain >= {float(gain) * 100:.2f}%)"
    else:
        assert k == 6 and r_lo > pub, k
        line += f"  does NOT improve (rho_k > {float(r_lo):.9g} > {float(pub)})"
    print(line)
    # Every rho_k is strictly below FK_k
    assert r_hi < fk
    if k == 4:
        # also beat the best journal value, Dalai-Guruswami-Radhakrishnan (IEEE T-IT 2020): 0.31477
        assert Fr(PRINTED[4]) < Fr("0.31477") - Fr("0.00001")
        print("     k=4 also below 0.31477 - 1e-5 [Dalai-Guruswami-Radhakrishnan, IEEE T-IT 2020, abstract]")

# (3) Exact separation probability for the inner code C(6,3,2)
pts = [(1, 0), (0, 1), (1, 1), (1, 2)]          # one vector per 1-dim subspace of F_3^2
us = [(a, b) for a in range(3) for b in range(3)]
fail = Fr(0)
hist = Counter()
for tup in itertools.product(range(9), repeat=6):
    j = 0
    for p0, p1 in pts:
        c = Counter((us[t][0] * p0 + us[t][1] * p1) % 3 for t in tup)
        j += all(c[x] == 2 for x in range(3))
    hist[j] += 1
for j, cnt in hist.items():
    fail += Fr(cnt, 9 ** 6) * Fr(7, 8) ** j
P = 1 - fail
assert P == Fr(2815, 46656), P
lb = -iv.log(ivq(fail)) / LN2 / 20
assert lb.a > ivq(Fr("0.0044890959")).b
B6 = -iv.log(ivq(1 - Fr(factorial(6), 6 ** 6))) / LN2 / 5
print(f"(3) C(6,3,2): balanced-coordinate histogram {dict(sorted(hist.items()))}; P(sep) = {P};"
      f" -(1/20)log2(1-P) in [{mp.nstr(mp.mpf(lb.a), 14)}, {mp.nstr(mp.mpf(lb.b), 14)}] > 0.0044890959;"
      f" random-coding B_6 in [{mp.nstr(mp.mpf(B6.a), 14)}, {mp.nstr(mp.mpf(B6.b), 14)}]")
assert lb.a > B6.b and lb.a > ivq(Fr("0.004488")).b

# (4) Uncertified: relative gap 1 - rho_k/FK_k for larger k (heuristic remark only)
for k in (13, 20, 30):
    x = root_float(k)
    print(f"(4) [float, not certified] k={k}: 1 - rho_k/FK_k ~ {float(1 - x / FK(k)):.3g}")

print("ALL CERTIFIED")
