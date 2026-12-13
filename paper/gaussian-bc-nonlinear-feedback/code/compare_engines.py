"""Certificate driver for the paper (exact rational arithmetic in the decisions).

For every row of Table II it
  (1) runs engine A (engine_a.py: LDL reduction + Hermite orthogonality) and engine B
      (engine_b.py: per-message affine forms + exact covariance + Isserlis recursion),
  (2) checks that the two engines return IDENTICAL rationals E, B1, B2,
  (3) checks (engine B) that the conditional block energy e(u1,u2) is the same rational for all
      four message pairs (Lemma 3),
  (4) checks W - E/2 > 0 exactly, W = s1sq*B1 + s2sq*B2, and certifies a 6-digit floor of W/E,
  (5) prints outward-rounded derived constants: P0 = E/n (rounded down), and for symmetric rows the
      certified sum rate W/(n ln 2) at P0 (rounded down), an upper bound on the linear-feedback sum
      capacity log2 t, (t+1)^2 (t-1) = 2 P0 t (rounded up), and a lower bound on their ratio.
Logarithms in step (5) use Python's decimal module at 60 digits with a 1e-40 safety margin, applied
in the conservative direction; the exact rational t-bracket is obtained by bisection.

Usage:  python3 compare_engines.py [label ...]     (default: all four rows; ~4 min in total)
"""
import sys, time
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
import engine_b
from engine_a import build, moments, lb
from run_certificates import CERTS

getcontext().prec = 60
MARGIN = Decimal(10) ** -40
LN2 = Decimal(2).ln()


def dec(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def t_bracket(P, iters=200):
    """Exact rationals lo < t < hi with (t+1)^2 (t-1) = 2 P t, t > 1 (f increasing on t >= 1)."""
    f = lambda t: (t + 1) ** 2 * (t - 1) - 2 * P * t
    lo, hi = Fr(1), Fr(2)
    assert f(lo) < 0 < f(hi)
    for _ in range(iters):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return lo, hi


for lab in sys.argv[1:] or list(CERTS):
    t0 = time.time()
    prm, s1, s2 = CERTS[lab]
    tot = engine_b.run(prm, s1, s2, verbose=False)
    b = build(prm, Fr)
    B1 = lb(moments(b["F1"], b["u1"], b["var"]), s1)
    B2 = lb(moments(b["F2"], b["u2"], b["var"]), s2)
    same = (tot["E"] == b["E"], tot["B"][0] == B1, tot["B"][1] == B2)
    eu_const = len(set(tot["Eu"].values())) == 1
    W, E = tot["W"], tot["E"]
    n = prm["R0"] + prm["R1"] + 1
    ratio = W / E
    fl = Fr(int(ratio * 10 ** 6), 10 ** 6)
    P0 = E / n
    print(f"== {lab}: n = {n}", flush=True)
    print(f"   engines identical (E,B1,B2): {same};  e(u) equal for all four u: {eu_const}")
    print(f"   W - E/2 > 0 exactly: {W - E / 2 > 0};  bits(numerator of W-E/2) = {(W - E / 2).numerator.bit_length()}")
    print(f"   W/E >= {fl} (exact check: {ratio >= fl});  W/E ~ {float(ratio):.10f}")
    print(f"   E ~ {float(E):.10f};  B1 ~ {float(B1):.10f};  B2 ~ {float(B2):.10f} [nats per block]")
    P0_dn = Fr(int(P0 * 10 ** 9), 10 ** 9)
    print(f"   P0 = E/n >= {float(P0_dn):.9e} (rounded down, exact check {P0 >= P0_dn})")
    if prm["s1sq"] == prm["s2sq"] == 1:
        lo, hi = t_bracket(P0)
        cert_dn = (dec(W) / (n * LN2)) - MARGIN          # certified sum rate at P0 [bits/use]
        clf_up = (dec(hi).ln() / LN2) + MARGIN           # C_LF,sum(P0) = log2 t < log2 hi
        barrier = dec(P0) / (2 * LN2)
        print(f"   certified FB sum rate at P0 >= {cert_dn:.7e} bits/use (rounded down: "
              f"{Decimal(int(cert_dn * 10 ** 9)) / 10 ** 9:.6e})")
        print(f"   C_LF,sum(P0) = log2 t <= {clf_up:.7e}  (rounded up: {(Decimal(int(clf_up * 10 ** 9)) + 1) / 10 ** 9:.6e});"
              f"  P0/(2 ln 2) ~ {barrier:.7e}")
        print(f"   ratio certified/C_LF >= {(cert_dn / clf_up):.7f}")
        for kk, Bk in ((1, B1), (2, B2)):
            thr = dec(Bk) / (n * LN2) - MARGIN               # rate threshold B_k/(n ln 2) at P0
            print(f"   R{kk} threshold B{kk}/(n ln 2) >= {Decimal(int(thr * 10 ** 12)) / 10 ** 12:.8e} bits/use")
    # explicit 6-digit bounds quoted in Proposition 2 of the paper (exact checks)
    QUOTED = {"R40sym": (Fr(31831, 10 ** 6), Fr(32082, 10 ** 6), Fr(127497, 10 ** 6))}
    if lab in QUOTED:
        b1, b2, eu = QUOTED[lab]
        print(f"   exact checks B1 >= {float(b1)}: {B1 >= b1};  B2 >= {float(b2)}: {B2 >= b2};  E <= {float(eu)}: {E <= eu}")
    print(f"   time {time.time() - t0:.0f}s", flush=True)
