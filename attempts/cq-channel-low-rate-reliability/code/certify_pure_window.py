"""Rigorous interval-arithmetic certificate for the pure-state binary window.

Channel: x -> |psi_x><psi_x|, |<psi_0|psi_1>| = c in (0,1).  Bits throughout.
  z = c^2, b = -log z, a = log(2/(1+z)), q = z/(1+z), tau(v) = 1/2 - sqrt(v(1-v)),
  R1     = h(tau(q))                       (left end, first LP threshold at q)
  Rright = a - b q / 2                     (right end, kappa = 1/2 for pure states)
  Rcr    = E0'(1),  E0(s) = -log(p^{1+s} + (1-p)^{1+s}),  p = (1+c)/2
  C      = h(p).
Certifies, with mpmath interval arithmetic (outward rounding), on every
subinterval of [C_LO, C_HI]:  sup R1 < inf Rright  and  sup Rright < inf Rcr.
Also prints the threshold c0 where R1 = Rright (floating point, informative)
and the small-delta behaviour (delta = 1 - z).

Run:  python3 certify_pure_window.py    (needs mpmath; ~1 min)
"""
import mpmath
from mpmath import iv, mpf

iv.dps = 30
mpmath.mp.dps = 30

C_LO, C_HI, PIECES = mpf("0.4699"), mpf("0.999"), 4000


def quantities(c, ctx, with_R1=True):
    ln2 = ctx.log(2)
    z = c * c
    q = z / (1 + z)
    R1 = None
    if with_R1:
        t = ctx.mpf(1) / 2 - ctx.sqrt(q * (1 - q))
        R1 = (-t * ctx.log(t) - (1 - t) * ctx.log(1 - t)) / ln2
    a = ctx.log(2 / (1 + z)) / ln2
    b = -ctx.log(z) / ln2
    Rright = a - b * q / 2
    p = (1 + c) / 2
    Rcr = -(p * p * ctx.log(p) + (1 - p) ** 2 * ctx.log(1 - p)) / ((p * p + (1 - p) ** 2) * ln2)
    C = (-p * ctx.log(p) - (1 - p) * ctx.log(1 - p)) / ln2
    return R1, Rright, Rcr, C, a


def check_piece(lo, hi, depth=0):
    """Return (#leaf pieces, min margin1, min margin2); bisect adaptively."""
    c = iv.mpf([lo, hi])
    # R1 is decreasing in c (q increases with c, tau decreases on q<1/2,
    # h increases on [0,1/2]); so sup R1 over the piece is R1(lo),
    # enclosed by evaluating at the point interval [lo, lo].
    R1 = quantities(iv.mpf([lo, lo]), iv)[0]
    _, Rr, Rcr, _, _ = quantities(c, iv, with_R1=False)
    # outward-rounded lower endpoints of the interval differences
    m1 = mpf((Rr - R1).a)     # <= inf Rright - sup R1
    m2 = mpf((Rcr - Rr).a)    # <= inf Rcr - sup Rright
    if m1 > 0 and m2 > 0:
        return 1, m1, m2
    assert depth < 40, (lo, hi)
    mid = (lo + hi) / 2
    n1, a1, b1 = check_piece(lo, mid, depth + 1)
    n2, a2, b2 = check_piece(mid, hi, depth + 1)
    return n1 + n2, min(a1, a2), min(b1, b2)


def certify():
    total, w1, w2 = 0, None, None
    for k in range(PIECES):
        lo = C_LO + (C_HI - C_LO) * k / PIECES
        hi = C_LO + (C_HI - C_LO) * (k + 1) / PIECES
        n, m1, m2 = check_piece(lo, hi)
        total += n
        w1 = m1 if w1 is None else min(w1, m1)
        w2 = m2 if w2 is None else min(w2, m2)
    print(f"certified on [{C_LO}, {C_HI}] with {total} leaf pieces:")
    print(f"  min (inf Rright - sup R1) = {mpmath.nstr(mpf(w1), 6)}")
    print(f"  min (inf Rcr - sup Rright) = {mpmath.nstr(mpf(w2), 6)}")


def threshold():
    g = lambda c: quantities(c, mpmath.mp)[1] - quantities(c, mpmath.mp)[0]
    c0 = mpmath.findroot(g, (mpf("0.3"), mpf("0.6")), solver="bisect")
    print(f"threshold c0 (R1 = Rright): {mpmath.nstr(c0, 10)}, z0 = {mpmath.nstr(c0**2, 10)}")


def table():
    print("c, R1, Rright, Rcr, C, a  (bits)")
    for c in ["0.5", "0.6", "0.7", "0.8", "0.9", "0.95", "0.99", "0.999", "0.9999"]:
        vals = quantities(mpf(c), mpmath.mp)
        print(c, *[mpmath.nstr(v, 8) for v in vals])


def small_delta():
    print("delta = 1 - z;  R1/Rcr  and  (Rcr - Rright)/Rcr  and  Rcr/(delta/(4 ln 2))")
    for e in range(2, 9):
        d = mpf(10) ** (-e)
        c = mpmath.sqrt(1 - d)
        R1, Rr, Rcr, C, a = quantities(c, mpmath.mp)
        print(f"  delta=1e-{e}: R1/Rcr={mpmath.nstr(R1 / Rcr, 6)}  "
              f"(Rcr-Rright)/Rcr={mpmath.nstr((Rcr - Rr) / Rcr, 6)}  "
              f"[pred (delta/4)(ln(4/delta)-1/2)={mpmath.nstr(d / 4 * (mpmath.log(4 / d) - mpf(1) / 2), 6)}]  "
              f"Rcr*4ln2/delta={mpmath.nstr(Rcr * 4 * mpmath.log(2) / d, 8)}")


if __name__ == "__main__":
    threshold()
    table()
    small_delta()
    certify()
