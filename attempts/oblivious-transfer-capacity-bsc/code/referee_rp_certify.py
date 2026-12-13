#!/usr/bin/env python3
"""Independent referee re-certification of Claim 5 of
attempts/oblivious-transfer-capacity-bsc/2026-12-13-claude-opus-5-5-label-barrier.md
(written for the referee file 2026-12-13-claude-opus-5-5-referee.md).

Standard library only (decimal + fractions); does NOT reuse the attempt's mpmath code.

Rigour model
  * Every grid point (p and theta) is an exact rational (fractions.Fraction).
  * Interval endpoints are Decimals; +,-,*,/ are computed with ROUND_FLOOR / ROUND_CEILING.
  * ln and exp use Decimal.ln / Decimal.exp, which the Python docs state are correctly
    rounded (ROUND_HALF_EVEN); we widen every such result by two ulps outward.

Mathematics (independent of the attempt's branch-and-bound):
  psi_p(t) = h(t) + 2h(p) - 2h(t*p),  t*p = p + t(1-2p),  Delta(p) = max_{t in [0,1/2]} psi_p(t).
  Cell [t0,t1] subset (0,1/2]: by concavity of h,
      h(t) <= h(t0) + h'(t0)(t-t0)            (tangent at t0)
      h(t*p) >= chord of h between t0*p, t1*p (t*p is affine in t)
  so psi_p(t) <= affine function of t on the cell; its max is at an endpoint:
      U = max( psi_p(t0), h(t0) + h'(t0)(t1-t0) + 2h(p) - 2h(t1*p) ).
  Cell [0,ts]: h(t*p)-h(p) >= t(1-2p)h'(t*p) >= t(1-2p)h'(ts*p), hence
      psi_p(t) <= max_t [h(t) - A t] = log2(1+2^-A) <= 2^-A log2(e),  A = 2(1-2p)h'(ts*p).
  Grid in p: Delta nondecreasing in p, h(p)-h(2p)/2 increasing, so on [p_i,p_{i+1}] it suffices
      sup_t psi_{p_{i+1}}(t) < h(p_i) - h(2p_i)/2.
"""
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
from fractions import Fraction as F
import sys

PREC = 45
DN = Context(prec=PREC, rounding=ROUND_FLOOR)
UP = Context(prec=PREC, rounding=ROUND_CEILING)
NE = Context(prec=PREC, rounding=ROUND_HALF_EVEN)


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi

    @staticmethod
    def frac(q):
        q = F(q)
        return I(DN.divide(Decimal(q.numerator), Decimal(q.denominator)),
                 UP.divide(Decimal(q.numerator), Decimal(q.denominator)))

    def __add__(a, b):
        b = b if isinstance(b, I) else I.frac(b)
        return I(DN.add(a.lo, b.lo), UP.add(a.hi, b.hi))

    __radd__ = __add__

    def __sub__(a, b):
        b = b if isinstance(b, I) else I.frac(b)
        return I(DN.subtract(a.lo, b.hi), UP.subtract(a.hi, b.lo))

    def __rsub__(a, b):
        return I.frac(b) - a

    def __mul__(a, b):
        b = b if isinstance(b, I) else I.frac(b)
        lo = min(DN.multiply(x, y) for x in (a.lo, a.hi) for y in (b.lo, b.hi))
        hi = max(UP.multiply(x, y) for x in (a.lo, a.hi) for y in (b.lo, b.hi))
        return I(lo, hi)

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = b if isinstance(b, I) else I.frac(b)
        assert b.lo > 0
        lo = min(DN.divide(x, y) for x in (a.lo, a.hi) for y in (b.lo, b.hi))
        hi = max(UP.divide(x, y) for x in (a.lo, a.hi) for y in (b.lo, b.hi))
        return I(lo, hi)

    def __neg__(a):
        return I(-a.hi, -a.lo)


def _widen_dn(x):
    return NE.next_minus(NE.next_minus(x))


def _widen_up(x):
    return NE.next_plus(NE.next_plus(x))


def iln(a):
    assert a.lo > 0
    return I(_widen_dn(NE.ln(a.lo)), _widen_up(NE.ln(a.hi)))


def iexp(a):
    return I(_widen_dn(NE.exp(a.lo)), _widen_up(NE.exp(a.hi)))


LN2 = iln(I.frac(2))
LOG2E = I.frac(1) / LN2


def h(q):
    """binary entropy (bits) at an exact rational q in (0,1)."""
    x = I.frac(q)
    y = I.frac(1 - F(q))
    return (-(x * iln(x)) - y * iln(y)) / LN2


def hp(q):
    """h'(q) = log2((1-q)/q) at exact rational q in (0,1)."""
    return iln(I.frac(1 - F(q)) / I.frac(q)) / LN2


def star(t, p):
    return F(p) + F(t) * (1 - 2 * F(p))


def psi(p, t, hpp):
    return h(t) + 2 * hpp - 2 * h(star(t, p))


def region_I(p, ts):
    A = 2 * (1 - 2 * I.frac(p)) * hp(star(ts, p))       # interval, A > 0 here
    two_minus_A = iexp(-(A * LN2))                        # 2^{-A}
    return two_minus_A * LOG2E                            # >= log2(1+2^{-A})


def sup_psi_below(p, T, ts, max_cells=200000):
    """Certify sup_{t in [0,1/2]} psi_p(t) < T (T a Decimal lower bound). Returns (ok, cells)."""
    if not (region_I(p, ts).hi < T):
        return False, 0
    hpp = h(p)
    stack = [(F(ts), F(1, 2))]
    cells = 0
    while stack:
        t0, t1 = stack.pop()
        cells += 1
        if cells > max_cells:
            return False, cells
        u1 = psi(p, t0, hpp)
        u2 = h(t0) + hp(t0) * I.frac(t1 - t0) + 2 * hpp - 2 * h(star(t1, p))
        if max(u1.hi, u2.hi) < T:
            continue
        if t1 - t0 < F(1, 10**12):
            return False, cells
        m = (t0 + t1) / 2
        # keep fractions small: snap midpoint to a dyadic with bounded denominator
        m = F(round(m * 2**60), 2**60)
        if not (t0 < m < t1):
            return False, cells
        stack += [(t0, m), (m, t1)]
    return True, cells


def gap_lower(p):
    """certified lower bound for h(p) - h(2p)/2."""
    return (h(p) - h(2 * F(p)) / 2).lo


def certify_range(a, b, step):
    """Certify h(p)/1 - h(2p)/2 > Delta(p) i.e. h(2p)/2 < RP(p) on [a,b] with adaptive p-grid."""
    p = F(a)
    nint = 0
    total_cells = 0
    while p < b:
        s = F(step)
        while True:
            q = min(p + s, F(b))
            ok, c = sup_psi_below(q, gap_lower(p), q * q / 100)
            total_cells += c
            if ok:
                break
            s /= 2
            if s < F(1, 10**8):
                print("FAIL at p =", float(p))
                return False, nint, total_cells
        p = q
        nint += 1
    return True, nint, total_cells


def delta_enclosure(p, t_star, tol=F(1, 10**9)):
    """Delta(p) in [psi(t_star).lo, U] by bisection on a certified threshold."""
    lo_val = psi(p, t_star, h(p)).lo
    lo, hi = F(lo_val), F(1)
    while hi - lo > tol:
        mid = (lo + hi) / 2
        ok, _ = sup_psi_below(p, Decimal(mid.numerator) / Decimal(mid.denominator), p * p / 100)
        if ok:
            hi = mid
        else:
            lo = mid
    return lo_val, hi


if __name__ == "__main__":
    # Part A: h(2p)/2 < RP(p) on [1/100, 269/2000] (= [0.01, 0.1345])
    ok, nint, cells = certify_range(F(1, 100), F(269, 2000), F(1, 200))
    print(f"(A) h(2p)/2 < RP(p) for all p in [0.01, 0.1345]: {'PASS' if ok else 'FAIL'}"
          f"  ({nint} p-intervals, {cells} theta-cells)")
    # Part B: beyond the crossover: RP(0.1352) < h(0.2704)/2 using RP <= h(p) - psi_p(t) for any t
    p = F(1352, 10000)
    best = None
    for k in range(1, 500):
        t = F(k, 1000)
        v = (h(p) - psi(p, t, h(p))).hi
        if best is None or v < best[0]:
            best = (v, t)
    lab = (h(2 * p) / 2).lo
    print(f"(B) RP(0.1352) <= {float(best[0]):.8f} (t={best[1]}) < h(0.2704)/2 >= {float(lab):.8f}:",
          "PASS" if best[0] < lab else "FAIL")
    # Part C: two-sided enclosures of Delta and RP at the attempt's table points
    pts = {F(1, 1000): F(1, 10**6), F(1, 100): F(1256, 10**7), F(5, 100): F(6036, 10**6),
           F(1, 10): F(541, 10**4), F(12, 100): F(116, 1000), F(13, 100): F(174, 1000)}
    for p, ts in pts.items():
        dlo, dhi = delta_enclosure(p, ts)
        hpp = h(p)
        print(f"(C) p={float(p):<6} Delta in [{float(dlo):.10e}, {float(dhi):.10e}]  "
              f"RP in [{float(hpp.lo - Decimal(dhi.numerator) / Decimal(dhi.denominator)):.8f}, "
              f"{float(hpp.hi - dlo):.8f}]  h(2p)/2={float((h(2*p)/2).lo):.8f}")
    sys.exit(0 if ok else 1)
