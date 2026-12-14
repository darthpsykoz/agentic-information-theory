"""Interval evaluation of the achievable rates used in Proposition 2, Corollary 1 and
Remark 3 of "The Cut-Set Bound Is Not Tight for the Symmetric Gaussian Two-Way Relay
Channel" (uses ivdec.py: 80-digit decimal intervals with directed rounding).

Rates in bits per channel use, S = common SNR:
  cut-set        (1/2) log2(1+S)
  DF             (1/4) log2(1+2S)
  lattice        (1/2) log2(1/2+S)
  envelope       (1+2S)/(4 e ln 2)        for S in [(e-1)/2, e-1/2]
  GGB upper      (1/2) log2((S + a(1+S))/2), a = sqrt(S/(1+S))   (Remark 3; an upper bound
                 on the symmetric rate of the lattice region discussed there)
Printed lower bounds are interval lower ends rounded down; upper bounds are interval upper ends rounded up.
Usage (from this directory): python3 achievability_check.py   (stdlib only, < 1 s)
"""
from decimal import Decimal as D, ROUND_FLOOR, ROUND_CEILING
from ivdec import I, exp, ln, sqrt

ONE = I(1)
LN2 = ln(I(2))
E = exp(ONE)


def lo9(d):
    """Round the Decimal d DOWN to 9 decimals (printed lower bounds)."""
    return d.quantize(D("1e-9"), rounding=ROUND_FLOOR)


def hi9(d):
    """Round the Decimal d UP to 9 decimals (printed upper bounds)."""
    return d.quantize(D("1e-9"), rounding=ROUND_CEILING)


def log2(z):
    return ln(z) / LN2


for s in ("0.1", "0.5", "1", "1.5", "2", "3", "10", "100"):
    S = I(D(s))
    cut = log2(ONE + S) / 2
    df = log2(ONE + 2 * S) / 4
    lat_arg = I(D("0.5")) + S
    lat = log2(lat_arg) / 2
    p1 = (E - ONE) / 2
    p2 = E - I(D("0.5"))
    in_env = S.lo >= p1.hi and S.hi <= p2.lo
    env = (ONE + 2 * S) / (4 * E * LN2) if in_env else None
    a = sqrt(S / (ONE + S))
    ggb = log2((S + a * (ONE + S)) / 2) / 2
    line = "S=%-4s cut<=%s  DF>=%s  lattice>=%s" % (s, hi9(cut.hi), lo9(df.lo), lo9(lat.lo))
    if env is not None:
        line += "  envelope>=%s (envelope - DF >= %s)" % (lo9(env.lo), lo9((env - df).lo))
    line += "  GGB-symmetric<=%s (lattice - GGB >= %s)" % (hi9(ggb.hi), lo9((lat - ggb).lo))
    print(line)
    if env is not None:
        assert (env - df).lo > 0 and (env - lat).lo > 0
    assert (lat - ggb).lo > 0
print("tangency points: P1=(e-1)/2 in [%s,%s], P2=e-1/2 in [%s,%s]"
      % (lo9((E - ONE).lo / 2), hi9((E - ONE).hi / 2), lo9((E - I(D('0.5'))).lo), hi9((E - I(D('0.5'))).hi)))
