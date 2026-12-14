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
Printed lower bounds are interval lower ends; upper bounds are interval upper ends.
Usage (from this directory): python3 achievability_check.py   (stdlib only, < 1 s)
"""
from decimal import Decimal as D
from ivdec import I, exp, ln, sqrt

ONE = I(1)
LN2 = ln(I(2))
E = exp(ONE)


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
    line = "S=%-4s cut<=%.9f  DF>=%.9f  lattice>=%.9f" % (s, cut.hi, df.lo, lat.lo)
    if env is not None:
        line += "  envelope>=%.9f (envelope - DF >= %.3e)" % (env.lo, (env - df).lo)
    line += "  GGB-symmetric<=%.6f (lattice - GGB >= %.3e)" % (ggb.hi, (lat - ggb).lo)
    print(line)
    if env is not None:
        assert (env - df).lo > 0 and (env - lat).lo > 0
    assert (lat - ggb).lo > 0
print("tangency points: P1=(e-1)/2 in [%.9f,%.9f], P2=e-1/2 in [%.9f,%.9f]"
      % ((E - ONE).lo / 2, (E - ONE).hi / 2, (E - I(D('0.5'))).lo, (E - I(D('0.5'))).hi))
