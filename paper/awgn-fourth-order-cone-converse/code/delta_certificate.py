#!/usr/bin/env python3
"""Certified enclosures of every numerical constant printed in the paper.

    Delta = int_0^inf [ e^{-2t} - (1-t)_+ ]_+ / t^2 dt  =  -ln t0 - 2 E_1(2 t0),

where t0 is the unique root in (0,1) of e^{-2t} = 1 - t.

Method: Arb ball arithmetic (python-flint).  Every printed inequality is checked with
`arb` comparisons, which are rigorous: `x > c` is True only if the whole ball lies above c.

  1. t0 is enclosed by bisection; each step certifies the sign of f(t) = e^{-2t} - 1 + t
     at an exactly representable midpoint.  f is convex with f(0) = 0, f'(0) = -1 and
     f(1) = e^{-2} > 0, so f < 0 on (0, t0) and f > 0 on (t0, 1]; the positive part of the
     integrand is therefore supported on [t0, inf).
  2. Closed form (proved in the paper, Proposition 1):
         int_{t0}^inf e^{-2t} t^{-2} dt = e^{-2 t0}/t0 - 2 E_1(2 t0),
         int_{t0}^1 (t - 1) t^{-2} dt   = 1 - ln t0 - 1/t0,
     and e^{-2 t0} = 1 - t0 gives Delta = -ln t0 - 2 E_1(2 t0).  As a guard against an
     algebra slip we also evaluate the un-simplified sum of the two pieces.
  3. Independent cross-check by rigorous Arb quadrature (acb.integral) of the integrand.
  4. The calibration identity int_0^inf (e^{-t} - (1-t)_+)/t^2 dt = Ein(1) - E_1(1) = gamma.
  5. The auxiliary constants printed in the text (bits, ratio to gamma, 1 - e^{-2},
     1 - e^{-1}).
"""
from flint import arb, acb, ctx

ctx.prec = 256


def f(t):
    return (-2 * t).exp() - 1 + t


# ---- 1. certified enclosure of t0 -------------------------------------------------
lo, hi = arb(1) / 2, arb(1)
assert f(lo) < 0 and f(hi) > 0
for _ in range(200):
    mid = arb(((lo + hi) / 2).mid())  # exactly representable midpoint
    fm = f(mid)
    if fm < 0:
        lo = mid
    elif fm > 0:
        hi = mid
    else:
        raise RuntimeError("sign of f(mid) not certified")
t0 = lo.union(hi)
print("t0 in", t0.str(35, radius=True))
assert t0 > arb("0.79681") and t0 < arb("0.79682")

# ---- 2. closed form ------------------------------------------------------------------
delta = -t0.log() - 2 * (2 * t0).expint(1)
pieces = ((-2 * t0).exp() / t0 - 2 * (2 * t0).expint(1)) + (1 - t0.log() - 1 / t0)
print("Delta (closed form)  in", delta.str(30, radius=True))
print("Delta (two pieces)   in", pieces.str(30, radius=True))
assert delta.overlaps(pieces)

# ---- 3. rigorous quadrature cross-check -----------------------------------------------
hi_c = acb(hi)
I1 = acb.integral(lambda x, _: ((-2 * x).exp() - 1 + x) / (x * x), hi_c, 1).real
I2 = acb.integral(lambda x, _: (-2 * x).exp() / (x * x), 1, 60).real
# missing piece over [t0, hi]: integrand is in [0, 1] there and hi - t0 <= hi - lo
missing = (hi - lo)
# tail: int_60^inf e^{-2t}/t^2 dt <= e^{-120}/(2*60^2)
tail = arb(-120).exp() / (2 * 3600)
q_lo = I1 + I2
q_hi = I1 + I2 + missing + tail
print("Delta (quadrature)   in [", q_lo.lower().str(25), ",", q_hi.upper().str(25), "]")
assert q_lo.lower() <= delta.upper() and q_hi.upper() >= delta.lower()

# ---- printed bounds on Delta (lower bounds rounded DOWN, upper bounds UP) --------------
assert delta > arb("0.0529")
assert delta > arb("0.05290") and delta < arb("0.05291")
assert delta > arb("0.0529022638891") and delta < arb("0.0529022638892")

# ---- 4. calibration: the random-coverage profile gives Euler's constant -----------------
gamma = arb.const_euler()
ein1 = acb.integral(lambda x, _: (1 - (-x).exp()) / x, acb("1e-60"), 1).real  # Ein(1) - O(1e-60)
cal = ein1 - arb(1).expint(1)
print("Ein(1) - E_1(1)      in", cal.str(30, radius=True), "  gamma =", gamma.str(30))
assert abs(cal - gamma) < arb("1e-50")
# direct quadrature of the functional with h(t) = e^{-t} (integrand <= 1/2 on [0, 1e-30];
# the quadrature near 0 suffers cancellation, so only a 1e-20 agreement is asserted)
cal2 = acb.integral(lambda x, _: ((-x).exp() - 1 + x) / (x * x), acb("1e-30"), 1).real \
    + arb(1).expint(2)
print("functional at e^-t   in", cal2.str(25, radius=True))
assert abs(cal2 - gamma) < arb("1e-20")
assert gamma > arb("0.5772") and gamma < arb("0.5773")

# ---- 5. auxiliary printed constants ------------------------------------------------------
ln2 = arb(2).log()
bits = delta / ln2
ratio = delta / gamma
print("Delta / ln 2         in", bits.str(20, radius=True))
print("Delta / gamma        in", ratio.str(20, radius=True))
assert bits > arb("0.07632") and bits < arb("0.07633")
assert ratio > arb("0.0916") and ratio < arb("0.0917")
one_m_e2 = 1 - arb(-2).exp()
one_m_e1 = 1 - arb(-1).exp()
print("1 - e^-2             in", one_m_e2.str(20, radius=True))
print("1 - e^-1             in", one_m_e1.str(20, radius=True))
assert one_m_e2 < arb("0.8647") and one_m_e1 > arb("0.6321")
# gap gamma - Delta printed as > 0.5243
assert gamma - delta > arb("0.5243") and gamma - delta < arb("0.5244")

print("ALL CERTIFIED: 0.05290 < Delta < 0.05291 (in particular Delta > 0.0529);"
      " 0.79681 < t0 < 0.79682; 0.07632 < Delta/ln2 < 0.07633; 0.0916 < Delta/gamma < 0.0917;"
      " 1-e^-2 < 0.8647; 1-e^-1 > 0.6321; 0.5243 < gamma - Delta < 0.5244")
