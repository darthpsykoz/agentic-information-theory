#!/usr/bin/env python3
"""Independent rigorous enclosure of the constant Delta in
attempts/fbl-fourth-order-term/2026-12-14-codex-scheduled.md (referee script).

    Delta = int_0^inf [ e^{-2t} - (1-t)_+ ]_+ / t^2 dt.

Method (independent of the attempt's Taylor/panel certificate):
  1. f(t) = e^{-2t} - (1-t) is convex with f(0) = 0, f'(0) = -1, f(1) > 0, so it has
     exactly one positive root t0, and the positive part of the integrand is supported on
     [t0, inf). We enclose t0 by bisection with Arb ball arithmetic (sign certified).
  2. Closed form.  int_{t0}^inf e^{-2t}/t^2 dt = e^{-2t0}/t0 - 2 E_1(2 t0) and
     int_{t0}^1 (t-1)/t^2 dt = 1 - ln t0 - 1/t0.  Using e^{-2t0} = 1 - t0 gives
          Delta = -ln t0 - 2 E_1(2 t0).
     We evaluate this with Arb on the certified ball for t0 (rigorous enclosure).
  3. Cross-check by rigorous Arb numerical integration (acb.integral) of the integrand
     on [t0_hi, 1] and [1, 40] plus explicit bounds for the remaining pieces.
  4. Calibration: the same functional applied to the random-coding coverage profile
     e^{-t} equals Euler's constant exactly: int_0^inf (e^{-t} - (1-t)_+)/t^2 dt = gamma
     (Ein(1) - E_1(1) = gamma).  Enclosed rigorously as well.
Requires python-flint (Arb).
"""
from flint import arb, acb, ctx

ctx.prec = 200


def f(t):
    return (-2 * t).exp() - 1 + t


# 1. certified root enclosure by bisection on rationals (exact endpoints as arb)
lo, hi = arb(1) / 2, arb(1)
assert f(lo) < 0 and f(hi) > 0
for _ in range(150):
    mid = (lo + hi) / 2
    mid = arb(mid.mid())  # exact midpoint
    fm = f(mid)
    if fm < 0:
        lo = mid
    elif fm > 0:
        hi = mid
    else:
        raise RuntimeError("sign not certified")
t0 = arb((lo + hi) / 2).union(lo).union(hi)
print("t0 in", t0.str(30, radius=True))

# 2. closed form
delta = -t0.log() - 2 * (2 * t0).expint(1)
print("Delta (closed form) in", delta.str(25, radius=True))
assert delta > arb("0.0528") and delta < arb("0.0530")
# attempt's printed enclosure [0.052840048461, 0.052964598999]
assert delta > arb("0.052840048461") and delta < arb("0.052964598999")

# 3. rigorous quadrature cross-check (integrand is analytic on [t0_hi, 40])
def integrand_left(x, _):
    return ((-2 * x).exp() - 1 + x) / (x * x)


def integrand_right(x, _):
    return (-2 * x).exp() / (x * x)


t0hi = acb(arb(hi))
I1 = acb.integral(integrand_left, t0hi, 1).real
I2 = acb.integral(integrand_right, 1, 40).real
# missing piece [t0, t0_hi]: integrand in [0, (t0_hi - t0)*f'(t0_hi)/t0^2] there; width < 2^-140
gap = (arb(hi) - arb(lo)) * 2  # crude bound on that piece (integrand < 1 there)
tail = (arb(-80)).exp() / (2 * 1600)  # int_40^inf e^{-2t}/t^2 <= e^{-80}/(2*40^2)
lower = I1 + I2
upper = I1 + I2 + gap + tail
print("Delta (quadrature) in [", lower.lower().str(20), ",", upper.upper().str(20), "]")
assert lower.overlaps(delta) or (lower.lower() <= delta.upper() and upper.upper() >= delta.lower())

# 4. calibration with the random-coverage profile e^{-t}
# int_1^inf e^{-t}/t^2 dt = E_2(1); the omitted piece [0,1e-30] is < 1e-30 (integrand <= 1/2)
gamma_formula = acb.integral(lambda x, _: ((-x).exp() - 1 + x) / (x * x),
                             acb("1e-30"), 1).real + arb(1).expint(2)
gamma = arb.const_euler()
print("int (e^-t - (1-t)_+)/t^2 =", gamma_formula.str(20, radius=True), " gamma =", gamma.str(20))
assert abs(gamma_formula - gamma) < arb("1e-25")

LN2 = arb(2).log()
print("Delta in bits in", (delta / LN2).str(15, radius=True))
print("Delta / gamma in", (delta / gamma).str(15, radius=True))
print("Root of e^{-2t}=1-t certified; Delta = -ln t0 - 2 E1(2 t0):", delta.str(15))
