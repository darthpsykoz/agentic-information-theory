"""Rigorous (ball-arithmetic) enclosures of the divergence profile of a symmetric
Gaussian mixture, unit noise, natural logarithms.

A symmetric finite input Q is given by groups (r_g, w_g): r_g = 0 is one atom at 0 with
mass w_g, r_g > 0 is the pair +-r_g carrying total mass w_g.  Its output density is
q = phi * M with  M(y) = sum_g w_g exp(-r_g^2/2) cosh(r_g y).

    f_q(x) = D(N(x,1) || q) = x^2/2 - E log M(x+Z),
    f_q'(x) = x - E m(x+Z),     m = M'/M  (posterior mean),
    f_q''(x) = 1 - E m'(x+Z) <= 1      (m' = posterior variance >= 0).

E g(x+Z) is computed by the trapezoid rule on t = k h, |k| <= K, with a proved error
radius (Trefethen-Weideman, SIAM Rev. 2014, Thm 5.1, plus an explicit lattice tail):
  * strip |Im t| <= s, s = pi/(3R), R = max r_g: Re M >= M(Re)/2, |M| <= M(Re),
    so |log M| <= (u^2+R^2)/2 + log 2 + pi/2 and |m| <= 2R there;
  * |phi(t+iv)| = phi(t) e^{v^2/2};
  * lattice tail |t| > T: |log M(u)| <= (u^2+R^2)/2 on the real line, |m| <= R.
All error radii are added to the returned balls.
"""
from flint import arb, ctx

ctx.prec = 96
HSTEP = arb(1) / 40          # h = 0.025
KMAX = 440                   # T = K h = 11
T = KMAX * HSTEP
PI = arb.pi()
SQ2PI = (2 * PI).sqrt()
WTS = []                     # h * phi(k h) for k = -K..K
TK = []
for k in range(-KMAX, KMAX + 1):
    t = k * HSTEP
    TK.append(t)
    WTS.append(HSTEP * (-(t * t) / 2).exp() / SQ2PI)
PHI_T = (-(T * T) / 2).exp() / SQ2PI


def _errors(x, R):
    """Error radii (values, derivative) for E log M(x+Z) and E m(x+Z)."""
    s = PI / (3 * R)
    damp = 2 / ((2 * PI * s / HSTEP).exp() - 1)
    ev = arb(s * s / 2).exp() * ((x * x + 1 + R * R) / 2 + arb(2).log() + PI / 2)
    ed = arb(s * s / 2).exp() * 2 * R
    c = ((abs(x) / T + 1) ** 2 + (R / T) ** 2) / 2
    tail_v = 2 * c * (T + 1 / T) * PHI_T          # covers both tails, c t^2 >= |log M|
    tail_d = 2 * R * PHI_T / T
    return (damp * ev + tail_v).upper(), (damp * ed + tail_d).upper()


def fprofile(groups, x):
    """Enclosures (f_q(x), f_q'(x)) for a fixed symmetric mixture and real x (arb)."""
    R = max(arb(r) for r, _ in groups)
    coef = [(arb(r), arb(w) * (-(arb(r) ** 2) / 2).exp() / (1 if r == 0 else 2)) for r, w in groups]
    sv = arb(0); sd = arb(0)
    for t, wt in zip(TK, WTS):
        y = x + t
        M = arb(0); Mp = arb(0)
        for r, c in coef:
            if r == 0:
                M += c
            else:
                e = (r * y).exp(); ei = 1 / e
                M += c * (e + ei)
                Mp += c * r * (e - ei)
        sv += wt * M.log()
        sd += wt * (Mp / M)
    ev, ed = _errors(arb(x), R)
    Elog = sv + arb(0, ev)
    Em = sd + arb(0, ed)
    return x * x / 2 - Elog, x - Em


def box_upper(groups, x0, w):
    """Upper bound of f_q on [x0-w, x0+w] from f(x0), f'(x0) and f'' <= 1."""
    f, fp = fprofile(groups, x0)
    return (f + abs(fp) * w + arb(w) ** 2 / 2).upper()


def mutual_info_lower(groups):
    """Lower end of an enclosure of I(Q) = sum_atoms Q(s) f_q(s) (nats)."""
    tot = arb(0)
    for r, w in groups:
        f, _ = fprofile(groups, arb(r))
        tot += arb(w) * f
    return tot.lower()
