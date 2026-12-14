"""Independent referee certificate for 2026-12-13-codex-scheduled.md (Z-channel).

Written from scratch; it does not import or reuse the authors' script.

Method: every scalar inequality is evaluated with python-flint `arb` ball
arithmetic, with the crossing parameter z = sqrt(p) itself a ball covering a
whole closed tile [z_lo, z_hi].  A check passes only if the resulting ball is
certainly positive, so no monotonicity-in-z argument is needed between grid
points (the ball enclosure covers the continuum of each tile).  Auxiliary
parameters (test channel x, floor weight w0, tangent slopes lambda) are exact
rationals proposed by floating point; floating point is never used to certify.

Parts
  A  The target's own scheme (lambda = 161/100, 36/25; w0 = 691/2000, 683/2000)
     on 0.678 <= z <= 0.70: re-certified independently.
  B  Sharpening: same theorem, eight equal tangent pieces and per-tile w0,
     certified on Z_NEW <= z <= 0.678 (lowers the threshold).
  C  Cross-check of 2026-12-12-codex-new-r1-d.md Claim 4 test (lambda = 9/5)
     on 0.70 <= z <= 0.995 (that attempt's analytic proof covers [0.7, 1)).
Run:  python3 referee2_certificate.py      (needs python-flint >= 0.6)
"""
from fractions import Fraction as Fr
from math import log as flog, log1p
from flint import arb, ctx

ctx.prec = 160
LN2 = arb(2).log()
E = arb.const_e()


def R(q):
    q = Fr(q)
    return arb(q.numerator) / arb(q.denominator)


def zball(zl, zh):
    zl, zh = Fr(zl), Fr(zh)
    return arb(R((zl + zh) / 2), R((zh - zl) / 2))   # radius rounded outward


def h(u):
    return -u * u.log() - (1 - u) * (1 - u).log()


def params(z):
    T = -2 * z.log()
    q = z / (1 + z)
    a = LN2 - (1 + z).log()
    # dependency-reduced closed forms (exact identities):
    #   h(q) = ln(1+z) - z ln z / (1+z),   1/2 - sqrt(q(1-q)) = (1-sqrt z)^2 / (2(1+z))
    hq = (1 + z).log() - z * z.log() / (1 + z)
    S = LN2 - hq
    r = h((1 - z.sqrt()) ** 2 / (2 * (1 + z)))
    t = LN2 - ((1 + z) * (1 + z).log() - z * z.log()) / 2
    return T, q, a, S, r, t


def AB(lams, T):
    """A, B of Claim 2 for lambda piecewise constant on N equal pieces of [0,1]."""
    N = len(lams)
    L = [R(l) for l in lams]
    A = 1 - (-(sum(L, arb(0))) / N).exp()
    B = arb(0)
    for k, l in enumerate(L):
        x0, x1 = arb(k) / N, arb(k + 1) / N
        tail = sum(L[k + 1:], arb(0)) / N
        c = l - 1 - l.log()
        d = l - T
        B += c * (-tail - l * x1).exp() * ((d * x1).exp() - (d * x0).exp()) / d
    return A, B


def check_tile(zl, zh, lams, w0, x):
    """Return the list of certified margins (all must be > 0)."""
    z = zball(zl, zh)
    T, q, a, S, r, t = params(z)
    w0, xa = R(w0), R(x)
    p = z * z
    A, B = AB(lams, T)
    s = q / 2
    info = h((1 - xa) * w0) - w0 * h(xa)
    D = xa * (xa / p).log() + (1 - xa) * ((1 - xa) / (1 - p)).log()
    G = A * s * s / (1 - w0) - B * (w0 - s)
    m = [
        t - r,                               # R1 < Rcr
        1 / w0 - 1 + xa - E,                 # I(w,x) increasing on [0,w0]
        r - info,                            # I(w0,x) < r
        (a - r) - w0 * D,                    # w0 D(x||p) < a - r
        w0 - s,
        A * s * s - B * (1 - w0) ** 2,       # envelope switch below s_q
        1 - B - 2 * A * s / (1 - w0),        # envelope increasing up to s_q
        T * G - (r - S),                     # overlap threshold < a - r
    ]
    return m


def suggest_x(w0, r_lo):
    """Float proposal: smallest x (to 1e-7) with I(w0,x) < r_lo."""
    def hh(u):
        return -u * flog(u) - (1 - u) * log1p(-u)
    w = float(w0)
    lo, hi = 0.5, 0.999
    for _ in range(60):
        mid = (lo + hi) / 2
        if hh((1 - mid) * w) - w * hh(mid) > r_lo:
            lo = mid
        else:
            hi = mid
    return Fr(int(hi * 10**7) + 1, 10**7)


RATE_SLACK = 3e-6


def run_scheme(z0, z1, step, lams, w0_of, label):
    zl = Fr(z0)
    count = 0
    mins = None
    while zl < z1:
        zh = min(zl + step, Fr(z1))
        w0 = w0_of(zl)
        _, _, _, _, r, _ = params(zball(zh, zh))
        x = suggest_x(w0, float(r.lower()) - RATE_SLACK)
        m = check_tile(zl, zh, lams, w0, x)
        tiles = [(zl, zh, m)]
        if not all(v > 0 for v in m):   # one bisection level
            mid = (zl + zh) / 2
            tiles = [(u, v, check_tile(u, v, lams, w0, x)) for u, v in ((zl, mid), (mid, zh))]
        for u, v, mm in tiles:
            assert all(e > 0 for e in mm), (label, float(u), float(v), [float(e.mid()) for e in mm])
            lows = [float(e.lower()) for e in mm]
            mins = lows if mins is None else [min(a_, b_) for a_, b_ in zip(mins, lows)]
            count += 1
        zl = zh
    print(f"{label}: certified {count} ball tiles on [{float(z0)}, {float(z1)}]; "
          f"min margins: " + ", ".join(f"{v:.3g}" for v in mins))


def part_A():
    lams = [Fr(161, 100), Fr(36, 25)]
    w0_of = lambda zl: Fr(691, 2000) if zl < Fr(68, 100) else Fr(683, 2000)
    run_scheme(Fr(678, 1000), Fr(70, 100), Fr(1, 1000000), lams, w0_of, "A (target scheme)")


# Part B parameters: eight tangent slopes optimised in floating point at z = 0.6772
LAMS_B = [Fr(1716, 1000), Fr(1645, 1000), Fr(1585, 1000), Fr(1536, 1000),
          Fr(1493, 1000), Fr(1456, 1000), Fr(1423, 1000), Fr(1394, 1000)]
Z_NEW = Fr(6772, 10000)


def w0_floor_float(z):
    """Float proposal for w0: largest w (step 1e-5) with w*D(x_w||p) < a-r - 2e-6."""
    def hh(u):
        return -u * flog(u) - (1 - u) * log1p(-u)
    p = z * z
    q = z / (1 + z)
    a = flog(2) - flog(1 + z)
    r = hh(0.5 - (q * (1 - q)) ** 0.5)
    best = None
    w = 0.33
    while w < 0.36:
        lo, hi = p, 0.9999999
        for _ in range(60):
            mid = (lo + hi) / 2
            if hh((1 - mid) * w) - w * hh(mid) > r - RATE_SLACK:
                lo = mid
            else:
                hi = mid
        x = hi
        Dv = x * flog(x / p) + (1 - x) * flog((1 - x) / (1 - p))
        if w * Dv < a - r - 2e-6:
            best = w
        else:
            break
        w += 1e-5
    return Fr(int(best * 10**5), 10**5)


def part_B():
    cache = {}

    def w0_of(zl):
        key = round(float(zl), 4)
        if key not in cache:
            cache[key] = w0_floor_float(key + 0.0001)   # proposal at right end of block
        return cache[key]
    run_scheme(Z_NEW, Fr(678, 1000), Fr(1, 1000000), LAMS_B, w0_of, "B (sharpened)")


def part_C():
    lam = R(Fr(9, 5))
    A = 1 - (-lam).exp()
    zl = Fr(70, 100)
    step = Fr(1, 2000)
    n = 0
    worst = 1.0
    while zl < Fr(995, 1000):
        zh = zl + step
        z = zball(zl, zh)
        T, q, a, S, r, t = params(z)
        c = (lam - 1 - lam.log()) * (z * z - (-lam).exp()) / (lam - T)
        s = q / 2
        H = s - 2 * s * (A * c).sqrt() + c * (1 - s)
        m = [t - r, 1 - 2 * (A * c).sqrt() - c, (a - r) - T * H]
        assert all(v > 0 for v in m), (float(zl), [float(v.mid()) for v in m])
        worst = min(worst, float(m[2].lower()))
        n += 1
        zl = zh
    print(f"C (Z1 Claim-4 test, lambda=9/5): certified {n} ball tiles on [0.70, 0.995]; "
          f"min overlap margin {worst:.3g} nats")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
