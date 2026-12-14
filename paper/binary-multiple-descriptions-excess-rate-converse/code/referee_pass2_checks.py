"""Independent Pass-2 referee checks (written from scratch; does not import certify_constants.py).

Run:  python3 -I referee_pass2_checks.py      (needs mpmath)
Checks, with mpmath interval arithmetic at 40 digits and outward-rounded comparisons:
  [1] printed constants (s, K, kappa, Table I coefficients);
  [2] Lemma 8 good-cell constants, both at exact values and as composed from the rounded values;
  [3] F(s,s) = 4 s artanh s = kappa (and 2 s artanh s = kappa/2, the Pass-1 typo);
  [4] Lemma 7 cubic identity at 5 points (a cubic vanishing at 5 points is identically zero);
  [5] Lemma 9 (i) pointwise bit inequalities by enumeration, and the parametrisation identities
      of (twotransport) at random rational points;
  [6] Proposition 1 moments (OR law, ZB slice) at random points;
  [7] Table II recomputed independently (delta re-optimised on a grid; ZB parameter by bisection).
"""
import itertools, math, random
from mpmath import iv, mp
iv.dps = 40; mp.dps = 40

def le(x, c):  # certified x <= c
    assert x.b <= c, (x, c); return True
def ge(x, c):
    assert x.a >= c, (x, c); return True

s = iv.sqrt(2) - 1; k = 1 / iv.sqrt(2); q = 1 - k; b0 = q / 2; ln2 = iv.log(2)
K = 1 / (ln2 * q ** 2); ash = iv.log(1 + iv.sqrt(2)); kappa = (1 - s ** 2) * ash
# [1]
ge(s, 0.414213); le(s, 0.414214); ge(K, 16.8172); le(K, 16.8173)
ge(ash, 0.881373); le(ash, 0.881374); ge(kappa, 0.7301537); le(kappa, 0.7301538)
le(iv.sqrt(kappa * ln2 / 8), 0.25153); ge(q * iv.sqrt(ln2), 0.24384)
le(1 / ash, 1.1346); ge(1 / ash, 1.1345)
print("[1] printed constants: OK")
# [2]
ell = (1 - s - iv.mpf(1) / 10) ** 2; var = (s - iv.mpf(1) / 10) ** 2
ge(ell, 0.2359); ge(var, 0.0987)
le(iv.mpf(1) / 10 / ell, 0.4238); le(1 / (4 * var * ell ** 2), 45.47)
composed_tau = iv.mpf(1) / 10 / iv.mpf('0.2359'); composed_G = 1 / (4 * iv.mpf('0.0987') * iv.mpf('0.2359') ** 2)
assert composed_tau.a > 0.4238 and composed_G.a > 45.47      # the Pass-1 printed chains were false
le(composed_tau, 0.4240); le(composed_G, 45.52); le(composed_G, 46)
print("[2] Lemma 8: exact ell, varpi give 0.4238 / 45.47; rounded composition gives %s / %s (<= 0.4240 / 45.52 < 46)"
      % ("%.6f" % float(composed_tau.b), "%.4f" % float(composed_G.b)))
# [3]
ats = iv.log((1 + s) / (1 - s)) / 2
F = (1 - s ** 2) ** 2 / (2 * s * s) * (2 * s * ats)
assert abs(float((F - kappa).a)) < 1e-30 and abs(float((F - 4 * s * ats).b)) < 1e-30
assert abs(float((2 * s * ats - kappa / 2).b)) < 1e-30
print("[3] F(s,s) = 4 s artanh s = kappa  (2 s artanh s = kappa/2): OK")
# [4]
for r in [0, iv.mpf('0.3'), iv.mpf('0.5'), iv.mpf('0.9'), 1]:
    r = iv.mpf(r); d = k * r ** 2 + (1 - k * r) * (1 - r ** 2) / 2 - (s + k / 2 * (r - s) ** 2 * (1 + r + s))
    assert d.a <= 0 <= d.b and d.delta < 1e-35
assert abs(float((k / 2 * (1 + s) - iv.mpf(1) / 2).b)) < 1e-35
print("[4] Lemma 7 cubic identity and k(1+s)/2 = 1/2: OK")
# [5]
for y0, y1, y2 in itertools.product((0, 1), repeat=3):
    lhs = (y0 != y1) + (y0 != y2)
    assert lhs >= (y1 != y2)
    assert lhs >= (y1 == y2 == 0) - (y1 == y2 == 1) + 2 * y0 - 1
for a, b in itertools.product((-1, 1), repeat=2):   # sign identity of Lemma 3
    for x in (-1, 1):
        assert (x != a) + (x != b) == 1 - x * (a + b) / 2
sq = iv.sqrt(2)
random.seed(1)
for _ in range(200):
    u, y, c, t = [iv.mpf(random.randint(-50, 50)) / 1000 for _ in range(4)]
    m1, m2 = q + u + y, q + u - y; r11 = c + m1 * m2
    d1 = (s - (m1 + m2 - 2 * r11)) / 2 - (c - s * u + u ** 2 - y ** 2)
    d2 = (s - (1 - m1 - m2 + 2 * t)) / 2 - (u - t)
    assert d1.a <= 0 <= d1.b and d2.a <= 0 <= d2.b
print("[5] Lemma 9 (i) enumeration and parametrisation identities: OK")
# [6]
for _ in range(50):
    D = iv.mpf(random.randint(1, 100)) / 1000; Dl = s / 2 - D
    m = iv.mpf(1) / 2 - Dl; c = (iv.mpf(1) / 2 - 2 * Dl) - m * m
    z = m - (q + D); w = c - (sq * D - D ** 2)
    assert z.a <= 0 <= z.b and w.a <= 0 <= w.b
    u = D; Du = s / 2 - 2 * q * u; m = Du + iv.mpf(1) / 2 - u - 2 * Du
    c = (iv.mpf(1) / 2 - u - 2 * Du) - m * m
    z = m - (q - s * u); w = c - (s * u - s * s * u * u)
    assert z.a <= 0 <= z.b and w.a <= 0 <= w.b
print("[6] Proposition 1 moments (side marginal and covariance of OR law and ZB slice): OK")
# [7]
def h(p): return -(p * iv.log(p) + (1 - p) * iv.log(1 - p)) / ln2
def upper(sig, dl):  # (1/2) Psi_0(sig, dl), max over Z >= 0 taken exactly (enlarges Z <= 1)
    sig = iv.mpf(sig); dl = iv.mpf(dl); T = 2 + iv.log(1 / dl); c = ln2 * sig
    v1 = iv.sqrt(c * T); v2 = c / (4 * dl * b0) + b0 * dl * T   # v2 >= v1 always (AM-GM); v2 is the interior max
    Zs = dl * (c / (4 * dl ** 2 * b0 ** 2) - T)
    v = v2 if Zs.a > 0 else (v1 if Zs.b <= 0 else v2)
    return (dl / 2 + v) / 2
def sigma_zb(u):
    u = iv.mpf(u); D = s / 2 - 2 * q * u
    p = {(0, 0): iv.mpf(1) / 2 + u, (0, 1): D, (1, 0): D, (1, 1): iv.mpf(1) / 2 - u - 2 * D}
    m1 = p[1, 0] + p[1, 1]; m2 = p[0, 1] + p[1, 1]
    M1 = {0: 1 - m1, 1: m1}; M2 = {0: 1 - m2, 1: m2}
    I = sum(p[a, b] * iv.log(p[a, b] / (M1[a] * M2[b])) for a in (0, 1) for b in (0, 1)) / ln2
    return 1 - h(iv.mpf(1) / 2 - u) + I
printed = {'1e-2': (2.429e-2, 1.152e-1, 4.75), '1e-3': (7.703e-3, 3.925e-2, 5.10), '1e-4': (2.437e-3, 1.324e-2, 5.43),
           '1e-6': (2.438e-4, 1.473e-3, 6.05), '1e-8': (2.438e-5, 1.608e-4, 6.60)}
for sig, (lo_p, up_p, rat_p) in printed.items():
    sf = float(sig)
    best = min((float(upper(sig, repr(10 ** g)).b), 10 ** g) for g in [-(i * 0.002) for i in range(1, 6000)])
    U = upper(sig, repr(best[1]))
    lo, hi = 0.0, 0.2
    for _ in range(90):
        mid = (lo + hi) / 2
        if sigma_zb(repr(mid)).b <= sf: lo = mid
        else: hi = mid
    assert sigma_zb(repr(lo)).b <= sf
    L = 2 * q * iv.mpf(repr(lo))
    ge(L, lo_p); le(U, up_p); le(U / L, rat_p)
    print("[7] sigma=%s: G_0 >= %s (printed %s), G_0 <= %s (printed %s), ratio <= %s (printed %s)" % (
        sig, "%.6e" % float(L.a), lo_p, "%.6e" % float(U.b), up_p, "%.4f" % float((U / L).b), rat_p))
print("PASS-2 REFEREE CHECKS: ALL OK")
