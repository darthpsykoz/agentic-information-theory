"""Referee (2026-12-13): high-precision re-check of Claim 7 (k^3 > beta_Sato(HK-GS) = min(T1, beta*)).

Double precision is unreliable when k-1 is tiny (beta* - 1 ~ k^2 - 1 is then computed from
A/c - 1, which suffers cancellation).  Here everything is done in Python `decimal` with 90 digits;
beta* is found by bisection on Psi(u) = (1-e^u) A/c + u, u = log(1 - c*beta) (sign-exact bisection,
150 halvings). Parameters: the attempt's 50^3 grid restricted to its 400 points with smallest k-1 plus every 97th point (1689 points
in all), plus 4000 log-uniform random points in P1 in [1e-4,1e6], P2 in [1e-5,1e6],
1-g in [1e-4, 0.9999]; a small-x stress set; and a 90-digit check of the referee lemma
psi(k^2) = sum_{n>=3} (k^2 - k^n) w^n / n < 0  (w = x/(1+x)), which proves beta* < k^2 < k^3.
Run: python3 referee_claim7_highprec.py   (about 20 s)
"""
from decimal import Decimal as D, getcontext
import math, random
getcontext().prec = 90
ONE = D(1)


def quantities(P1, P2, g):
    P1, P2, g = D(repr(P1)), D(repr(P2)), D(repr(g))
    k = (ONE + g * P1) / (g * (ONE + P1))
    S = ONE + g * P1 + P2
    T1 = k * (ONE - g + P2) / P2
    x = P2 / (ONE + g * P1)
    A = (ONE + x).ln() - (ONE - g) * P2 / ((ONE + g * P1) * S)
    c = g * P2 * (ONE + P1) / ((ONE + g * P1) * S)
    r = A / c
    Psi = lambda u: (ONE - u.exp()) * r + u
    lo, hi = -(r + ONE), D(0)
    # Psi(lo) < 0; Psi(u) > 0 for u in (u*, 0); bisection keeping Psi(lo)<0<=Psi(hi)
    hi = -(r - ONE) * D('1e-6') if r > ONE else D('-1e-80')
    while Psi(hi) <= 0:
        hi = hi / 2
    for _ in range(150):
        mid = (lo + hi) / 2
        if Psi(mid) < 0: lo = mid
        else: hi = mid
    u = (lo + hi) / 2
    bstar = (ONE - u.exp()) / c
    return k, T1, bstar


def margin(P1, P2, g):
    k, T1, b = quantities(P1, P2, g)
    bS = min(T1, b)
    return (k ** 3 - bS) / (k - ONE), k, T1, b


# the attempt's 50^3 grid
grid = []
for i in range(50):
    P1 = math.exp(math.log(0.01) + i * (math.log(1e4) - math.log(0.01)) / 49)
    for j in range(50):
        P2 = math.exp(math.log(0.001) + j * (math.log(1e4) - math.log(0.001)) / 49)
        for l in range(50):
            g = 0.005 + l * (0.99 / 49)
            grid.append((P1, P2, g))
# worst 400 by smallness of k-1 (the hard regime), plus every 97th grid point for coverage
grid.sort(key=lambda t: (1 + t[2] * t[0]) / (t[2] * (1 + t[0])) - 1)
sample = grid[:400] + grid[::97]
worst = None
for P in sample:
    m = margin(*P)
    if worst is None or m[0] < worst[0]: worst = (m[0], P)
print('attempt grid (%d pts incl. 400 with smallest k-1): min (k^3 - bS)/(k-1) = %.6f at %s'
      % (len(sample), float(worst[0]), worst[1]))
random.seed(13)
worst = None; neg = 0
for _ in range(4000):
    P1 = math.exp(random.uniform(math.log(1e-4), math.log(1e6)))
    P2 = math.exp(random.uniform(math.log(1e-5), math.log(1e6)))
    g = 1 - math.exp(random.uniform(math.log(1e-4), math.log(0.9999)))
    m = margin(P1, P2, g)
    neg += (m[0] <= 0)
    if worst is None or m[0] < worst[0]: worst = (m[0], (P1, P2, g), float(m[1] - 1), float(m[2]), float(m[3]))
print('wide random box, 4000 pts: #(k^3 <= bS) =', neg, '; min (k^3 - bS)/(k-1) = %.6f at %s, k-1=%.3e, T1=%.6g, b*=%.12g'
      % (float(worst[0]), worst[1], worst[2], worst[3], worst[4]))
# double-precision 'counterexamples' seen in an unfiltered run of referee_zic_checks.py R7
for P in [(908534.5167476889, 1.2349793089745034e-05, 0.9998570096617447),
          (859283.4844164138, 1.3458697652113585e-05, 0.34834442402803967)]:
    m = margin(*P)
    print('double-precision outlier %s re-done in 90 digits: (k^3-bS)/(k-1) = %.6f, k-1 = %.4e, b*-1 = %.4e'
          % (P, float(m[0]), float(m[1] - 1), float(m[3] - 1)))
# small-x stress set: P2/(1+gP1) tiny
worst = None
for _ in range(1500):
    P1 = math.exp(random.uniform(math.log(1e2), math.log(1e7)))
    P2 = math.exp(random.uniform(math.log(1e-7), math.log(1e-3)))
    g = random.uniform(0.01, 0.99)
    m = margin(P1, P2, g)
    if worst is None or m[0] < worst[0]: worst = (m[0], (P1, P2, g))
print('small-x stress set, 1500 pts: min (k^3 - bS)/(k-1) = %.6f at %s' % (float(worst[0]), worst[1]))

# Referee lemma: psi(k^2) = sum_{n>=3} (k^2 - k^n) w^n / n < 0, w = x/(1+x), hence beta* < k^2.
# (psi(b) = b*A + log(1-c b) with A = -log(1-w) - (1-1/k) w and c = w/k.)  90-digit check of the
# identity A, c re-expression and of the series, on 300 random points with k*w < 1.
random.seed(7); maxrel = D(0); allneg = True
for _ in range(300):
    P1 = math.exp(random.uniform(math.log(1e-3), math.log(1e4)))
    P2 = math.exp(random.uniform(math.log(1e-4), math.log(1e3)))
    g = random.uniform(0.01, 0.99)
    P1d, P2d, gd = D(repr(P1)), D(repr(P2)), D(repr(g))
    k = (ONE + gd * P1d) / (gd * (ONE + P1d)); S = ONE + gd * P1d + P2d; x = P2d / (ONE + gd * P1d)
    A = (ONE + x).ln() - (ONE - gd) * P2d / ((ONE + gd * P1d) * S)
    c = gd * P2d * (ONE + P1d) / ((ONE + gd * P1d) * S)
    w = x / (ONE + x)
    A2 = -(ONE - w).ln() - (ONE - ONE / k) * w; c2 = w / k
    maxrel = max(maxrel, abs(A - A2) / A, abs(c - c2) / c)
    if k * w >= ONE: continue
    psi = k * k * A + (ONE - c * k * k).ln()
    allneg = allneg and psi < 0
    if k * w < D('0.97'):   # series truncated at n=4000: only compare where (kw)^4000 is negligible
        ser = sum((k * k - k ** n) * w ** n / n for n in range(3, 4000))
        maxrel = max(maxrel, abs(psi - ser) / abs(psi))
print('lemma beta* < k^2: A,c re-expression and series max rel. err = %.2e ; psi(k^2) < 0 on all: %s'
      % (float(maxrel), allneg))
