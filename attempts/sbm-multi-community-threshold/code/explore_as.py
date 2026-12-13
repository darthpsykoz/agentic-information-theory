"""Float cross-check (not rigorous): for each q, min over a lambda grid (step 0.01) of
(smallest d satisfying Abbe-Sandon CPAM Thm 2, found by bisection) * lambda^2, i.e. the
ratio of the Thm 2 detection degree to the KS degree 1/lambda^2. Ratio < 1 means crossing.
Output: explore_as.log.  Rigorous version: assortative_crossing_certificate.py."""
import math as mp
mp.mpf = float; mp.inf = float("inf"); mp.nstr = lambda x, n: ("%.*g" % (n, x))


def F(q, x):
    x = mp.mpf(x)
    t = (q - 1) * (1 - x) * mp.log(1 - x) if x < 1 else 0
    return ((1 + (q - 1) * x) * mp.log(1 + (q - 1) * x) + t) / q


def tau(d):
    lo, hi = mp.mpf(0), mp.mpf(1)
    target = d * mp.e ** (-d)
    for _ in range(200):
        m = (lo + hi) / 2
        if m * mp.e ** (-m) < target:
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


def margin(q, lam, d):
    a = d * (1 + (q - 1) * lam)
    b = d * (1 - lam)
    t = tau(d)
    f = (1 - t) / (1 - t / d)
    g = 1 - (mp.log(2) / mp.log(q)) * mp.e ** (-a / q) * (1 - (1 - mp.e ** (-b / q)) ** (q - 1))
    return d * F(q, lam) - 2 * mp.log(q) * min(f, g)


def dAS(q, lam):
    lo, hi = mp.mpf('1.0000001'), mp.mpf(10) ** 6
    if margin(q, lam, hi) <= 0:
        return mp.inf
    for _ in range(80):
        m = (lo + hi) / 2
        if margin(q, lam, m) > 0:
            hi = m
        else:
            lo = m
    return hi


if __name__ == "__main__":
    for q in range(3, 13):
        best = None
        for i in range(1, 100):
            lam = mp.mpf(i) / 100
            r = dAS(q, lam) * lam ** 2
            if best is None or r < best[0]:
                best = (r, lam)
        print(q, mp.nstr(best[0], 8), mp.nstr(best[1], 4))
