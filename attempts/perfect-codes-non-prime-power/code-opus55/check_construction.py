"""Brute-force sanity check of the subcube-subring construction (Lemma 3) on small H(n,r).

Builds F(z) = sum_{W superset supp(z)} F_W with F_W = phi0 * (-1/r)^{|W|-t} * C(|W|, t)
(t = n-x, |W| in [t, n-1], F_[n] = 0), checks F is integral, and checks (A - theta_x) F = c * 1
with c = (-1)^(x-1) * phi0 * x * C(n,x) / r^(x-1).
"""
import itertools
from fractions import Fraction
from math import comb

def vp(m, p):
    c = 0
    while m % p == 0: m //= p; c += 1
    return c

def check(n, x, r, p):
    t = n - x
    mu = max([0] + [vp(r, p)*j - vp(comb(t+j, j), p) for j in range(1, x)])
    phi0 = p**mu
    pts = list(itertools.product(range(r), repeat=n))
    def FW(size):
        if size < t or size == n: return Fraction(0)
        return Fraction(phi0) * Fraction(-1, r)**(size - t) * comb(size, t)
    F = {}
    for z in pts:
        s = sum(1 for zi in z if zi)
        # number of W of size k containing supp(z): C(n-s, k-s)
        F[z] = sum(FW(k) * comb(n - s, k - s) for k in range(s, n+1))
        assert F[z].denominator == 1, (n, x, r, z, F[z])
    theta = (r-1)*n - r*x
    c_expected = Fraction((-1)**(x-1) * phi0 * x * comb(n, x), r**(x-1))
    for z in pts:
        tot = -theta * F[z]
        for i in range(n):
            for a in range(r):
                if a != z[i]:
                    y = z[:i] + (a,) + z[i+1:]
                    tot += F[y]
        assert tot == c_expected, (n, x, r, tot, c_expected)
    return c_expected

for (n, x, r, p) in [(4, 3, 2, 2), (6, 4, 2, 2), (7, 6, 2, 2), (8, 6, 2, 2), (5, 3, 3, 3), (4, 3, 3, 3),
                     (4, 2, 4, 2), (3, 2, 4, 2)]:
    c = check(n, x, r, p)
    print(f"H({n},{r}) x={x}: integral F, (A-theta_x)F = {c} * 1  (v_{p}(c) = {vp(c.numerator, p) - vp(c.denominator, p)})")
