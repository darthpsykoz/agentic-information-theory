"""Exact high-noise expansion of F = ln2 * (1 - Hbar(alpha,p)) for the binary symmetric HMP.

Signs: a = 1-2 alpha, b = 1-2p, x = a^2, t = b^2.
U = E[X_t | Y^{t-1}] (sign convention), next-symbol law (1 + s b U)/2,
update U' = a (U + s b)/(1 + s b U).
F = sum_{i>=1} w_i t^i m_i,  w_i = 1/(2i(2i-1)),  m_i = E U^{2i}.
Stationarity:  m_i = x^i sum_j T_ij(t) m_j,
  T_ij = [u^{2j}] (1/2) sum_s (u+sb)^{2i} (1+sbu)^{1-2i}.
We solve order by order in t over Q(x) and return c_k with F = sum_k c_k(x) t^k.

Usage: python high_noise_series.py K [outfile.json]     (default K = 12)
Checks, for every n with 2n <= K:
  (R) c_k is regular at primitive n-th roots of unity for all k < 2n
      (the cyclotomic polynomial Phi_n does not divide den(c_k));
  (P) Phi_n divides den(c_{2n}) exactly once;
  (L) (1 - x^n) c_{2n}(x) -> w_n kappa_{2n}^2 at every primitive n-th root,
      i.e. num - w_n kappa^2 den == 0 mod Phi_n for the reduced (1-x^n)c_{2n}.
Also prints the irreducible factorisation of the denominator of each c_k.
Exact arithmetic in Q(x) via python-flint (tested: python-flint 0.9.0, Python 3.14).
"""
import json
import sys
from fractions import Fraction
from math import comb

import flint

K = int(sys.argv[1]) if len(sys.argv) > 1 else 12
OUT = sys.argv[2] if len(sys.argv) > 2 else None
P = flint.fmpq_poly
X = P([0, 1])
ONE = P([1])
ZERO = P([])


class RF:
    """Element of Q(x) as reduced num/den with monic den."""

    def __init__(self, n, d=ONE):
        g = n.gcd(d)
        if not g.is_zero() and g != ONE:
            n, d = n // g, d // g
        lc = d.coeffs()[-1]
        self.n, self.d = n / lc, d / lc

    def __add__(self, o):
        return RF(self.n * o.d + o.n * self.d, self.d * o.d)

    def __mul__(self, o):
        if isinstance(o, RF):
            return RF(self.n * o.n, self.d * o.d)
        return RF(self.n * o, self.d)

    def iszero(self):
        return self.n.is_zero()


def gbinom(n, r):  # generalised binomial, n may be negative
    num = 1
    for s in range(r):
        num *= (n - s)
    den = 1
    for s in range(1, r + 1):
        den *= s
    return num // den


def Tcoef(i, j, l):
    """[t^l] T_ij (an integer)."""
    # q factors sb from (u+sb)^{2i}, r from the series of (1+sbu)^{1-2i}:
    # u-degree 2i - q + r = 2j, b-degree q + r = 2l
    q = l - j + i
    r = l + j - i
    if q < 0 or q > 2 * i or r < 0:
        return 0
    return comb(2 * i, q) * gbinom(1 - 2 * i, r)


zero = RF(ZERO)
m = [[zero] * (K + 1) for _ in range(K + 1)]  # m[i][k] = [t^k] m_i
m[0][0] = RF(ONE)
for k in range(1, K + 1):
    for i in range(1, K + 1):
        s = zero
        for j in range(0, K + 1):
            for l in range(max(1, abs(i - j)), k + 1):
                cf = Tcoef(i, j, l)
                if cf != 0 and not m[j][k - l].iszero():
                    s = s + m[j][k - l] * P([cf])
        if not s.iszero():
            m[i][k] = s * RF(X**i, ONE - X**i)


def w(i):
    return Fraction(1, 2 * i * (2 * i - 1))


def fq(fr):
    return P([flint.fmpq(fr.numerator, fr.denominator)])


c = [zero] * (K + 1)
for k in range(K + 1):
    for i in range(1, k + 1):
        c[k] = c[k] + m[i][k - i] * fq(w(i))

# cumulants kappa_{2n} = (2n)! [z^{2n}] log cosh z, from tanh z = (log cosh z)'
# tan coefficients: tan = sum T_k z^k with T' = 1 + T^2; tanh z = -i tan(iz).
NT = 2 * K + 4
tanc = [Fraction(0)] * (NT + 1)
for _ in range(NT + 1):  # fixed point of T = int(1 + T^2)
    sq = [Fraction(0)] * (NT + 1)
    for a_ in range(NT + 1):
        for b_ in range(NT + 1 - a_):
            sq[a_ + b_] += tanc[a_] * tanc[b_]
    new = [Fraction(0)] * (NT + 1)
    new[1] = Fraction(1) + sq[0]
    for kk in range(1, NT):
        new[kk + 1] = sq[kk] / (kk + 1)
    tanc = new


def kappa(n):
    # tanh z = sum_k tanc[k] i^{k-1} z^k (k odd); log cosh z = sum tanh_k z^{k+1}/(k+1)
    k = 2 * n - 1
    tanh_k = tanc[k] * (-1) ** ((k - 1) // 2)
    coef = tanh_k / (k + 1)
    fact = 1
    for s in range(1, 2 * n + 1):
        fact *= s
    return coef * fact


print("K =", K)
print("kappa_2n:", [str(kappa(n)) for n in range(1, K // 2 + 1)])
for k in range(K + 1):
    fac = c[k].d.factor()[1] if c[k].d.degree() > 0 else []
    print(f"c_{k}: den = {[(str(f), e) for f, e in fac]}")
for k in (2, 3, 4):
    if k <= K:
        print(f"c_{k} = ({c[k].n}) / ({c[k].d})")

ok = True
for n in range(1, K // 2 + 1):
    Phi = P(flint.fmpz_poly.cyclotomic(n).coeffs())
    for k in range(2 * n):
        if (c[k].d % Phi).is_zero():
            print(f"FAIL (R): Phi_{n} divides den(c_{k})")
            ok = False
    e, DD = 0, c[2 * n].d
    while (DD % Phi).is_zero():
        DD = DD // Phi
        e += 1
    g = c[2 * n] * RF(ONE - X**n)
    target = w(n) * kappa(n) ** 2
    resid = (g.n - g.d * fq(target)) % Phi
    reg = not (g.d % Phi).is_zero()
    print(f"n={n}: mult(Phi_n, den c_2n) = {e}; w_n kappa_2n^2 = {target}; "
          f"(1-x^n)c_2n regular on Phi_n: {reg}; limit == w_n kappa^2 on all roots: {resid.is_zero()}")
    ok = ok and e == 1 and reg and resid.is_zero()
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")

if OUT:
    json.dump({str(k): [[str(v) for v in c[k].n.coeffs()], [str(v) for v in c[k].d.coeffs()]]
               for k in range(K + 1)}, open(OUT, "w"))
