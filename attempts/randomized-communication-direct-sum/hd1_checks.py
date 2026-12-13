#!/usr/bin/env python3
"""Exact finite checks for the HD_{<=1} claims in
2026-12-12-claude-opus-5-5-global-error-sandwich.md (Claims 4 and 5).

HD1_n(x, y) = 1 iff the Hamming distance of x, y in {0,1}^n is at most 1.

Checks, all by exhaustive enumeration (no sampling):
  (a) common-neighbourhood sizes in the 1-graph (loops included):
        |CN(A)| <= n+1 for |A| = 1, <= 2 for |A| = 2, <= 1 for |A| = 3,
      for n = 1..6.  Hence every 1-monochromatic rectangle A x B has
      log|A| + log|B| <= max(log2(n+1), 2).
  (b) the three-step walk closing probability
        rho_n = Pr[HD1(X', Y') = 1],  (X,Y) uniform over ordered pairs at distance 1,
        X' uniform neighbour (distance exactly 1) of Y, Y' uniform neighbour of X,
      equals (3n-2)/n^2 <= 3/n, for n = 2..8.
  (c) the one-way public-coin protocol of Claim 4 (t rounds; each round a uniform
      random 2-colouring of [n] and one uniform random parity per colour class
      of x XOR y): exact per-round detection probability for every weight
      w = |x XOR y| >= 2, for n = 2..10, and the resulting error for t = 9.
      Inputs with w <= 1 are never rejected (parities of an all-zero vector are 0).
Run: python3 hd1_checks.py   (pure Python 3, a few seconds)
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def nbrs_le1(v, n):
    return {v} | {v ^ (1 << i) for i in range(n)}


def check_bicliques(n):
    N = 1 << n
    cn = {v: nbrs_le1(v, n) for v in range(N)}
    m1 = max(len(cn[a]) for a in range(N))
    m2 = max(len(cn[a] & cn[b]) for a, b in combinations(range(N), 2))
    m3 = max((len(cn[a] & cn[b] & cn[c]) for a, b, c in combinations(range(N), 3)), default=0)
    return m1, m2, m3


def rho(n):
    # (x, y = x^e_i); x' = y ^ e_a ; y' = x ^ e_b ; x' ^ y' = e_i ^ e_a ^ e_b
    good = 0
    for i, a, b in product(range(n), repeat=3):
        z = (1 << i) ^ (1 << a) ^ (1 << b)
        good += bin(z).count("1") <= 1
    return Fraction(good, n ** 3)


def detect_prob(w):
    """Exact per-round rejection probability when |x XOR y| = w >= 1.

    Given the colouring puts j of the w differing coordinates in class 0 and
    w - j in class 1, a uniform random parity over a class sees an odd number
    of differing coordinates w.p. 1/2 if that number is >= 1, else 0.
    Reject iff both parities differ.
    """
    p = Fraction(0)
    for j in range(w + 1):
        pj = Fraction(comb(w, j), 2 ** w)
        d0 = Fraction(1, 2) if j >= 1 else Fraction(0)
        d1 = Fraction(1, 2) if w - j >= 1 else Fraction(0)
        p += pj * d0 * d1
    return p


if __name__ == "__main__":
    for n in range(1, 7):
        m1, m2, m3 = check_bicliques(n)
        assert m1 == n + 1 and m2 <= 2 and m3 <= 1, (n, m1, m2, m3)
        print(f"(a) n={n}: max|CN| for |A|=1,2,3: {m1},{m2},{m3}")
    for n in range(2, 9):
        r = rho(n)
        assert r == Fraction(3 * n - 2, n * n) and r <= Fraction(3, n)
        print(f"(b) n={n}: rho = {r} = (3n-2)/n^2 = {float(r):.4f}")
    assert detect_prob(1) == 0
    worst = min(detect_prob(w) for w in range(2, 11))
    print(f"(c) detection prob for w=1: {detect_prob(1)}; min over 2<=w<=10: {worst}")
    for w in range(2, 11):
        print(f"    w={w}: {detect_prob(w)}")
    t = 9
    err = (1 - worst) ** t
    print(f"    t={t} rounds: worst-case error <= (1-{worst})^{t} = {float(err):.4f} < 1/3: {err < Fraction(1, 3)}")
    print(f"    communication: 2 bits per round + 1 output bit = {2 * t + 1}")
