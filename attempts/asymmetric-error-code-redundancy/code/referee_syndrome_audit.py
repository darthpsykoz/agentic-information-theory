#!/usr/bin/env python3
"""Independent referee checks for the abelian-syndrome attempt (2026-12-13-codex-scheduled).

Written from scratch (does not import or reuse check_syndrome_fibers.py).
Integer / Fraction arithmetic only; numpy is used only for exact int64 / object DP.

Sections
  A. admissible labels  <=>  every syndrome class has asymmetric distance >= 3
     (brute force over ALL label multisets, zero and repeats allowed, in small groups).
  B. difference-energy identity E = N + I + 2P, P <= 2n, and the group-order
     inequality |G| + T_2(G) >= n^2 - 3n + 2, on random admissible label sets.
  C. exact fibre distributions for n >= 40 (parabola, cyclic Bose-type, random
     Sidon-type sets in big cyclic groups, Z_4 x F_2^k, F_2^{2m} Gold sets):
     checks P_* <= L + (3/4)^{n/2} exactly and reports n^2 P_*.
  D. the threshold example of Claim 2 (peak exactly halves).
  E. the scalar inequality behind Claim 1: smallest n for which the derivative
     argument works, and a rigorous rational grid scan.
  F. referee sharpening S1: n^2 P_* <= (1 + 1/|2K|)(1+o(1)); checked on
     every admissible set produced in B and C via |K| (1 + 1/|2K|) >= n^2-3n+2.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import random

import numpy as np


# ---------------------------------------------------------------- groups
class Group:
    """Finite abelian group Z_{m1} x ... x Z_{mk}; elements are ints (mixed radix)."""

    def __init__(self, moduli):
        self.moduli = tuple(moduli)
        self.order = 1
        for m in self.moduli:
            self.order *= m
        self.elems = list(product(*(range(m) for m in self.moduli)))
        self.index = {e: i for i, e in enumerate(self.elems)}
        arr = np.array(self.elems, dtype=np.int64).reshape(self.order, len(self.moduli))
        self.arr = arr

    def enc(self, t):
        return self.index[tuple(x % m for x, m in zip(t, self.moduli))]

    def add(self, a, b):
        ea, eb = self.elems[a], self.elems[b]
        return self.enc(tuple(x + y for x, y in zip(ea, eb)))

    def neg(self, a):
        return self.enc(tuple(-x for x in self.elems[a]))

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def shift_perm(self, a):
        """index array p with p[g] = g + a."""
        ea = np.array(self.elems[a], dtype=np.int64)
        mods = np.array(self.moduli, dtype=np.int64)
        s = (self.arr + ea) % mods
        # encode back (mixed radix, last coordinate fastest, matching product order)
        code = np.zeros(self.order, dtype=np.int64)
        for j, m in enumerate(self.moduli):
            code = code * m + s[:, j]
        return code

    def two_torsion_size(self):
        return sum(1 for e in self.elems if all((2 * x) % m == 0 for x, m in zip(e, self.moduli)))

    def doubled_subgroup_size(self, gens):
        """|2K| where K = <gens>."""
        K = self.generated(gens)
        return len({self.add(k, k) for k in K})

    def generated(self, gens):
        K = {self.enc((0,) * len(self.moduli))}
        frontier = list(K)
        while frontier:
            new = []
            for x in frontier:
                for g in gens:
                    y = self.add(x, g)
                    if y not in K:
                        K.add(y)
                        new.append(y)
            frontier = new
        return K


def short_sums(G, labels):
    zero = G.enc((0,) * len(G.moduli))
    sums = [zero] + list(labels) + [G.add(a, b) for a, b in combinations(labels, 2)]
    return sums


def admissible(G, labels):
    s = short_sums(G, labels)
    return len(set(s)) == len(s)


def asym_dist(x, y):
    return max(bin(x & ~y).count("1"), bin(y & ~x).count("1"))


# ---------------------------------------------------------------- A
def section_A():
    groups = [(m,) for m in range(1, 11)] + [(2, 2), (2, 4), (2, 2, 2), (3, 3)]
    tested = 0
    for mods in groups:
        G = Group(mods)
        for n in range(1, 5 if G.order > 7 else 6):
            for labels in combinations_with_replacement(range(G.order), n):
                # class of every word
                cls = {}
                for x in range(1 << n):
                    s = G.enc((0,) * len(mods))
                    for i in range(n):
                        if x >> i & 1:
                            s = G.add(s, labels[i])
                    cls.setdefault(s, []).append(x)
                all_ok = all(asym_dist(x, y) >= 3
                             for words in cls.values()
                             for x, y in combinations(words, 2))
                assert all_ok == admissible(G, labels), (mods, labels)
                tested += 1
    print(f"[A] admissible <=> all classes 2-AEC: {tested} label multisets, all agree")


# ---------------------------------------------------------------- B
def energy_data(G, labels):
    n = len(labels)
    r = Counter(G.sub(a, b) for i, a in enumerate(labels) for j, b in enumerate(labels) if i != j)
    N = n * (n - 1)
    E = sum(v * v for v in r.values())
    I = sum(v for d, v in r.items() if G.add(d, d) == G.enc((0,) * len(G.moduli)))
    # P: ordered triples (u, v, w) of distinct indices with a_u + a_w = 2 a_v
    P = 0
    for v in range(n):
        twice = G.add(labels[v], labels[v])
        for u in range(n):
            for w in range(n):
                if len({u, v, w}) == 3 and G.add(labels[u], labels[w]) == twice:
                    P += 1
    return N, E, I, P


def random_admissible(G, n, rng, tries=200):
    for _ in range(tries):
        labels = []
        used = {G.enc((0,) * len(G.moduli))}
        cand = list(range(G.order))
        rng.shuffle(cand)
        for a in cand:
            if len(labels) == n:
                break
            new = [a] + [G.add(a, b) for b in labels]
            if len(set(new)) == len(new) and not (set(new) & used):
                labels.append(a)
                used.update(new)
        if len(labels) == n:
            return labels
    return None


def gt_check(G, labels):
    """S1 inequality |K|(1+1/|2K|) >= n^2-3n+2 (equivalently Gemini's bound inside K)."""
    n = len(labels)
    K = G.generated(labels)
    twoK = G.doubled_subgroup_size(labels)
    lhs = Fraction(len(K)) * (1 + Fraction(1, twoK))
    assert lhs >= n * n - 3 * n + 2, (G.moduli, labels)
    return len(K), twoK


def section_B():
    rng = random.Random(20261214)
    groups = [(m,) for m in (31, 40, 64, 97, 128)] + [(2, 2, 2, 2, 2, 2), (4, 2, 2, 2, 2),
              (4, 4, 4), (2, 2, 2, 9), (8, 8), (3, 3, 3, 3), (2, 32), (4, 2, 8)]
    cnt = 0
    for mods in groups:
        G = Group(mods)
        for n in range(3, 12):
            for _ in range(6):
                labels = random_admissible(G, n, rng, tries=20)
                if labels is None:
                    continue
                N, E, I, P = energy_data(G, labels)
                assert E == N + I + 2 * P and P <= 2 * n
                assert E <= N + I + 4 * n
                Tw = G.two_torsion_size()
                assert G.order + Tw >= n * n - 3 * n + 2
                gt_check(G, labels)
                cnt += 1
    print(f"[B] energy identity, P<=2n, |G|+T2>=n^2-3n+2, S1 inequality: {cnt} admissible sets OK")


# ---------------------------------------------------------------- C
def fibre(G, labels):
    mu = np.zeros(G.order, dtype=object)
    mu[G.enc((0,) * len(G.moduli))] = 1
    for a in labels:
        p = G.shift_perm(a)
        new = mu.copy()
        np.add.at(new, p, mu)  # new[g + a] += mu[g]
        mu = new
    return mu


def is_prime(q):
    return q > 1 and all(q % d for d in range(2, int(q ** 0.5) + 1))


def check_case(name, G, labels):
    n = len(labels)
    assert admissible(G, labels), name
    mu = fibre(G, labels)
    assert sum(mu) == 2 ** n
    peak = Fraction(int(max(mu)), 2 ** n)
    N, E, I, P = energy_data(G, labels)
    L = Fraction(E, N * N)
    # P_* <= L + (3/4)^{n/2}  <=>  (P_*-L)<=0 or (P_*-L)^2 <= (3/4)^n
    ex = peak - L
    ok = ex <= 0 or ex * ex <= Fraction(3, 4) ** n
    assert ok, name
    K, twoK = gt_check(G, labels)
    print(f"[C] {name:34s} n={n:3d} |G|={G.order:6d} I={I:5d} "
          f"n^2 P*={float(n * n * peak):.4f}  n^2 L={float(n * n * L):.4f}  "
          f"P*<=L+(3/4)^(n/2): {ok}  |2K|={twoK}")
    return peak


def gf2m(m):
    poly = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}[m]

    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a >> m:
                a ^= poly
        return r
    return mul


def section_C():
    for q in (41, 43, 47):
        G = Group((q, q))
        n = q - 1
        check_case(f"parabola F_{q}^2", G, [G.enc((i, i * i)) for i in range(1, n + 1)])
    for q in (43, 47):
        g = next(h for h in range(2, q) if len({pow(h, k, q) for k in range(q - 1)}) == q - 1)
        G = Group((q - 1, q))  # cyclic since gcd = 1
        n = q - 2
        check_case(f"cyclic Bose-type Z_{q-1}xZ_{q}", G,
                   [G.enc((i, pow(g, i, q) - 1)) for i in range(1, n + 1)])
    rng = random.Random(7)
    for m in (60000, 100003):
        G = Group((m,))
        labels = random_admissible(G, 40, rng, tries=50)
        check_case(f"random admissible Z_{m}", G, labels)
    for k in (11, 12):
        G = Group((4,) + (2,) * k)
        labels = random_admissible(G, 40, rng, tries=50)
        if labels:
            check_case(f"random admissible Z4xF2^{k}", G, labels)
    # Gold/Lindstrom Sidon set {(x, x^3)} in F_{2^6}^2 minus the zero point: n = 63
    m = 6
    mul = gf2m(m)
    G = Group((2,) * (2 * m))
    labels = []
    for x in range(1, 2 ** m):
        y = mul(mul(x, x), x)
        bits = tuple((x >> i) & 1 for i in range(m)) + tuple((y >> i) & 1 for i in range(m))
        labels.append(G.enc(bits))
    check_case("Gold set F_2^12 (linear code)", G, labels)


# ---------------------------------------------------------------- D
def section_D():
    q = 11
    base = [(i, i * i % q) for i in range(1, q)]
    G1 = Group((q, q))
    mu1 = fibre(G1, [G1.enc(t) for t in base])
    G2 = Group((q, q, 3))
    labels2 = [G2.enc(t + (0,)) for t in base] + [G2.enc((0, 0, 1))]
    assert admissible(G2, labels2)
    assert len(G2.generated(labels2)) == G2.order
    mu2 = fibre(G2, labels2)
    assert max(mu2) == max(mu1)  # peak count equal, so normalized peak halves
    third = sum(int(mu2[G2.enc((x, y, 2))]) for x in range(q) for y in range(q))
    assert third == 0
    print(f"[D] threshold example q={q}: peak halves exactly, last-coordinate 2 has mass 0 "
          f"(TV from uniform >= 1/3)")


# ---------------------------------------------------------------- E
def section_E():
    # derivative argument needs n/8 >= n/(n/4-1), i.e. n >= 36
    first = next(n for n in range(5, 200) if Fraction(n, 8) >= Fraction(n) / (Fraction(n, 4) - 1))
    # pointwise inequality ((1+u)/2)^(n/4) <= (n u^2-1)/(n-1) on [1/2,1]:
    # compare 4th powers: ((1+u)/2)^n <= ((n u^2-1)/(n-1))^4, rational grid of step 1/2000
    def holds(n, steps=2000):
        for k in range(steps // 2, steps + 1):
            u = Fraction(k, steps)
            if ((1 + u) / 2) ** n > ((n * u * u - 1) / (n - 1)) ** 4:
                return False
        return True
    smallest = next(n for n in range(5, 60) if holds(n, 400) and all(holds(m, 400) for m in range(n, 60)))
    print(f"[E] derivative argument valid from n >= {first}; grid scan (step 1/400) "
          f"suggests pointwise inequality from n >= {smallest} (grid only, not a proof)")


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    section_D()
    section_E()
