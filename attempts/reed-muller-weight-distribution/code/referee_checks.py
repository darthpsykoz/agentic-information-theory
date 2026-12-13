#!/usr/bin/env python3
"""Referee sanity checks for attempts/reed-muller-weight-distribution/2026-12-12-codex-new-r1-h.md.

Run:  python3 referee_checks.py        (numpy only; ~1 minute)

(A) Finite (non-asymptotic) Samorodnitsky q=2 inequality, in the form of
    Abbe-Sberlo-Shpilka-Ye (2023) Thm 14 / Samorodnitsky arXiv:2010.02721 Prop 1.3:
        log2 sum_{c in C} (2^lam - 1)^{|c|}  <=  H(X|Y) = E_{E~lam} dim{c in C : supp c subset E},
    E = erased set (each coordinate erased independently w.p. lam).  Checked EXACTLY
    (all 2^n erasure patterns) for random binary linear codes with n <= 12 and for
    RM(1,4), RM(2,4).  This is the only non-elementary input of the upper bound F.
(B) Finite pieces of the lower-bound constructions: the KLP words have weight exactly
    2^{-k}N and are distinct; the valuation-j gadgets have 2-adic valuation exactly j and
    degree as claimed; the bit-1 gadget has weight = 2 mod 4; McEliece divisibility
    2^{ceil(m/r)-1} on RM(2,5), RM(1,6), RM(2,6) by full enumeration.
(C) Table of the limiting exponent F versus the binomial prediction.
What this does NOT establish: anything asymptotic (all o(1) terms are invisible at these
sizes); in particular it does not test the capacity-achieving input (KKMPSU 2017).
"""
import itertools
import math
import random

import numpy as np

log2 = math.log2


# ---------------------------------------------------------------- GF(2) helpers
def rank_rows(rows):
    """rank over GF(2) of a list of python-int bitmasks"""
    basis = []
    for v in rows:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def span(gens, n):
    """all codewords as python ints (small dims only)"""
    words = [0]
    for g in gens:
        words += [w ^ g for w in words]
    return words


def rm_generators(r, m):
    n = 1 << m
    pts = list(range(n))
    gens = []
    for d in range(r + 1):
        for S in itertools.combinations(range(m), d):
            mask = 0
            for x in pts:
                if all((x >> i) & 1 for i in S):
                    mask |= 1 << x
            gens.append(mask)
    return gens


# ---------------------------------------------------------------- (A)
def check_samorodnitsky(gens, n, lams):
    k = rank_rows(gens)
    words = sorted(set(span(gens, n)))       # each codeword exactly once
    assert len(words) == 1 << k
    wt = np.array([bin(w).count("1") for w in words])
    # columns of generator matrix as bitmasks over the k generator rows
    cols = []
    for j in range(n):
        c = 0
        for i, g in enumerate(gens):
            if (g >> j) & 1:
                c |= 1 << i
        cols.append(c)
    # dim{c : supp c subset E} = k - rank(columns outside E)
    dimE = np.zeros(1 << n)
    sizes = np.zeros(1 << n, dtype=int)
    for E in range(1 << n):
        outside = [cols[j] for j in range(n) if not (E >> j) & 1]
        dimE[E] = k - rank_rows(outside)
        sizes[E] = bin(E).count("1")
    worst = math.inf
    for lam in lams:
        lhs = log2(np.sum((2.0 ** lam - 1.0) ** wt))
        probs = lam ** sizes * (1 - lam) ** (n - sizes)
        rhs = float(np.sum(probs * dimE))
        worst = min(worst, rhs - lhs)
        assert lhs <= rhs + 1e-9, (lam, lhs, rhs)
    return worst


def part_A():
    random.seed(20261212)
    lams = [i / 20 for i in range(1, 20)]
    worst = math.inf
    trials = 0
    for n in range(2, 13):
        for _ in range(25):
            k = random.randint(1, n)
            gens = [random.getrandbits(n) for _ in range(k)]
            if rank_rows(gens) == 0:
                continue
            worst = min(worst, check_samorodnitsky(gens, n, lams))
            trials += 1
    print(f"(A) random codes: {trials} codes, n<=12, 19 values of lam: "
          f"min slack RHS-LHS = {worst:.3e} (>= 0 required)")
    for (r, m) in [(1, 3), (1, 4), (2, 4)]:
        s = check_samorodnitsky(rm_generators(r, m), 1 << m, lams)
        print(f"(A) RM({r},{m}): min slack = {s:.3e}")
    # equality for a 'subcube' code (C = F_2^T x 0): slack should be 0
    s = check_samorodnitsky([1, 2, 4], 6, lams)
    print(f"(A) subcube code F_2^3 x 0^3: min slack = {s:.3e} (equality expected)")


# ---------------------------------------------------------------- (B)
def evals(m):
    x = np.arange(1 << m)
    return [((x >> i) & 1).astype(np.int64) for i in range(m)]


def part_B():
    # B1: KLP words x_1...x_{k-1}(x_k + q(x_{k+1..m})), q in RM(r-k+1, m-k)
    m, r, k = 7, 4, 3
    X = evals(m)
    pref = np.ones(1 << m, dtype=np.int64)
    for i in range(k - 1):
        pref &= X[i]
    sub = rm_generators(r - k + 1, m - k)
    subwords = span(sub, 1 << (m - k))
    seen = set()
    for q in subwords:
        qv = np.array([(q >> ((x >> k))) & 1 for x in range(1 << m)], dtype=np.int64)
        w = pref & (X[k - 1] ^ qv)
        assert w.sum() == (1 << m) >> k
        seen.add(w.tobytes())
    assert len(seen) == len(subwords)
    print(f"(B1) KLP words m={m}, r={r}, k={k}: {len(seen)} distinct words, all of weight "
          f"2^-k N = {(1 << m) >> k}")

    # B2: valuation-j gadget weight formula and residue 4 mod 8 (pure arithmetic)
    bad = 0
    for j in range(2, 12):
        for u in itertools.product(range(3, 12), repeat=3):
            M = sum(u) + j - 2
            par = sum(2 ** (sum(u) - ui) for ui in u) - 2 * sum(2 ** ui for ui in u) + 4
            wt = 2 ** (j - 2) * par
            bad += (par % 8 != 4)
            v = (wt & -wt).bit_length() - 1
            bad += (v != j)
    print(f"(B2) gadget formula: residue/valuation failures for u_i in [3,11], j in [2,11]: {bad}")
    # explicit evaluation of one gadget against the formula
    for (u, j) in [((3, 3, 4), 2), ((3, 4, 4), 3), ((4, 4, 4), 4)]:
        M = sum(u) + j - 2
        Xm = evals(M)
        groups, start = [], 0
        for ui in u:
            g = np.ones(1 << M, dtype=np.int64)
            for i in range(start, start + ui):
                g &= Xm[i]
            groups.append(g)
            start += ui
        f = groups[0] ^ groups[1] ^ groups[2]
        formula = 2 ** (j - 2) * (sum(2 ** (sum(u) - ui) for ui in u) - 2 * sum(2 ** ui for ui in u) + 4)
        assert f.sum() == formula, (u, j, f.sum(), formula)
    print("(B2) explicit gadget evaluations match the closed form")

    # B3: bit-1 gadget (2r >= m): weight 2^floor(m/2)+2^ceil(m/2)-2 = 2 mod 4
    for m in range(4, 15):
        Xm = evals(m)
        a = np.ones(1 << m, dtype=np.int64)
        b = np.ones(1 << m, dtype=np.int64)
        for i in range(m // 2):
            a &= Xm[i]
        for i in range(m // 2, m):
            b &= Xm[i]
        w = int((a ^ b).sum())
        assert w == 2 ** (m // 2) + 2 ** (m - m // 2) - 2 and w % 4 == 2
    print("(B3) bit-1 gadget weight = 2 mod 4 for m = 4..14")

    # B4: McEliece divisibility on small RM codes (full enumeration)
    for (r, m) in [(2, 5), (1, 6), (2, 6)]:
        words = span(rm_generators(r, m), 1 << m)
        wts = sorted({bin(w).count("1") for w in words})
        D = 2 ** (math.ceil(m / r) - 1)
        assert all(w % D == 0 for w in wts)
        print(f"(B4) RM({r},{m}) ({len(words)} words): weights {wts}; all divisible by "
              f"2^(ceil(m/r)-1) = {D}")


# ---------------------------------------------------------------- (C)
def h(x):
    return 0.0 if x in (0.0, 1.0) else -x * log2(x) - (1 - x) * log2(1 - x)


def F(x, R):
    a = 1 - 2 ** (R - 1)
    b = -log2(2 ** (1 - R) - 1)
    x = min(x, 1 - x)
    return b * x if x <= a else h(x) + R - 1


def part_C():
    print("(C) R      a=1-2^(R-1)  b=-log2(2^(1-R)-1)  2R (ASSY Obs.1 slope)")
    for R in [0.1, 0.25, 0.5, 0.75, 0.9]:
        a = 1 - 2 ** (R - 1)
        b = -log2(2 ** (1 - R) - 1)
        assert abs(h(a) + R - 1 - a * b) < 1e-12           # tangency value
        assert abs(log2((1 - a) / a) - b) < 1e-12           # tangency slope
        print(f"    {R:<5}  {a:.6f}     {b:.6f}            {2 * R:.3f}")
    R = 0.5
    print("(C) R=1/2:  x     F(x)      max{h(x)-(1-R),0}")
    for x in [0.01, 0.05, 0.1, 0.2, 0.25, 0.2929, 0.35, 0.5]:
        print(f"          {x:<6} {F(x, R):.6f}  {max(h(x) - (1 - R), 0):.6f}")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
