#!/usr/bin/env python3
"""Finite checks for attempts/mac-error-exponent/2026-12-12-claude-opus-5-5-bec-edge-affine.md.

Binary adder MAC Z = X1 + X2 (integer sum, coordinatewise), optimal (ML) decoding.
Everything here is exact integer / Fraction arithmetic except the exponent tables
(part E, F, G), which are double-precision evaluations of closed-form expressions.

Run:  python3 adder_edge_checks.py      (seed fixed; takes well under a minute)

A  error identity  P_c = |{distinct outputs}| / (M1 M2)  vs brute-force ML decoding,
   and the collision characterisation (Claim 1).
B  edge comparison  P_e(C1,C2) >= P_e(cube,C2) whenever |C1| = 2^n (Claim 3).
C  distance-spectrum converse (Claim 2), checked on random code pairs.
D  affine-class converse, exact finite-n form (Claim 5, inequality (A1)).
E  exponent table: random-coding lower bound, affine-class upper bound, edge value.
F  Gallager sum-rate E_0: uniform inputs maximise H_{1+rho}(Y) over product inputs
   (grid search, Claim 6).
G  constant C_* of the prior attempt 2026-12-12-codex-new-r1-g.md.
H  systematic-class upper bound (Claim 4) evaluated on a grid in x.
"""
import itertools
import math
import random
from fractions import Fraction

random.seed(20261212)


def add(x1, x2, n):
    # vectors as ints; output as tuple of coordinatewise sums
    return tuple(((x1 >> i) & 1) + ((x2 >> i) & 1) for i in range(n))


def pc_exact(C1, C2, n):
    """Correct-decoding probability of the optimal decoder for message multisets C1, C2."""
    outs = set(add(a, b, n) for a in C1 for b in C2)
    return Fraction(len(outs), len(C1) * len(C2))


def pc_ml_bruteforce(C1, C2, n):
    """Brute force: for each output, the ML (uniform prior) decoder picks one preimage."""
    buckets = {}
    for i, a in enumerate(C1):
        for j, b in enumerate(C2):
            buckets.setdefault(add(a, b, n), []).append((i, j))
    correct = sum(1 for z, L in buckets.items())  # exactly one message pair decoded per output
    return Fraction(correct, len(C1) * len(C2))


def collision_pair(a, b, S1, S2, n):
    """Claim 1: (a,b) shares its output with another codeword pair iff there is d != 0,
    supp(d) subset of supp(a xor b), with a^d in C1 and b^d in C2 (distinct codewords)."""
    s = a ^ b
    d = s
    while d:  # iterate over nonzero submasks of s
        if (a ^ d) in S1 and (b ^ d) in S2:
            return True
        d = (d - 1) & s
    return False


def part_A():
    for trial in range(300):
        n = random.randint(2, 6)
        N = 1 << n
        M1 = random.randint(1, N)
        M2 = random.randint(1, N)
        C1 = random.sample(range(N), M1)
        C2 = random.sample(range(N), M2)
        assert pc_exact(C1, C2, n) == pc_ml_bruteforce(C1, C2, n)
        S1, S2 = set(C1), set(C2)
        outs = {}
        for a in C1:
            for b in C2:
                outs.setdefault(add(a, b, n), []).append((a, b))
        for a in C1:
            for b in C2:
                assert (len(outs[add(a, b, n)]) > 1) == collision_pair(a, b, S1, S2, n)
    print("A ok: error identity and collision characterisation (300 random pairs, n<=6)")


def part_B():
    for trial in range(300):
        n = random.randint(2, 6)
        N = 1 << n
        C1 = [random.randrange(N) for _ in range(N)]  # multiset of size 2^n, repeats allowed
        M2 = random.randint(1, N)
        C2 = [random.randrange(N) for _ in range(M2)]
        cube = list(range(N))
        assert pc_exact(C1, C2, n) <= pc_exact(cube, C2, n)
    print("B ok: P_c(C1,C2) <= P_c(cube,C2) for |C1| = 2^n (300 random multisets)")


def weight(x):
    return bin(x).count("1")


def part_C():
    # P_e >= sum_w ( P(W=w) - C(n,w) 2^{n-w} / M )_+   with W = d(X1,X2), messages uniform
    worst = None
    for trial in range(400):
        n = random.randint(2, 6)
        N = 1 << n
        M1 = random.randint(1, N)
        M2 = random.randint(1, N)
        C1 = [random.randrange(N) for _ in range(M1)]
        C2 = [random.randrange(N) for _ in range(M2)]
        M = M1 * M2
        pe = 1 - pc_exact(C1, C2, n)
        cnt = [0] * (n + 1)
        for a in C1:
            for b in C2:
                cnt[weight(a ^ b)] += 1
        bound = sum(max(Fraction(0), Fraction(cnt[w], M) - Fraction(math.comb(n, w) * 2 ** (n - w), M))
                    for w in range(n + 1))
        assert pe >= bound
        slack = pe - bound
        worst = slack if worst is None else min(worst, slack)
    print("C ok: distance-spectrum converse (400 random pairs); min slack =", worst)
    # edge, exhaustive: C1 = cube, every C2 of size M2, n = 4
    n = 4
    N = 16
    for M2 in range(1, 9):
        for C2 in itertools.combinations(range(N), M2):
            pe = 1 - pc_exact(list(range(N)), list(C2), n)
            bound = sum(Fraction(math.comb(n, w), N) * max(Fraction(0), 1 - Fraction(2 ** (n - w), M2))
                        for w in range(n + 1))
            assert pe >= bound
    print("C ok: edge converse exhaustive over all C2, n=4, M2<=8")


def rank_and_span(rows, n):
    span = {0}
    for r in rows:
        if r in span:
            return None
        span |= {s ^ r for s in span}
    return span


def part_D():
    checked = 0
    for trial in range(400):
        n = random.randint(3, 6)
        N = 1 << n
        k1 = random.randint(1, n)
        while True:
            rows = [random.randrange(1, N) for _ in range(k1)]
            V = rank_and_span(rows, n)
            if V is not None:
                break
        b = random.randrange(N)
        C1 = sorted(b ^ v for v in V)
        M2 = random.randint(1, N)
        C2 = [random.randrange(N) for _ in range(M2)]
        pe = 1 - pc_exact(C1, C2, n)
        # classes of C2 modulo V (coset representative = min element of coset)
        def rep(x):
            return min(x ^ v for v in V)
        m = {}
        for x in C2:
            m[rep(x)] = m.get(rep(x), 0) + 1
        bound = Fraction(0)
        for c, mc in m.items():
            coset = [b ^ c ^ v for v in V]
            e = sum(max(Fraction(0), 1 - Fraction(2 ** (n - weight(y)), mc)) for y in coset)
            bound += Fraction(mc, M2) * e / len(coset)
        assert pe >= bound, (pe, bound)
        # information-set form: each coset weight tail dominates Bin(k1,1/2) tail
        for c in m:
            coset = [b ^ c ^ v for v in V]
            for t in range(n + 2):
                lhs = Fraction(sum(1 for y in coset if weight(y) >= t), len(coset))
                rhs = Fraction(sum(math.comb(k1, j) for j in range(t, k1 + 1)), 2 ** k1)
                assert lhs >= rhs
        checked += 1
    print("D ok: affine-class converse (A1) and coset tail domination,", checked, "random instances")


def h(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def Dh(x):  # D(x || 1/2) in bits
    return 1 - h(x)


def rc_uniform(R1, R2):
    """Exact exponent of the uniform without-replacement ensemble:
    min_sigma D(sigma||1/2) + (s - sigma)_+ ,  s = 2 - R1 - R2."""
    s = 2 - R1 - R2
    if s <= 2 / 3:
        return Dh(s)
    return Dh(2 / 3) + s - 2 / 3


def affine_upper(R1, R2):
    s = 2 - R1 - R2
    x = s / R1
    if x >= 1:
        return float("inf")
    return R1 * Dh(x)


def part_E():
    L = math.log(2)
    print("E  exponent table (bits). s = 2-R1-R2 = 1/2+delta")
    print("   R1      R2      delta   RC-lower  affine-upper  ratio   (2/ln2)delta^2")
    for R1, R2 in [(1.0, 0.45), (1.0, 0.4), (0.99, 0.46), (0.98, 0.47), (0.95, 0.5), (0.9, 0.55),
                   (0.999, 0.491), (0.995, 0.495), (0.8, 0.65), (0.75, 0.70), (0.9, 0.5)]:
        d = 1.5 - R1 - R2
        lo = rc_uniform(R1, R2)
        up = affine_upper(R1, R2)
        print(f"   {R1:.3f}  {R2:.3f}  {d:.3f}   {lo:.6f}  {up:.6f}     {up/lo:6.3f}  {2/L*d*d:.6f}")


def part_F():
    # sum-rate Gallager function for a deterministic channel: E_0(rho) = -log sum_y P_Y(y)^{1+rho}
    worst = 0.0
    grid = [i / 200 for i in range(201)]
    for rho in [0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 1.0]:
        unif = -math.log2(2 * 0.25 ** (1 + rho) + 0.5 ** (1 + rho))
        best = -1
        for p1 in grid:
            for p2 in grid:
                q1, q2 = 1 - p1, 1 - p2
                P = [q1 * q2, q1 * p2 + p1 * q2, p1 * p2]
                val = -math.log2(sum(x ** (1 + rho) for x in P if x > 0))
                best = max(best, val)
        worst = max(worst, best - unif)
        print(f"F  rho={rho:5.2f}: max over 201x201 grid of rho*H_(1+rho)(Y) = {best:.9f}, uniform = {unif:.9f}")
    print("F  largest excess of grid max over uniform:", worst)


def part_G():
    L = math.log(2)
    A = 2 / L - 1
    K0 = 4 / (2 - L)
    k0 = 4 * (A + 1) / ((A - 1) * L)
    # x = k0 (1/A + K0/2 + sqrt(K0 x)/2): quadratic in s = sqrt(x)
    a, bq, c = 1.0, -k0 * math.sqrt(K0) / 2, -k0 * (1 / A + K0 / 2)
    s = (-bq + math.sqrt(bq * bq - 4 * a * c)) / 2
    print(f"G  prior attempt constants: A={A:.6f} K0={K0:.6f} k0={k0:.6f} C_*={s*s:.4f}  vs 2/ln2={2/L:.6f}")


def systematic_upper(R1, R2, grid=200000):
    """inf over x in (s, R1) with R1*D(x/R1) < D(x) + x - s of R1*D(x/R1)  (Claim 4)."""
    s = 2 - R1 - R2
    best = float("inf")
    for i in range(1, grid):
        x = s + (R1 - s) * i / grid
        if x / R1 >= 1:
            break
        val = R1 * Dh(x / R1)
        if val < Dh(x) + x - s:
            best = min(best, val)
    return best


def part_H():
    L = math.log(2)
    print("H  systematic-class upper bound (any C2, C1 systematic) vs affine-class bound and RC lower bound")
    print("   R1      R2      RC-lower  affine-upper  systematic-upper")
    for R1, R2 in [(1.0, 0.45), (0.99, 0.46), (0.98, 0.47), (0.95, 0.5), (0.9, 0.55),
                   (0.999, 0.491), (0.995, 0.495), (0.9999, 0.4901), (0.8, 0.65)]:
        print(f"   {R1:.4f}  {R2:.4f}  {rc_uniform(R1,R2):.6f}  {affine_upper(R1,R2):.6f}      {systematic_upper(R1,R2):.6f}")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    part_D()
    part_E()
    part_F()
    part_G()
    part_H()
