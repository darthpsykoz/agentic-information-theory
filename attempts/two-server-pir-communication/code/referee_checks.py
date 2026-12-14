"""Independent referee checks for
attempts/two-server-pir-communication/2026-12-13-claude-opus-5-5-ac0-server.md
(written by the 2026-12-14 referee; see 2026-12-14-claude-opus-5-5-referee.md).

Run:  python3 referee_checks.py        (about 10-20 s, seed 20261214)

Sections
  A. Claim 4 scheme: independent re-implementation, m = 2..5. Exact privacy (both
     servers' query multisets identical for every index, by full coin enumeration),
     server-2 law uniform on Z_m^m, correctness for every coin and index on all
     databases (m = 2) or random databases (m >= 3), communication count.
  B. Mechanics of Claim 2, steps (b)-(c), run on the Claim 4 scheme (a concrete exact,
     private scheme whose server 2 is a T = m probe tree). For a fixed first query and,
     per index, a coin whose server-2 tree does not probe the target, draw the random
     restriction (S, X) with alpha = 1/(4T); compute A' = {i : E_i}; check EXHAUSTIVELY
     over Gamma (or on 4096 samples when |S| > 12) that y_{A'} is a function of the hint
     a(y), that |A'| <= l1 = m always, and that the empirical mean of |A'| is >= |I|/(16T).
  C. Claim 3 constants: exact binomial lower tail Pr[Bin(n,p) < pn/2] <= 1/4 whenever
     pn >= 12 (grid), e^{-1.5} < 1/4, and the corollary algebra
     m log2(8m)(16 l1 + 2) > (3/4) p n / 2 with m, l1 <= C  ==>  C^2 log2(8C) > p n / 48.
  D. Exponent of log n in Claim 3(a): solve C^2 log2(8C) = n / (96 K (log2 s)^{d-1}) with
     s = n^2, K = 1, and show C * (log2 n)^{d/2} / sqrt(n) stays bounded away from 0 and
     infinity (so the exponent d/2 is what the inequality gives, not better, not worse).
  E. Claim 6, epsilon = 1/2 scheme: exact TV distance between server views = 1/2 for
     all index pairs, correctness for every coin, communication 2 ceil(log2 n) + 2.
  F. Dead end 2 (F_3 example): e_1 not in W over F_3 and H(DB_1 | W DB) = 2^{-m} exactly,
     m = 1..8, by enumeration.
What this does NOT establish: Claims 2-3 for general schemes (those are proofs, checked by
hand in the referee report); Rossman's / Hastad's switching lemmas (cited, not re-derived).
"""
import itertools
import math
import random
from collections import Counter, defaultdict
from fractions import Fraction

SEED = 20261214
rng = random.Random(SEED)


# ---------------------------------------------------------------- A
def scheme_queries(m, bs, ks, delta, z):
    js = (ks - delta[bs]) % m
    u = tuple(z if b == bs else (js + delta[b]) % m for b in range(m))
    return js, u


def hint(x, m, delta):
    return tuple(
        (sum(x[b][(j + delta[b]) % m] for b in range(m)) & 1) for j in range(m)
    )


def section_A():
    for m in (2, 3, 4, 5):
        coins = [(d, z) for d in itertools.product(range(m), repeat=m) for z in range(m)]
        if m == 2:
            dbs = [
                [list(bits[0:2]), list(bits[2:4])]
                for bits in itertools.product((0, 1), repeat=4)
            ]
        else:
            dbs = [
                [[rng.randrange(2) for _ in range(m)] for _ in range(m)]
                for _ in range(6 if m == 5 else 20)
            ]
        ref = None
        for bs in range(m):
            for ks in range(m):
                c1, c2 = Counter(), Counter()
                for delta, z in coins:
                    js, u = scheme_queries(m, bs, ks, delta, z)
                    c1[delta] += 1
                    c2[u] += 1
                    for x in dbs:
                        a1 = hint(x, m, delta)
                        a2 = [x[b][u[b]] for b in range(m)]
                        out = a1[js]
                        for b in range(m):
                            if b != bs:
                                out ^= a2[b]
                        assert out == x[bs][ks]
                if ref is None:
                    ref = (c1, c2)
                assert (c1, c2) == ref, "privacy violated"
        assert len(ref[1]) == m ** m and len(set(ref[1].values())) == 1
        comm = 2 * m * math.ceil(math.log2(m)) + 2 * m
        print(f"[A] m={m} n={m*m}: privacy exact, server-2 law uniform, correct on "
              f"{len(dbs)} DBs x all coins x all indices; communication {comm}")


# ---------------------------------------------------------------- B
def section_B(trials=400):
    for m in (4, 6, 8):
        n, T, l1 = m * m, m, m
        alpha = 1.0 / (4 * T)
        delta = tuple(rng.randrange(m) for _ in range(m))  # fixed first query q1*
        coords = [(b, k) for b in range(m) for k in range(m)]
        probes = {}
        recinfo = {}
        for (bs, ks) in coords:
            z = (ks + 1) % m  # coin with z != k*, so the tree never probes the target
            js, u = scheme_queries(m, bs, ks, delta, z)
            probes[(bs, ks)] = [(b, u[b]) for b in range(m)]
            assert (bs, ks) not in probes[(bs, ks)]
            recinfo[(bs, ks)] = (js, u)
        I_size = len(coords)  # every index is good here, |I| = n
        tot, maxA = 0, 0
        for _ in range(trials):
            S = [c for c in coords if rng.random() < alpha]
            Sset = set(S)
            X = {c: rng.randrange(2) for c in coords}
            Aprime = [
                i for i in coords
                if i in Sset and not any(p in Sset for p in probes[i])
            ]
            tot += len(Aprime)
            maxA = max(maxA, len(Aprime))
            # y ranges over Gamma = {y : y_j = X_j off S}
            if len(S) <= 12:
                ys = itertools.product((0, 1), repeat=len(S))
            else:
                ys = (tuple(rng.randrange(2) for _ in S) for _ in range(4096))
            table = {}
            for vals in ys:
                y = dict(X)
                for c, v in zip(S, vals):
                    y[c] = v
                x = [[y[(b, k)] for k in range(m)] for b in range(m)]
                a = hint(x, m, delta)
                yA = tuple(y[i] for i in Aprime)
                # decoding identity on E_i: server-2 answer constant on Gamma
                for i in Aprime:
                    js, u = recinfo[i]
                    out = a[js]
                    for b in range(m):
                        if b != i[0]:
                            out ^= x[b][u[b]]
                    assert out == y[i]
                if a in table:
                    assert table[a] == yA, "y_A' not a function of the hint"
                else:
                    table[a] = yA
            assert len(Aprime) <= l1
        mean = tot / trials
        bound = I_size / (16 * T)
        print(f"[B] m={m} n={n} T={T} l1={l1}: max|A'|={maxA} <= l1; "
              f"mean|A'|={mean:.3f} >= |I|/(16T)={bound:.3f}: {mean >= bound}")
        assert mean >= bound


# ---------------------------------------------------------------- C
def binom_lower_tail(n, p, thr):
    # Pr[Bin(n,p) < thr], exact in floating point via log-space terms
    s = 0.0
    k = 0
    while k < thr:
        s += math.comb(n, k) * p ** k * (1 - p) ** (n - k)
        k += 1
    return s


def section_C():
    assert math.exp(-1.5) < 0.25
    worst = 0.0
    for n in (12, 13, 20, 50, 100, 500, 2000):
        for pn in (12, 12.5, 15, 20, 40, 100):
            p = pn / n
            if p > 1:
                continue
            t = binom_lower_tail(n, p, pn / 2)
            worst = max(worst, t)
            assert t <= 0.25 and t <= math.exp(-pn / 8) + 1e-15
    print(f"[C] max over grid of Pr[|S| < pn/2] = {worst:.4f} (<= 1/4 and <= e^(-pn/8))")
    # corollary algebra: with 1 <= m, l1 <= C:
    # m log2(8m)(16 l1 + 2) <= C log2(8C) * 18 C, so 18 C^2 log2(8C) > 3pn/8.
    for C in range(1, 200):
        for m in (1, C // 2 + 1, C):
            for l1 in (0, 1, C):
                lhs = m * math.log2(8 * m) * (16 * l1 + 2)
                assert lhs <= 18 * C * C * math.log2(8 * C) + 1e-9
    assert Fraction(3, 8) / 18 == Fraction(1, 48)
    print("[C] corollary algebra: 16*l1+2 <= 18C for 1 <= l1 <= C (l1 = 0 also fine); 3/(8*18) = 1/48")


# ---------------------------------------------------------------- D
def solve_logC(log_rhs):
    # smallest log2 C with 2 log2 C + log2(3 + log2 C) >= log_rhs (bisection in log space)
    lo, hi = 0.0, 2000.0
    for _ in range(300):
        mid = (lo + hi) / 2
        if 2 * mid + math.log2(3 + mid) > log_rhs:
            hi = mid
        else:
            lo = mid
    return hi


def section_D():
    for d in (2, 3, 4):
        ratios = []
        for e in (20, 40, 80, 160, 320, 640):
            L = float(e)  # log2 n
            log_rhs = L - math.log2(96) - (d - 1) * math.log2(2 * L)  # s = n^2, K = 1
            lC = solve_logC(log_rhs)
            ratios.append(2.0 ** (lC + (d / 2) * math.log2(L) - L / 2))
        print(f"[D] d={d}: C*(log2 n)^(d/2)/sqrt(n) at log2 n = 20,40,...,640: "
              + ", ".join(f"{r:.4f}" for r in ratios))
        # at log2 n = 20 and d = 4 the solution is clamped near C = 1 (bound vacuous); skip it
        tail = ratios[1:]
        assert max(tail) / min(tail) < 1.6 and abs(tail[-1] / tail[-2] - 1) < 0.03


# ---------------------------------------------------------------- E
def section_E():
    for n in (2, 3, 5, 8):
        views = {}
        for i in range(n):
            law = defaultdict(Fraction)
            for c in (0, 1):
                for r in range(n):  # uniform index sent to the other server
                    w = Fraction(1, 2 * n)
                    q = [None, None]
                    q[c] = i
                    q[1 - c] = r
                    law[(0, q[0])] += w
                    law[(1, q[1])] += w
                    for x in itertools.product((0, 1), repeat=n):
                        assert x[q[c]] == x[i]
            views[i] = law
        tvmax = Fraction(0)
        for i in range(n):
            for j in range(i + 1, n):
                for srv in (0, 1):
                    keys = {k for k in list(views[i]) + list(views[j]) if k[0] == srv}
                    tv = sum(abs(views[i][k] - views[j][k]) for k in keys) / 2
                    assert tv == Fraction(1, 2)
                    tvmax = max(tvmax, tv)
        print(f"[E] n={n}: TV between any two indices' views = {tvmax}; correct for every coin; "
              f"communication {2*math.ceil(math.log2(n))+2}")


# ---------------------------------------------------------------- F
def section_F():
    for m in range(1, 9):
        # e_1 in span_{F3}{e_1 + e_j}? Coefficient of e_j (j >= 2) is c_j, so need all c_j = 0,
        # then the combination is 0 != e_1. Check by brute force for m <= 6.
        if m <= 6:
            for cs in itertools.product(range(3), repeat=m):
                v = [sum(cs) % 3] + [c % 3 for c in cs]
                assert v != [1] + [0] * m
        cond = defaultdict(Counter)
        for db in itertools.product((0, 1), repeat=m + 1):
            key = tuple((db[0] + db[j]) % 3 for j in range(1, m + 1))
            cond[key][db[0]] += 1
        total = 2 ** (m + 1)
        H = 0.0
        for key, cnt in cond.items():
            w = sum(cnt.values())
            h = -sum((c / w) * math.log2(c / w) for c in cnt.values() if c)
            H += w / total * h
        assert abs(H - 2.0 ** (-m)) < 1e-12
    print("[F] F3 example: e_1 not in W (m<=6 brute force); H(DB_1 | W DB) = 2^-m exactly for m=1..8")


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    section_D()
    section_E()
    section_F()
    print("ALL REFEREE CHECKS PASSED")
