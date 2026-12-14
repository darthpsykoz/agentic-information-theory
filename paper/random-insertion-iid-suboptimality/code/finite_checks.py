"""Exhaustive finite cross-checks of the ingredients of Theorems 1 and 2.

Channel (as in the paper): input bit x_i is emitted alone with probability q = 1-p
("missing insertion", emission length 1, A_i = 1), or followed by an independent fair
bit with probability p (emission length 2, A_i = 0); an insertion opportunity follows
every input bit, including the last one.

All probabilities are exact integers over a common denominator (p rational).  All
logarithms are evaluated in arb ball arithmetic (python-flint), so every asserted
inequality is certified.  The proofs in the paper are complete without these checks;
the checks guard against slips in the combinatorics.

  [I]  information identity  I(X;Y) = n(1-h(p)) + H(S) + E H_n(X) - D_Y   (Lemma 1)
  [M]  g_m(x) <= g_{m+1}(xz) <= f_m(x) on extended words                 (Lemma 2)
  [T]  per (x, prefix): TV(joint, product) <= P(no meeting by floor(m/2))  (exact
       rationals) and f - g <= hbar(TV) (certified)                       (Lemma 3)
  [F]  forest/flip combinatorics: for every pair of emission vectors on k <= 9 sites
       that never meet, one stays strictly ahead, the comparison edges P(i)-P'(i),
       i = 2..k, form a forest with k-1 edges, and every subset of outward flips
       preserves the emitted word, the end length and the no-meeting property (Lemma 4)
  [B]  Bernstein positivity: g_{m+1}(xz) - g_m(x) = sum_k C(m+1,k) q^k p^{m+1-k} gamma_k
       with p-free gamma_k >= 0                                             (Thm 1(c))
  [C]  constant-word lemma  H_N(0^N) - H_N(x) >= (G_3(x) p q^2 / 2)^2 / (N ln 2)
       for all x, N = 3, 6 (four values of p) and N = 9 (p = 1/2)          (Lemma 5)

Run:  python3 finite_checks.py      (about one minute)
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product, combinations
from math import comb
import random

from flint import arb, ctx, fmpq

ctx.prec = 160
LN2 = arb.const_log2()


def phi(w):
    """w log2 w for a nonnegative integer w (arb)."""
    return arb(0) if w == 0 else arb(w) * arb(w).log() / LN2


def Aq(fr):
    return arb(fmpq(fr.numerator, fr.denominator))


def h(fr):
    if fr == 0 or fr == 1:
        return arb(0)
    u = Aq(fr)
    return -(u * u.log() + (1 - u) * (1 - u).log()) / LN2


def hbar(fr):
    return h(min(fr, Fraction(1, 2)))


def le(x, y):
    """certified x <= y for arb balls (allowing exact ties)."""
    return x.upper() <= y.lower() or (x - y).upper() <= 0


@lru_cache(maxsize=None)
def histories(n):
    """(e, genuine positions, inserted positions, length); e_i in {1,2}."""
    out = []
    for e in product((1, 2), repeat=n):
        pos, gen, ins = 0, [], []
        for t in e:
            gen.append(pos)
            if t == 2:
                ins.append(pos + 1)
            pos += t
        out.append((e, tuple(gen), tuple(ins), pos))
    return tuple(out)


def noises(ins):
    vals = [0]
    for j in ins:
        vals = vals + [v | (1 << j) for v in vals]
    return vals


def wt(e, a, b):
    """probability of (mask e, one inserted-bit pattern) times (2b)^n."""
    n2 = sum(1 for t in e if t == 2)
    return a ** n2 * (2 * (b - a)) ** (len(e) - n2)


def embed(x, gen):
    f = 0
    for i, g in enumerate(gen):
        if (x >> i) & 1:
            f |= 1 << g
    return f


def output_law(x, n, a, b):
    law = defaultdict(int)
    for e, gen, ins, L in histories(n):
        w = wt(e, a, b)
        f = embed(x, gen)
        for z in noises(ins):
            law[(L, f | z)] += w
    return law


def sum_phi(values):
    c = Counter(values)
    s = arb(0)
    for w, k in c.items():
        s += k * phi(w)
    return s


# ------------------------------------------------------------------ [I]
def check_identity():
    rng = random.Random(7)
    tests = 0
    for n in (3, 4):
        for (a, b) in ((1, 3), (1, 2), (4, 5)):
            p = Fraction(a, b)
            D = (2 * b) ** n
            laws = [output_law(x, n, a, b) for x in range(1 << n)]
            HYx = [arb(D).log() / LN2 - sum_phi(l.values()) / D for l in laws]
            HAZ = n * h(p) + n * Aq(p)                  # H(A, Z) = n h(p) + n p
            for _ in range(3):
                px = [Fraction(rng.randint(1, 9)) for _ in range(1 << n)]
                tot = sum(px)
                px = [v / tot for v in px]
                PY = defaultdict(Fraction)
                for x in range(1 << n):
                    for k, w in laws[x].items():
                        PY[k] += px[x] * Fraction(w, D)
                PS = defaultdict(Fraction)
                for (L, _), v in PY.items():
                    PS[L] += v
                HY = sum((-Aq(v) * Aq(v).log() / LN2 for v in PY.values()), arb(0))
                HS = sum((-Aq(v) * Aq(v).log() / LN2 for v in PS.values()), arb(0))
                I = HY - sum((Aq(px[x]) * HYx[x] for x in range(1 << n)), arb(0))
                EH = sum((Aq(px[x]) * (HAZ - HYx[x]) for x in range(1 << n)), arb(0))
                ES = sum((Aq(v) * L for L, v in PS.items()), arb(0))
                DY = ES - (HY - HS)
                rhs = n * (1 - h(p)) + HS + EH - DY
                assert (I - rhs).contains(0)
                # D_Y <= D(P_X || U_n)
                DX = sum((Aq(v) * (Aq(v) * (1 << n)).log() / LN2 for v in px), arb(0))
                assert le(DY, DX)
                tests += 2
    return tests


# ------------------------------------------------------------------ [M], [T]
def rows(x, m, a, b):
    """(weight, A_1, prefix, suffix-key, cumulative lengths) for every history."""
    out = []
    for e, gen, ins, L in histories(m):
        w = wt(e, a, b)
        f = embed(x, gen)
        cum, c = [], 0
        for t in e:
            c += t
            cum.append(c)
        for z in noises(ins):
            y = f | z
            out.append((w, e[0] == 1, y & ((1 << m) - 1), (L, y >> m), tuple(cum)))
    return out


def cond_H(groups):
    s = arb(0)
    for w0, w1 in groups.values():
        s += phi(w0 + w1) - phi(w0) - phi(w1)
    return s


def g_f(x, m, a, b):
    D = (2 * b) ** m
    G = defaultdict(lambda: [0, 0])
    F = defaultdict(lambda: [0, 0])
    for w, a1, pre, suf, cum in rows(x, m, a, b):
        G[(pre, suf)][a1] += w
        F[pre][a1] += w
    return cond_H(G) / D, cond_H(F) / D


def check_monotone_and_coupling(mmax, a, b):
    tests = 0
    prev = None
    for m in range(1, mmax + 1):
        cur = {x: g_f(x, m, a, b) for x in range(1 << m)}
        if prev is not None:
            for x in range(1 << m):
                xr = x & ((1 << (m - 1)) - 1)
                assert le(prev[xr][0], cur[x][0])          # g_{m-1}(x) <= g_m(xz)
                assert le(cur[x][0], prev[xr][1])          # g_m(xz) <= f_{m-1}(x)
                tests += 2
        prev = cur
        k = m // 2
        if k == 0:
            continue
        for x in range(1 << m):
            byp = defaultdict(list)
            for r in rows(x, m, a, b):
                byp[r[2]].append(r)
            for pre, rs in byp.items():
                tot = sum(r[0] for r in rs)
                p1 = Fraction(sum(r[0] for r in rs if r[1]), tot)
                suf = defaultdict(lambda: [0, 0])
                for r in rs:
                    suf[r[3]][r[1]] += r[0]
                tv = sum(abs(Fraction(s1, tot) - p1 * Fraction(s0 + s1, tot))
                         for s0, s1 in suf.values())
                nomeet = Fraction(0)
                for r1 in rs:
                    for r2 in rs:
                        if all(r1[4][j] != r2[4][j] for j in range(k)):
                            nomeet += Fraction(r1[0] * r2[0], tot * tot)
                assert tv <= nomeet
                gap = h(p1) - cond_H(suf) / tot
                # certified up to the ball radius (gap = 0 = hbar(0) occurs exactly)
                assert gap.lower() <= hbar(tv).upper()
                assert le(gap, hbar(tv)) or (gap - hbar(tv)).upper() <= arb(10) ** -40
                tests += 2
    return tests


# ------------------------------------------------------------------ [F]
def check_forest_and_flips(kmax):
    tests = 0
    for k in range(2, kmax + 1):
        masks = list(product((1, 2), repeat=k))
        cums = {}
        for e in masks:
            c, cl = 0, []
            for t in e:
                c += t
                cl.append(c)
            cums[e] = cl
        for e1 in masks:
            for e2 in masks:
                c1, c2 = cums[e1], cums[e2]
                if any(c1[j] == c2[j] for j in range(k)):
                    continue
                ahead = c2[0] > c1[0]
                assert all((c2[j] > c1[j]) == ahead for j in range(k))
                # genuine positions P(i) = 1 + L_{i-1}, i = 2..k (1-based)
                P1 = [1 + c1[i - 1] for i in range(1, k)]
                P2 = [1 + c2[i - 1] for i in range(1, k)]
                parent = {}

                def find(u):
                    while parent.setdefault(u, u) != u:
                        parent[u] = parent[parent[u]]
                        u = parent[u]
                    return u
                for u, v in zip(P1, P2):
                    assert u != v and (v > u) == ahead
                    ru, rv = find(u), find(v)
                    assert ru != rv                 # no cycle: forest with k-1 edges
                    parent[ru] = rv
                tests += 1
                # outward flips on disjoint pairs (2i-1, 2i), i <= floor(k/2)
                src = (1, 2) if ahead else (2, 1)
                dst = (2, 1) if ahead else (1, 2)
                elig = [i for i in range(k // 2) if (e2[2 * i], e2[2 * i + 1]) == src]
                if k > 8:
                    continue
                for r in range(len(elig) + 1):
                    for S in combinations(elig, r):
                        e3 = list(e2)
                        for i in S:
                            e3[2 * i], e3[2 * i + 1] = dst
                        e3 = tuple(e3)
                        c3 = cums[e3]
                        assert c3[-1] == c2[-1]
                        assert all((c3[j] > c1[j]) == ahead and c3[j] != c1[j] for j in range(k))
                        # emitted word: symbols 'x_i' for genuine, 'z' for inserted;
                        # on a flipped pair with inserted bit equal to the second input
                        # bit both orders emit x_{2i-1} x_{2i} x_{2i}
                        def word(e, flipped):
                            out = []
                            for i, t in enumerate(e):
                                out.append(('x', i))
                                if t == 2:
                                    pr = i // 2
                                    if pr in flipped or pr in S0:
                                        out.append(('x', 2 * pr + 1))
                                    else:
                                        out.append(('z', i))
                            return out
                        S0 = set(S)
                        assert word(e2, S0) == word(e3, S0)
                        tests += 1
    return tests


# ------------------------------------------------------------------ [B]
def check_bernstein(mmax):
    tests = 0
    for m in range(1, mmax):
        n = m + 1
        for xz in range(1 << n):
            gam = {}
            for k in range(n + 1):
                G = defaultdict(lambda: [0, 0])
                G2 = defaultdict(lambda: [0, 0])
                cnt = 0
                for e, gen, ins, L in histories(n):
                    if sum(1 for t in e if t == 1) != k:
                        continue
                    f = embed(xz, gen)
                    for z in noises(ins):
                        y = (L, f | z)
                        G[y][e[0] == 1] += 1
                        G2[(y, e[-1])][e[0] == 1] += 1
                        cnt += 1
                v = (cond_H(G) - cond_H(G2)) / cnt
                assert v.upper() >= 0 and v.lower() >= -arb(10) ** -40
                gam[k] = v
                tests += 1
            for (a, b) in ((1, 3), (3, 4)):
                p = Fraction(a, b)
                q = 1 - p
                pred = sum((Aq(comb(n, k) * q ** k * p ** (n - k)) * gam[k] for k in gam), arb(0))
                d = g_f(xz, n, a, b)[0] - g_f(xz & ((1 << m) - 1), m, a, b)[0] - pred
                assert d.contains(0)
                tests += 1
    return tests


# ------------------------------------------------------------------ [C]
def G3(x, N):
    return sum(1 for g in range(N // 3) if ((x >> (3 * g + 1)) ^ (x >> (3 * g + 2))) & 1)


def check_constant_word(N, a, b, xs=None):
    D = (2 * b) ** N
    p = Fraction(a, b)
    q = 1 - p
    base = sum_phi(output_law(0, N, a, b).values())
    worst = None
    cnt = 0
    for x in (xs if xs is not None else range(1 << N)):
        diff = (base - sum_phi(output_law(x, N, a, b).values())) / D   # H_N(0^N) - H_N(x)
        mass = G3(x, N) * p * q * q / 2
        bound = Aq(mass * mass / N) / LN2
        if mass:
            assert le(bound, diff)
        else:                        # claim is diff >= 0; exact ties (x = 0^N) occur
            assert diff.lower() >= -arb(10) ** -40
        if mass:
            r = float(diff.lower()) / float(bound.upper())
            worst = r if worst is None else min(worst, r)
        cnt += 1
    return cnt, worst


if __name__ == "__main__":
    print("[I] identity and D_Y <= D(P_X||U) checks:", check_identity())
    for (a, b) in ((1, 2), (1, 5)):
        print(f"[M,T] monotonicity/coupling checks, p={a}/{b}, m<={6 if b == 2 else 5}:",
              check_monotone_and_coupling(6 if b == 2 else 5, a, b))
    print("[F] forest (k<=9) and flip (k<=8) checks:", check_forest_and_flips(9))
    print("[B] Bernstein checks (m+1<=5):", check_bernstein(5))
    total = 0
    for (a, b) in ((1, 5), (1, 2), (3, 4), (9, 10)):
        for N in (3, 6):
            c, r = check_constant_word(N, a, b)
            total += c
            print(f"[C] p={a}/{b} N={N}: {c} words pass; min actual/bound = {r:.2f}")
    xs = [x for x in range(1 << 9) if not (x & 1)]       # H_N(x) = H_N(complement x)
    c, r = check_constant_word(9, 1, 2, xs)
    total += c
    print(f"[C] p=1/2 N=9: {c} words (x_1=0, complement symmetry) pass; min actual/bound = {r:.2f}")
    print("[C] total words:", total)
    print("ALL CHECKS PASSED")
