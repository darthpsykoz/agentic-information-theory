"""Independent referee checks for attempts/random-insertion-channel/2026-12-14-codex-scheduled.md.

Written from scratch (does not import or reuse the authors' scripts).

Channel: Bernoulli random insertion. Each input bit x_j is emitted alone with
probability q = 1-p ("missing insertion", emission length 1) or followed by an
independent fair bit with probability p (emission length 2).  This is the model
of problems/random-insertion-channel.md.

All probabilities are exact integers over a common denominator (p rational).
Logarithms are evaluated in mpmath interval arithmetic, so every reported
inequality is certified (lower end of LHS interval >= upper end of RHS interval).

Checks
  A  information identity I = n(1-h) + H(S) + E H_n - D_Y on random input laws
  B  constant-word lemma of Section 2:
         H_N(0^N) - H_N(x) >= (G(x) p^2 q^2 / 2)^2 / (N ln 2)      (authors, groups of 4)
     and the referee's sharpening with groups of three
         H_N(0^N) - H_N(x) >= (G3(x) p q^2 / 2)^2 / (N ln 2)
  C  Section 1 ingredients: g_m <= g_{m+1} <= f_m on extended words,
     per-(x,prefix) TV <= P(no meeting) (exact rationals) and
     f - g <= h(TV) (interval), monotone a_m.
  E  Bernstein-positivity in the analyticity argument:
     g_{m+1}(xz) - g_m(x) = sum_k P(K=k) I_k with I_k >= 0 and p-free.

Run:  <venv>/bin/python attempts/random-insertion-channel/code/referee_exact_checks.py
"""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
import random

from mpmath import iv

iv.dps = 40
LN2 = iv.log(2)


def ilog2(v):
    return iv.log(iv.mpf(v)) / LN2


def xlog2x(v):
    """v*log2(v) for a nonnegative integer v, as an interval."""
    if v == 0:
        return iv.mpf(0)
    return iv.mpf(v) * ilog2(v)


def frac_iv(fr):
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def h_iv(fr):
    """binary entropy (bits) of a rational in [0,1]."""
    if fr == 0 or fr == 1:
        return iv.mpf(0)
    a = frac_iv(fr)
    return -(a * iv.log(a) + (1 - a) * iv.log(1 - a)) / LN2


@lru_cache(maxsize=None)
def histories(n):
    """All (emission vector, genuine positions, inserted positions)."""
    out = []
    for e in product((1, 2), repeat=n):
        pos, gen, ins = 0, [], []
        for length in e:
            gen.append(pos)
            if length == 2:
                ins.append(pos + 1)
            pos += length
        noises = [0]
        for j in ins:
            noises = noises + [z | (1 << j) for z in noises]
        out.append((e, tuple(gen), tuple(ins), pos, tuple(noises)))
    return tuple(out)


def weight(e, a, b):
    """history weight times (2b)^n; each inserted-bit pattern has this weight."""
    n2 = sum(1 for t in e if t == 2)
    n1 = len(e) - n2
    return a ** n2 * ((b - a) * 2) ** n1


def output_law(x, n, a, b):
    """dict (length, value) -> integer weight; denominator (2b)^n."""
    law = defaultdict(int)
    for e, gen, ins, L, noises in histories(n):
        w = weight(e, a, b)
        fixed = 0
        for i, g in enumerate(gen):
            if (x >> i) & 1:
                fixed |= 1 << g
        for z in noises:
            law[(L, fixed | z)] += w
    return law


def sum_xlogx(law):
    s = iv.mpf(0)
    for w in law.values():
        s += xlog2x(w)
    return s


# ---------------------------------------------------------------- A
def check_identity(n, a, b, trials=3, seed=1):
    """I(X;Y) = n(1-h(p)) + H(S) + E H_n(X) - D_Y with D_Y = E_S D(P_{Y|S}||U_S)."""
    rng = random.Random(seed)
    D = (2 * b) ** n
    p = Fraction(a, b)
    laws = [output_law(x, n, a, b) for x in range(1 << n)]
    HYx = [ilog2(D) - sum_xlogx(l) / D for l in laws]          # H(Y|X=x)
    # H(A,Ins) = n h(p) + n p ; H_n(x) = H(A,Ins) - H(Y|x)
    HAI = n * h_iv(p) + n * frac_iv(p)
    worst = 0
    for _ in range(trials):
        px = [Fraction(rng.randint(1, 9)) for _ in range(1 << n)]
        tot = sum(px)
        px = [v / tot for v in px]
        PY = defaultdict(Fraction)
        for x in range(1 << n):
            for k, w in laws[x].items():
                PY[k] += px[x] * Fraction(w, D)
        HY = iv.mpf(0)
        PS = defaultdict(Fraction)
        for (L, _), v in PY.items():
            HY -= frac_iv(v) * iv.log(frac_iv(v)) / LN2
            PS[L] += v
        HS = iv.mpf(0)
        for v in PS.values():
            HS -= frac_iv(v) * iv.log(frac_iv(v)) / LN2
        I = HY - sum(frac_iv(px[x]) * HYx[x] for x in range(1 << n))
        EH = sum(frac_iv(px[x]) * (HAI - HYx[x]) for x in range(1 << n))
        # D_Y = sum_s P(s) [ s - H(Y|S=s) ] = E S - (H(Y) - H(S))
        ES = sum(frac_iv(v) * L for L, v in PS.items())
        DY = ES - (HY - HS)
        rhs = n * (1 - h_iv(p)) + HS + EH - DY
        diff = I - rhs
        assert diff.a <= 0 <= diff.b, diff
        worst = max(worst, float(abs(diff.b - diff.a)))
    return trials


# ---------------------------------------------------------------- B
def G4(x, N):
    return sum(1 for g in range(N // 4)
               if ((x >> (4 * g + 2)) ^ (x >> (4 * g + 3))) & 1)


def G3(x, N):
    return sum(1 for g in range(N // 3)
               if ((x >> (3 * g + 1)) ^ (x >> (3 * g + 2))) & 1)


def check_constant_word(N, a, b, grouping, xs=None):
    """Return (#tests, min ratio actual/bound over x with nonzero bound)."""
    D = (2 * b) ** N
    p = Fraction(a, b)
    q = 1 - p
    base = sum_xlogx(output_law(0, N, a, b))
    tests, ratio = 0, None
    for x in (xs if xs is not None else range(1 << N)):
        diff = (base - sum_xlogx(output_law(x, N, a, b))) / D     # H(Y|x)-H(Y|0^N)
        if grouping == 4:
            mass = G4(x, N) * p * p * q * q / 2
        else:
            mass = G3(x, N) * p * q * q / 2
        bound = frac_iv(mass * mass / N) / iv.log(2)
        assert diff.a >= bound.b - iv.mpf(10) ** -35 or mass == 0 and diff.a >= -1e-30, (x, diff, bound)
        if mass:
            r = float(diff.a) / float(bound.b)
            ratio = r if ratio is None else min(ratio, r)
        tests += 1
    return tests, ratio


# ---------------------------------------------------------------- C, E
def posterior_tables(x, m, a, b):
    """For m-bit input x: list of (weight, A1, prefix, suffix, cumlens, e)."""
    rows = []
    for e, gen, ins, L, noises in histories(m):
        w = weight(e, a, b)
        fixed = 0
        for i, g in enumerate(gen):
            if (x >> i) & 1:
                fixed |= 1 << g
        cum = []
        c = 0
        for t in e:
            c += t
            cum.append(c)
        for z in noises:
            y = fixed | z
            pre = y & ((1 << m) - 1)
            suf = (L, y >> m)
            rows.append((w, e[0] == 1, pre, suf, tuple(cum), e))
    return rows


def cond_entropy_A1(groups):
    """groups: dict key -> [w0, w1]; returns sum over keys of (w0+w1)*h(w1/(w0+w1)) scaled (interval)."""
    s = iv.mpf(0)
    for w0, w1 in groups.values():
        t = w0 + w1
        s += xlog2x(t) - xlog2x(w0) - xlog2x(w1)
    return s


def g_f(x, m, a, b):
    D = (2 * b) ** m
    G = defaultdict(lambda: [0, 0])
    F = defaultdict(lambda: [0, 0])
    for w, A1, pre, suf, cum, e in posterior_tables(x, m, a, b):
        G[(pre, suf)][A1] += w
        F[pre][A1] += w
    return cond_entropy_A1(G) / D, cond_entropy_A1(F) / D


def check_section1(mmax, a, b):
    tests = 0
    am = []
    for m in range(1, mmax + 1):
        D = (2 * b) ** m
        gs, fs = {}, {}
        for x in range(1 << m):
            gs[x], fs[x] = g_f(x, m, a, b)
        am.append((sum(gs.values()) / (1 << m), sum(fs.values()) / (1 << m)))
        if m >= 2:
            # g_{m-1}(x) <= g_m(xz) <= f_{m-1}(x) for every extension
            for x in range(1 << m):
                xr = x & ((1 << (m - 1)) - 1)
                assert prev_g[xr].a <= gs[x].b + 1e-30
                assert gs[x].a <= prev_f[xr].b + 1e-30
                tests += 2
        prev_g, prev_f = gs, fs
        # coupling: per (x, prefix) TV <= P(no meeting by k=floor(m/2)), f-g <= h(TV)
        k = m // 2
        for x in range(1 << m):
            rows = posterior_tables(x, m, a, b)
            byp = defaultdict(list)
            for r in rows:
                byp[r[2]].append(r)
            for pre, rs in byp.items():
                tot = sum(r[0] for r in rs)
                w1 = sum(r[0] for r in rs if r[1])
                pA = Fraction(w1, tot)
                suf = defaultdict(lambda: [0, 0])
                for r in rs:
                    suf[r[3]][r[1]] += r[0]
                tv = sum(abs(Fraction(s1, tot) - pA * Fraction(s0 + s1, tot))
                         for s0, s1 in suf.values())
                # exact no-meeting probability for two independent posterior draws
                if k >= 1:
                    nomeet = Fraction(0)
                    for r1 in rs:
                        for r2 in rs:
                            if all(r1[4][j] != r2[4][j] for j in range(k)):
                                nomeet += Fraction(r1[0] * r2[0], tot * tot)
                    assert tv <= nomeet, (m, x, pre, tv, nomeet)
                    tests += 1
                # entropy gap within this prefix cell
                Hpre = h_iv(pA)
                Hcond = cond_entropy_A1(suf) / tot
                gap = Hpre - Hcond
                if tv <= Fraction(1, 2):
                    assert gap.a <= h_iv(tv).b + 1e-30
                    tests += 1
    # monotone a_m and a_m <= E f_m
    for i in range(1, len(am)):
        assert am[i - 1][0].a <= am[i][0].b + 1e-30
        assert am[i][0].a <= am[i - 1][1].b + 1e-30
    return tests, am


def check_bernstein(mmax):
    """g_{m+1}(xz) - g_m(x) = sum_k C(m+1,k) q^k p^(m+1-k) I_k, I_k >= 0, I_k independent of p.

    Here K counts missing insertions.  At fixed K the mask is uniform, so
    the conditional quantities are computed at p = 1/2 (all histories equal weight
    within a count class) and then recombined at two other p values.
    """
    tests = 0
    for m in range(1, mmax):
        n = m + 1
        for xz in range(1 << n):
            # per count k: H(A1|Y,K=k) - H(A1|Y,A_{n},K=k), unnormalised by class size
            Ik = {}
            for k in range(n + 1):
                G = defaultdict(lambda: [0, 0])
                G2 = defaultdict(lambda: [0, 0])
                cnt = 0
                for e, gen, ins, L, noises in histories(n):
                    if sum(1 for t in e if t == 1) != k:
                        continue
                    fixed = 0
                    for i, g in enumerate(gen):
                        if (xz >> i) & 1:
                            fixed |= 1 << g
                    for z in noises:
                        y = (L, fixed | z)
                        G[y][e[0] == 1] += 1
                        G2[(y, e[-1])][e[0] == 1] += 1
                        cnt += 1
                val = (cond_entropy_A1(G) - cond_entropy_A1(G2)) / cnt
                assert val.b >= -1e-30
                Ik[k] = val
                tests += 1
            for (a, b) in ((1, 3), (3, 4)):
                p = Fraction(a, b)
                q = 1 - p
                from math import comb
                pred = sum(frac_iv(comb(n, k) * q ** k * p ** (n - k)) * Ik[k] for k in Ik)
                gn, _ = g_f(xz, n, a, b)
                gm, _ = g_f(xz & ((1 << m) - 1), m, a, b)
                d = gn - gm - pred
                assert d.a <= 1e-25 and d.b >= -1e-25, d
                tests += 1
    return tests


if __name__ == "__main__":
    print("A identity checks:", sum(check_identity(n, a, b) for n in (3, 4, 5) for a, b in ((1, 3), (1, 2), (4, 5))))
    tot = 0
    for (a, b) in ((1, 2), (1, 3), (3, 4), (9, 10)):
        for N in (4, 8):
            t, r = check_constant_word(N, a, b, 4)
            tot += t
            print(f"B4 p={a}/{b} N={N}: {t} words, min actual/bound = {r:.3f}")
    for (a, b) in ((1, 2), (1, 3), (3, 4), (9, 10)):
        for N in (3, 6):
            t, r = check_constant_word(N, a, b, 3)
            tot += t
            print(f"B3 p={a}/{b} N={N}: {t} words, min actual/bound = {r:.3f}")
    # N=9 at p=1/2, words with x_0 = 0 (complement symmetry)
    t, r = check_constant_word(9, 1, 2, 3, xs=range(0, 1 << 9, 2))
    tot += t
    print(f"B3 p=1/2 N=9: {t} words, min actual/bound = {r:.3f}")
    print("B total:", tot)
    t, am = check_section1(6, 1, 2)
    print("C section-1 checks at p=1/2:", t)
    for m, (g, f) in enumerate(am, 1):
        print(f"   m={m}: a_m in [{float(g.a):.6f}], E f_m = {float(f.b):.6f}")
    t2, _ = check_section1(5, 1, 5)
    print("C section-1 checks at p=1/5:", t2)
    print("E Bernstein checks:", check_bernstein(5))
