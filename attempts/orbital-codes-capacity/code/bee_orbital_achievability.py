"""Checks for attempts/orbital-codes-capacity/2026-12-12-claude-opus-5-5-cycle-permanent-achievability.md

Requires: mpmath (interval arithmetic), numpy, scipy.  Deterministic (seed 20261212), ~1 min.

Sections
  A. Brute-force regression of the cycle-permanent lemma (Claim 1):
       perm(I+E) - 1 <= exp(tr(E^2) / (2(1-lambda))) - 1 for random symmetric E >= 0.
  B. Brute-force regression of the union/permanent bound against exact ML error of small
     block-permutation orbit codes (Claim 2's first inequality).
  C. Floating-point table of R_bee(p) against C(p), C_ab(p), the giant-class converse B_p,
     Gemini's R_GV^*(p) and the Tamir-Merhav positivity threshold (Claim 4).
  D. Interval-arithmetic certificate (mpmath.iv, outward rounding) of Claim 5:
       (i)  R_bee(p) > log2(3)/3 >= C_ab(p) for all p in (0, 1/200]   (unconditional);
       (ii) R_bee(p) > max(r2, r3, r7)(p) on a grid covering [1/200, 79/10000], which with
            monotonicity gives R_bee > C_ab on (0, 79/10000] assuming Claim 3 of
            2026-12-07-codex-scheduled.md (C_ab = max(r2, r3, r7) for p <= 1/5).
  E. Asymptotic bound of Claim 3 checked at sample p (floating point).
"""
import itertools
import math
import random

import numpy as np
from mpmath import iv, mp
from scipy.optimize import brentq, minimize_scalar

random.seed(20261212)
np.random.seed(20261212)


def h(x):
    return 0.0 if x <= 0 or x >= 1 else -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def perm(A):
    n = len(A)
    return sum(math.prod(A[i][s[i]] for i in range(n)) for s in itertools.permutations(range(n)))


# ---------------------------------------------------------------- A
def section_A():
    worst = 1e9
    count = 0
    for trial in range(400):
        m = random.randint(2, 7)
        scale = random.choice([0.05, 0.1, 0.2, 0.3])
        E = np.zeros((m, m))
        for i in range(m):
            for j in range(i + 1, m):
                E[i, j] = E[j, i] = random.random() * scale
        lam = max(abs(np.linalg.eigvalsh(E)))
        if lam >= 1:
            continue
        lhs = perm((np.eye(m) + E).tolist()) - 1
        rhs = math.exp(np.trace(E @ E) / (2 * (1 - lam))) - 1
        worst = min(worst, rhs - lhs)
        count += 1
        assert lhs <= rhs + 1e-12, (lhs, rhs)
    print(f"A: {count} random instances, min slack {worst:.3e}  OK")


# ---------------------------------------------------------------- B
def ml_error_orbit(code_words, p):
    """Exact ML average error of a code (list of distinct binary tuples) on BSC(p)."""
    n = len(code_words[0])
    succ = 0.0
    for y in itertools.product((0, 1), repeat=n):
        best = 0.0
        for c in code_words:
            d = sum(a != b for a, b in zip(c, y))
            best = max(best, p**d * (1 - p) ** (n - d))
        succ += best
    return 1 - succ / len(code_words)


def section_B():
    cnt = 0
    for trial in range(60):
        b = random.randint(2, 4)
        m = random.randint(2, 4)
        if m * b > 12:
            continue
        cols = random.sample(list(itertools.product((0, 1), repeat=b)), m)
        p = random.choice([0.02, 0.05, 0.1, 0.2])
        Z = 2 * math.sqrt(p * (1 - p))
        words = sorted({tuple(x for j in range(m) for x in cols[s[j]])
                        for s in itertools.permutations(range(m))})
        assert len(words) == math.factorial(m)
        pe = ml_error_orbit(words, p)
        A = [[Z ** sum(x != y for x, y in zip(cols[i], cols[j])) for j in range(m)] for i in range(m)]
        bound = perm(A) - 1
        assert pe <= bound + 1e-12, (pe, bound)
        E = np.array(A) - np.eye(m)
        lam = max(abs(np.linalg.eigvalsh(E)))
        if lam < 1:
            assert bound <= math.exp(np.trace(E @ E) / (2 * (1 - lam))) - 1 + 1e-12
        cnt += 1
    print(f"B: {cnt} block-permutation orbit codes, exact ML error <= perm(A)-1 (<= cycle bound)  OK")


# ---------------------------------------------------------------- C
def ZL(p):
    Z = 2 * math.sqrt(p * (1 - p))
    return Z, -math.log2(Z)


def psi(s, Z):
    return (1 - math.log2(1 + Z ** (2 * s))) / (1 + s)


def R_bee(p):
    Z, L = ZL(p)
    r = minimize_scalar(lambda s: -psi(s, Z), bounds=(1e-12, 1), method="bounded",
                        options={"xatol": 1e-12})
    R0 = 1 - math.log2(1 + Z)
    return min(R0, -r.fun), r.x, R0


def hinv(y):
    return brentq(lambda d: h(d) - y, 1e-300, 0.5)


def R_gv(p, k):
    Z, L = ZL(p)
    return brentq(lambda R: R - k * hinv(1 - R) * L, 1e-12, 1 - 1e-12)


def B_p(p):
    Z, L = ZL(p)
    E = lambda d: 1 - h((1 - math.sqrt(1 - 2 * d)) / 2)
    d = brentq(lambda d: E(d) - 2 * d * L, 1e-15, 0.5 - 1e-15)
    return E(d)


def cyclic_words(s, supp):
    ws = set()
    for a in range(s):
        w = [0] * s
        for x in supp:
            w[(x + a) % s] = 1
        ws.add(tuple(w))
    return sorted(ws)


BLOCKS = {2: [0], 3: [0], 7: [0, 1, 3]}


def r_float(s, p):
    words = cyclic_words(s, BLOCKS[s])
    HY = 0.0
    for y in itertools.product((0, 1), repeat=s):
        py = sum(p ** sum(a != b for a, b in zip(w, y)) * (1 - p) ** (s - sum(a != b for a, b in zip(w, y)))
                 for w in words) / len(words)
        HY -= py * math.log2(py)
    return (HY - s * h(p)) / s


def C_ab_float(p):
    return max(r_float(s, p) for s in (2, 3, 7))


def section_C():
    print("C: p, C(p), C_ab(p), R_bee(p), s*, R_0(p), TM=psi(1), R_GV*(Gemini), B_p(giant converse)")
    for p in [1e-5, 1e-4, 1e-3, 3e-3, 5e-3, 7e-3, 7.5e-3, 1e-2, 2e-2, 5e-2, 0.1, 0.2]:
        Z, L = ZL(p)
        rb, sx, R0 = R_bee(p)
        print(f"   {p:<8g} {1-h(p):.4f} {C_ab_float(p):.4f} {rb:.4f} {sx:.4f} {R0:.4f} "
              f"{psi(1, Z):.4f} {R_gv(p, 1):.4f} {B_p(p):.4f}")
    cross = brentq(lambda p: R_bee(p)[0] - C_ab_float(p), 5e-3, 1e-2, xtol=1e-9)
    print(f"   floating-point crossover R_bee = C_ab at p ~ {cross:.6f}")
    crossG = brentq(lambda p: R_gv(p, 1) - C_ab_float(p), 1e-6, 1e-3, xtol=1e-12)
    print(f"   (Gemini R_GV^* = C_ab crossover at p ~ {crossG:.7f})")


# ---------------------------------------------------------------- D
iv.dps = 40


def iv_log2(x):
    return iv.log(x) / iv.log(2)


def psi_iv(p, s):
    p = iv.mpf(p)
    s = iv.mpf(s)
    Z2s = (4 * p * (1 - p)) ** s
    return (1 - iv_log2(1 + Z2s)) / (1 + s)


def R0_iv(p):
    p = iv.mpf(p)
    Z = iv.sqrt(4 * p * (1 - p))
    return 1 - iv_log2(1 + Z)


def r_iv(s, p):
    p = iv.mpf(p)
    words = cyclic_words(s, BLOCKS[s])
    HY = iv.mpf(0)
    for y in itertools.product((0, 1), repeat=s):
        py = iv.mpf(0)
        for w in words:
            d = sum(a != b for a, b in zip(w, y))
            py += p ** d * (1 - p) ** (s - d)
        py = py / len(words)
        HY -= py * iv_log2(py)
    hp = -p * iv_log2(p) - (1 - p) * iv_log2(1 - p)
    return (HY - s * hp) / s


def section_D():
    log3 = iv_log2(iv.mpf(3)) / 3
    # (i) unconditional part: p in (0, 1/200]
    pa = mp.mpf(1) / 200
    sa = mp.mpf("0.57")
    lo = min(psi_iv(pa, sa).a, R0_iv(pa).a)
    assert lo > log3.b, (lo, log3)
    print(f"D(i): R_bee(1/200) >= {mp.nstr(lo, 8)} > log2(3)/3 <= {mp.nstr(log3.b, 8)}  -> holds on (0,1/200]")
    # (ii) grid on [1/200, 7/1000]
    grid = [mp.mpf(1) / 200 + k * mp.mpf(1) / 100000 for k in range(0, 291)]
    assert abs(grid[-1] - mp.mpf(79) / 10000) < mp.mpf(10) ** -30
    ok = 0
    minslack = None
    for k in range(len(grid) - 1):
        pl, pr = grid[k], grid[k + 1]
        # R_bee decreasing in p: lower bound at right endpoint with a fixed s
        best = None
        for s in ("0.57", "0.59", "0.60", "0.61", "0.62", "0.63"):
            v = min(psi_iv(pr, mp.mpf(s)).a, R0_iv(pr).a)
            best = v if best is None else max(best, v)
        # C_ab decreasing in p: upper bound at left endpoint
        cab = max(r_iv(s, pl).b for s in (2, 3, 7))
        slack = best - cab
        assert slack > 0, (pl, pr, best, cab)
        minslack = slack if minslack is None else min(minslack, slack)
        ok += 1
    print(f"D(ii): {ok} cells on [1/200, 79/10000]: R_bee(right) > max(r2,r3,r7)(left), min slack {mp.nstr(minslack, 5)}  OK")


# ---------------------------------------------------------------- E
def section_E():
    print("E: 1 - R_bee(p) vs the explicit bound (log2(2L) + 1/ln2)/(2L) and 1 - B_p vs log2(L)/(4L)")
    for p in [1e-3, 1e-6, 1e-12, 1e-24, 1e-48]:
        Z, L = ZL(p)
        rb = R_bee(p)[0]
        bound = (math.log2(2 * L) + 1 / math.log(2)) / (2 * L)
        assert 1 - rb <= bound + 1e-12
        print(f"   p={p:<7g} L={L:8.3f}  1-R_bee={1-rb:.5f} <= {bound:.5f};  "
              f"1-B_p={1-B_p(p):.5f}, log2(L)/(4L)={math.log2(L)/(4*L):.5f}, log2(L)/(2L)={math.log2(L)/(2*L):.5f}")


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    section_D()
    section_E()
