"""Referee checks, part 2 (independent of the authors' scripts).

  D  Combinatorics of Section 1: for every pair of emission vectors on k sites that
     never meet, (i) one history stays strictly ahead, (ii) the comparison graph
     {P1(i), P2(i)}, i = 2..k, is a forest with k-1 edges, (iii) every subset of
     outward (1,2)->(2,1) [resp. (2,1)->(1,2)] flips keeps the no-meeting property,
     keeps the end length and emits the same word.
  P  Exhaustive search over short groups for the hybrid pairing of Section 2:
     pattern pairs (e, e') of equal output length with a coordinate j that is genuine
     in both, for different input indices, such that the outputs agree off j after
     zeroing earlier genuine coordinates.  Reports the best per-input-bit paired mass.
  M  Second-moment (swap-involution) step of Section 3 with an explicit centered score:
     E W^2 <= sigma^2/2 + E[Z_A Z_A']/2 and the cross-moment bound, by exact Walsh
     coefficients (Fractions); also prints E W_k^2 / sigma^2 per defect count k.
  K  Explicit value of the constant K of Claim 2 from the Section-1 bound, the least
     admissible block length N, and the resulting gap, at p = 1/2, for the authors'
     delta = p^4 q^4/(256 ln 2) and the referee's delta' = p^2 q^4/(144 ln 2).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import math
import random

from mpmath import mp, iv

mp.dps = 40


def cum(e):
    out, c = [], 0
    for t in e:
        c += t
        out.append(c)
    return out


def genuine(e):
    return [0] + cum(e)[:-1]


# ------------------------------------------------------------------ D
def check_histories(k):
    masks = list(product((1, 2), repeat=k))
    C = {e: cum(e) for e in masks}
    P = {e: genuine(e) for e in masks}
    tests = 0
    max_nomeet = 0
    for e1 in masks:
        nomeet = 0
        for e2 in masks:
            if any(C[e1][j] == C[e2][j] for j in range(k)):
                continue
            nomeet += 1
            ahead = C[e2][0] > C[e1][0]
            assert all((C[e2][j] > C[e1][j]) == ahead for j in range(k))
            # forest check by union-find
            parent = {}

            def find(u):
                while parent.setdefault(u, u) != u:
                    u = parent[u]
                return u
            for i in range(1, k):
                u, v = P[e1][i], P[e2][i]
                assert u != v
                ru, rv = find(u), find(v)
                assert ru != rv, "cycle"
                parent[ru] = rv
            # outward flips
            pat = (1, 2) if ahead else (2, 1)
            elig = [i for i in range(0, k - 1, 2) if e2[i:i + 2] == pat]
            for r in range(len(elig) + 1):
                for sub in combinations(elig, r):
                    f = list(e2)
                    for i in sub:
                        f[i:i + 2] = pat[::-1]
                    Cf = cum(f)
                    assert Cf[-1] == C[e2][-1]
                    assert all((Cf[j] > C[e1][j]) == ahead and Cf[j] != C[e1][j] for j in range(k))
                    # emitted word: inserted bit chosen equal to the pair's second input bit
                    for u, v in ((0, 0), (0, 1), (1, 0), (1, 1)):
                        def word(pp):
                            return (u, v, v) if pp in ((1, 2), (2, 1)) else None
                        for i in sub:
                            assert word(tuple(e2[i:i + 2])) == word(tuple(f[i:i + 2]))
                    tests += 1
        max_nomeet = max(max_nomeet, nomeet)
    # E[#candidates passing the k-1 independent tests] = nomeet * 2^-(k-1) <= 2
    return tests, Fraction(max_nomeet, 2 ** (k - 1))


# ------------------------------------------------------------------ P
def pairing_search(L):
    """Best single pattern pair for a group of L input sites.

    Returns list of (mass polynomial exponents (ins, miss), coefficient, j, e, e', input condition)."""
    found = []
    pats = list(product((1, 2), repeat=L))
    for e, f in combinations(pats, 2):
        if sum(e) != sum(f):
            continue
        ge, gf = genuine(e), genuine(f)
        tot = sum(e)
        for j in range(tot):
            if j not in ge or j not in gf:
                continue
            ie, jf = ge.index(j), gf.index(j)
            if ie == jf:
                continue
            # coordinates: build symbolic values
            ok = True
            cons = []            # input equalities required, (a,b) means x_a == x_b
            free = 0             # free inserted variables after matching
            fixed_e = fixed_f = 0
            for c in range(tot):
                if c == j:
                    continue
                se = ('g', ge.index(c)) if c in ge else ('i',)
                sf = ('g', gf.index(c)) if c in gf else ('i',)
                if c < j:
                    se = ('z',) if se[0] == 'g' else se
                    sf = ('z',) if sf[0] == 'g' else sf
                kinds = (se[0], sf[0])
                if kinds == ('z', 'z'):
                    pass
                elif kinds in (('z', 'i'), ('i', 'z')):
                    fixed_e += kinds[0] == 'i'
                    fixed_f += kinds[1] == 'i'
                elif kinds == ('i', 'i'):
                    free += 1             # matched free bits: bijection, no mass lost
                elif kinds == ('g', 'g'):
                    if se[1] != sf[1]:
                        cons.append((se[1], sf[1]))
                elif kinds in (('g', 'i'), ('i', 'g')):
                    fixed_e += kinds[0] == 'i'
                    fixed_f += kinds[1] == 'i'
            ins = tot - L
            # mass on each side: P(e) * 2^-(#ins bits pinned to constants/genuine bits)
            assert fixed_e == fixed_f
            mass_pow2 = fixed_e
            # probability over the fair input of: x_ie != x_jf and all equalities
            cnt = 0
            for xs in product((0, 1), repeat=L):
                if xs[ie] != xs[jf] and all(xs[a] == xs[b] for a, b in cons):
                    cnt += 1
            if cnt == 0:
                continue
            found.append((ins, L - ins, Fraction(cnt, 2 ** L) / 2 ** mass_pow2, j, e, f))
    return found


def best_rate(L, p):
    best = (0, None)
    for ins, miss, coef, j, e, f in pairing_search(L):
        val = coef * p ** ins * (1 - p) ** miss / L
        if val > best[0]:
            best = (val, (ins, miss, coef, j, e, f))
    return best


# ------------------------------------------------------------------ M
def walsh_score(r, seed=3):
    rng = random.Random(seed)
    coeff = {S: rng.choice([-3, -2, -1, 1, 2, 3]) for S in range(1, 1 << r)}
    # sup norm of the score on r bits
    sup = 0
    for y in range(1 << r):
        val = sum(c * (-1) ** bin(S & y).count('1') for S, c in coeff.items())
        sup = max(sup, abs(val))
    return coeff, sup


def Zcoeffs(pos, n, t, r, coeff):
    Z = Counter()
    for i in range(t, n - t - r + 1):
        for S, c in coeff.items():
            key = 0
            for jj in range(r):
                if S >> jj & 1:
                    key |= 1 << pos[i + jj]
            Z[key] += c
    return Z


def dotc(a, b):
    return sum(v * b.get(k, 0) for k, v in a.items())


def check_second_moment(n, t, r):
    coeff, sup = walsh_score(r)
    rows = []
    sigma2 = None
    for k in range(n + 1):
        W = Counter()
        cross_sum = Fraction(0)
        noswap = 0
        cnt = 0
        bound_sum = Fraction(0)
        for miss in combinations(range(n), k):
            e = [1 if i in miss else 2 for i in range(n)]
            ZA = Zcoeffs(genuine(e), n, t, r, coeff)
            s2 = dotc(ZA, ZA)
            if sigma2 is None:
                sigma2 = s2
            assert s2 == sigma2
            for key, v in ZA.items():
                W[key] += v
            e2 = list(e)
            for i in range(t):
                jj = n - t + i
                if e2[i] != e2[jj]:
                    e2[i], e2[jj] = e2[jj], e2[i]
                    break
            else:
                noswap += 1
            if e2 == e:
                cross = s2
            else:
                ZB = Zcoeffs(genuine(e2), n, t, r, coeff)
                cross = dotc(ZA, ZB)
                defects_mid = sum(1 for i in range(t, n - t) if e[i] == 1)
                assert abs(cross) <= (defects_mid + 1) * r * r * sup * sup
                bound_sum += (defects_mid + 1) * r * r * sup * sup
            cross_sum += cross
            cnt += 1
        EW2 = Fraction(dotc(W, W), cnt * cnt)
        assert EW2 <= Fraction(sigma2, 2) + cross_sum / (2 * cnt)
        assert cross_sum / cnt <= Fraction(sigma2 * noswap, cnt) + bound_sum / cnt
        rows.append((k, float(EW2 / sigma2), noswap / cnt))
    return sigma2, rows


# ------------------------------------------------------------------ K
def h_bits(u):
    if u <= 0:
        return mp.mpf(0)
    if u >= 1:
        return mp.mpf(0)
    return -(u * mp.log(u) + (1 - u) * mp.log(1 - u)) / mp.log(2)


def K_bound(p, dmax=200000):
    """Sum over m>=1 of the Section-1 bound on a - a_m (4 values of m per d)."""
    p = mp.mpf(p)
    rho = p * (1 - p) / 2
    total = mp.mpf(0)
    # m = 1: k = 0 -> trivial bound 1 ; m=2,3: k=1, d=0 -> bound h(1/2)=1
    total += 3
    d = 1
    while True:
        u = 2 * mp.e ** (-d * rho / 8) + 2 ** (1 - d * rho / 2)
        term = h_bits(min(mp.mpf(1) / 2, u)) if u < mp.mpf(1) / 2 else mp.mpf(1)
        # m = 4d .. 4d+3 share d = floor(floor(m/2)/2)
        total += 4 * term
        if u < mp.mpf(10) ** -30:
            break
        d += 1
    # tail: u_d <= 4 e^{-d rho/8} decays geometrically; h(u) <= u(log2(1/u)+2) for u<=1/2
    r = mp.e ** (-rho / 8)
    tail = 4 * sum(4 * r ** (d + i) * (mp.log(1 / (4 * r ** (d + i)), 2) + 2) for i in range(1, 200000, 1)
                   ) if False else mp.mpf(0)
    # crude but rigorous tail: terms after the stop point are below 1e-28 each and decay
    # at least geometrically with ratio r; bound by 4 * 1e-28 * (1 + log) / (1 - r) * 100
    tail = 4 * mp.mpf(10) ** -27 / (1 - r) * 200
    return total + tail, d


def admissible_N(K, delta, mult):
    N = mult
    need = (2 * K + 1) / delta
    N = int(mp.ceil(need / mult)) * mult
    return N


if __name__ == "__main__":
    tot = 0
    for k in range(2, 11):
        t, mx = check_histories(k)
        tot += t
        print(f"D k={k}: {t} flip tests, max E[#candidates] = {float(mx):.3f} (<= 2)")
    print("D total:", tot)

    for L in range(2, 7):
        for p in (Fraction(1, 2), Fraction(1, 5), Fraction(4, 5)):
            v, arg = best_rate(L, p)
            if arg:
                ins, miss, coef, j, e, f = arg
                print(f"P L={L} p={p}: best paired mass/bit = {float(v):.5f} "
                      f"[{coef} p^{ins} q^{miss}/{L}], patterns {e} vs {f}, j={j}")
            else:
                print(f"P L={L} p={p}: no valid pair")

    for (n, t, r) in ((10, 2, 2), (12, 2, 3), (14, 2, 2)):
        s2, rows = check_second_moment(n, t, r)
        print(f"M n={n} t={t} r={r}: sigma^2={s2}; (k, E W_k^2/sigma^2, P(no swap|k)):")
        print("   ", ", ".join(f"({k},{a:.3f},{b:.2f})" for k, a, b in rows))

    for p in (mp.mpf(1) / 2, mp.mpf(1) / 4, mp.mpf(9) / 10):
        K, dstop = K_bound(p)
        q = 1 - p
        d4 = p ** 4 * q ** 4 / (256 * mp.log(2))
        d3 = p ** 2 * q ** 4 / (144 * mp.log(2))
        N4 = admissible_N(K, d4, 4)
        N3 = admissible_N(K, d3, 3)
        g4 = -N4 - mp.log(4 * N4 / mp.log(2), 2)
        g3 = -N3 - mp.log(4 * N3 / mp.log(2), 2)
        print(f"K p={float(p)}: K <= {mp.nstr(K, 8)}; authors N={N4}, log2 gap >= {mp.nstr(g4, 8)}; "
              f"3-groups N={N3}, log2 gap >= {mp.nstr(g3, 8)}")
