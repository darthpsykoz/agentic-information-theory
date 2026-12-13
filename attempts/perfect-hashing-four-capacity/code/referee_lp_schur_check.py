"""Independent referee checks for attempts/perfect-hashing-four-capacity/2026-12-12-codex-serial-r1.md.

Claim under review: R_4 < 0.2879 via a weighted (non-uniform) first-LP / Schur-product argument.

Sections
  A. Exact-rational identity tests (random rational points) for the local kernel K:
     entry formulas, the factor 16 in the Hansel distance, mean diagonal 3-8V,
     ||P diag(e) P||_F^2 = V/2, and the quadratic-form expansion used for Claim 1.
  B. Adversarial floating-point search for the minimum eigenvalue of
     K o K - b K - (3 - c V) J over {p : min p_a >= 0.18} for each row (b, c).
  C. Exact-rational replay of the analytic Claim-1 certificate (h <= 8, discriminant),
     done independently of the attempt's script.
  D. Small-instance test of the Schur recurrence
        T o E_j >= (j+1) E_{j+1} + b j E_j + [3(n-j+1) - c n v] E_{j-1}
     on random balanced codes (min eigenvalue of the difference).
  E. Exact/interval checks of the Claim-2 numerics: puncture cost, rank exponent,
     lambda > 3 - 8v - 8r on every row interval (dense exact grid plus the concavity
     argument), positivity of A, and the window construction margins.
  F. Method limits: uniform-marginal fixed point (q=4 MRRW1 with delta = 2r) and the
     best r certifiable with the four listed rows.
  G. Exact tightness of rows (1, 59.2) and (0, 28) at explicit rational marginals.

Run:  python3 referee_lp_schur_check.py   (numpy, scipy; fractions for exact parts)
"""
from fractions import Fraction as Q
import itertools
import math
import random

import numpy as np
from scipy.optimize import minimize

random.seed(20261213)
np.random.seed(20261213)

ROWS = [(Q('1.14'), Q('69.54'), Q(0), Q('.004')),
        (Q('1.1'), Q('66.25'), Q('.004'), Q('.007')),
        (Q(1), Q('59.2'), Q('.007'), Q('.02')),
        (Q(0), Q(28), Q('.02'), Q('.0588'))]
PMIN = Q('0.18')


# ----------------------------------------------------------------------------- A
def K_exact(p):
    e = [pa - Q(1, 4) for pa in p]
    d = [1 - 4 * ea for ea in e]
    P = [[(1 if a == b else 0) - Q(1, 4) for b in range(4)] for a in range(4)]
    PD = [[P[a][b] * d[b] for b in range(4)] for a in range(4)]
    return [[4 * sum(PD[a][t] * P[t][b] for t in range(4)) for b in range(4)] for a in range(4)], e


def rand_simplex_point(lo=PMIN):
    while True:
        w = [Q(random.randint(1, 10 ** 6)) for _ in range(4)]
        s = sum(w)
        p = [x / s for x in w]
        if min(p) >= lo:
            return p


def section_A(trials=300):
    for _ in range(trials):
        p = rand_simplex_point(Q(0))
        K, e = K_exact(p)
        V = sum(x * x for x in e)
        for a in range(4):
            assert K[a][a] == 3 - 8 * e[a]
            for d in range(4):
                if a != d:
                    assert K[a][d] == -1 + 4 * (e[a] + e[d])
                    assert K[a][a] + K[d][d] - 2 * K[a][d] == 16 * (1 - p[a] - p[d])
        assert sum(p[a] * K[a][a] for a in range(4)) == 3 - 8 * V
        # Frobenius norm of P diag(e) P
        P = [[(1 if a == b else 0) - Q(1, 4) for b in range(4)] for a in range(4)]
        M = [[sum(P[a][t] * e[t] * P[t][b] for t in range(4)) for b in range(4)] for a in range(4)]
        assert sum(M[a][b] ** 2 for a in range(4) for b in range(4)) == V / 2
        assert sum(M[a][a] for a in range(4)) == 0
        # expansion identity for z = 1/4 + u, u ⟂ 1, arbitrary b
        b = Q(random.randint(-300, 300), 100)
        u = [Q(random.randint(-10 ** 4, 10 ** 4), 997) for _ in range(3)]
        u.append(-sum(u))
        z = [Q(1, 4) + ui for ui in u]
        lhs = sum(z[a] * (K[a][d] ** 2 - b * K[a][d]) * z[d] for a in range(4) for d in range(4))
        D = [[sum(P[a][t] * (1 - 4 * e[t]) * P[t][d] for t in range(4)) for d in range(4)] for a in range(4)]
        uDu = sum(u[a] * D[a][d] * u[d] for a in range(4) for d in range(4))
        eu = sum(e[a] * u[a] for a in range(4))
        uDe = sum(u[a] * D[a][d] * e[d] for a in range(4) for d in range(4))
        L = 4 * (2 - b)
        rhs = 3 + 8 * V + L * uDu + 32 * eu ** 2 - 2 * (12 * eu + 4 * uDe)
        assert lhs == rhs, (lhs, rhs)
    # maximum of V on the min>=0.18 polytope is at the vertices (0.46,.18,.18,.18)
    v = [Q('0.46'), PMIN, PMIN, PMIN]
    assert sum((x - Q(1, 4)) ** 2 for x in v) == Q('0.0588')
    print('A: exact identity tests passed on', trials, 'random rational points')


# ----------------------------------------------------------------------------- B
def K_float(p):
    p = np.asarray(p, float)
    e = p - 0.25
    P = np.eye(4) - 0.25
    return 4 * P @ np.diag(1 - 4 * e) @ P, float(e @ e)


def mineig(p, b, c):
    K, V = K_float(p)
    return np.linalg.eigvalsh(K * K - b * K - (3 - c * V) * np.ones((4, 4)))[0]


def param(y):
    # map R^3 -> simplex with min >= 0.18 (softmax onto the shrunken simplex)
    w = np.exp(np.concatenate([y, [0.0]]))
    w = w / w.sum()
    return 0.18 + 0.28 * w


def section_B():
    out = []
    for b, c, _, _ in ROWS:
        b, c = float(b), float(c)
        best = (1e9, None)
        # dense grid on the shrunken simplex (step 0.28/100)
        N = 100
        for i in range(N + 1):
            for j in range(N + 1 - i):
                for k in range(N + 1 - i - j):
                    l = N - i - j - k
                    p = 0.18 + 0.28 * np.array([i, j, k, l]) / N
                    m = mineig(p, b, c)
                    if m < best[0]:
                        best = (m, p)
        # local refinement from many starts
        for _ in range(150):
            y0 = np.random.randn(3) * 3
            r = minimize(lambda y: mineig(param(y), b, c), y0, method='Nelder-Mead',
                         options={'xatol': 1e-12, 'fatol': 1e-15, 'maxiter': 4000})
            if r.fun < best[0]:
                best = (r.fun, param(r.x))
        out.append((b, c, best[0], best[1]))
        print('B: row b=%.2f c=%.2f  min eigenvalue %.3e at p=%s' % (b, c, best[0], np.round(best[1], 5)))
    # sharpness: smallest valid c for each b (bisection with grid) -- informational only
    return out


# ----------------------------------------------------------------------------- C
def section_C():
    V_max, s_min = Q('0.0588'), Q('0.44')
    for b, c, _, _ in ROWS:
        L = 4 * (2 - b)
        assert L > 0
        # h <= 8 needs 16 V (1+s)/s <= L at the worst corner (V max, s min)
        assert 16 * V_max * (1 + s_min) / s_min <= L
        # (c+8)(L(1-m)+6m^2) - (16-4m)^2 >= 0 for all real m
        A2 = 6 * (c + 8) - 16
        B2 = 128 - L * (c + 8)
        C2 = L * (c + 8) - 256
        assert A2 > 0 and B2 * B2 <= 4 * A2 * C2
        # also check on m in [0, .56] by exact grid (redundant)
        for t in range(0, 561):
            m = Q(t, 1000)
            assert (c + 8) * (L * (1 - m) + 6 * m * m) >= (16 - 4 * m) ** 2
    print('C: analytic Claim-1 certificate replayed in exact rationals for all four rows')


# ----------------------------------------------------------------------------- D
def section_D(trials=40):
    worst = 0.0
    for t in range(trials):
        n = random.choice([3, 4, 5])
        M = random.choice([12, 16, 20])
        # random code whose columns are random arrangements of a multiset with every symbol
        # count >= 0.18 M (non-uniform allowed); codewords need not be distinct or 4-hash,
        # since the recurrence is a pure matrix identity/inequality
        cols = []
        for i in range(n):
            lo = math.ceil(0.18 * M)
            cnt = [lo] * 4
            for _ in range(M - 4 * lo):
                cnt[random.randrange(4)] += 1
            col = [a for a in range(4) for _ in range(cnt[a])]
            random.shuffle(col)
            cols.append(col)
        C = np.array(cols).T
        ps = [np.bincount(C[:, i], minlength=4) / M for i in range(n)]
        assert min(p.min() for p in ps) >= 0.18
        Ks, Vs = [], []
        for i in range(n):
            K, V = K_float(ps[i])
            Ks.append(K[np.ix_(C[:, i], C[:, i])])
            Vs.append(V)
        v = sum(Vs) / n
        T = sum(Ks)
        b, c = None, None
        for bb, cc, lo, hi in ROWS:
            if float(lo) <= v <= float(hi):
                b, c = float(bb), float(cc)
                break

        def E(j):
            if j == 0:
                return np.ones((M, M))
            S = np.zeros((M, M))
            for sub in itertools.combinations(range(n), j):
                P = np.ones((M, M))
                for i in sub:
                    P = P * Ks[i]
                S += P
            return S
        for j in range(1, n):
            Dm = T * E(j) - (j + 1) * E(j + 1) - b * j * E(j) - (3 * (n - j + 1) - c * n * v) * E(j - 1)
            m = np.linalg.eigvalsh((Dm + Dm.T) / 2)[0]
            scale = max(1.0, np.abs(Dm).max())
            worst = min(worst, m / scale)
        # Hansel distance identity on words
        for x in range(M):
            for y in range(M):
                lhs = T[x, x] + T[y, y] - 2 * T[x, y]
                rhs = 16 * sum(1 - ps[i][C[x, i]] - ps[i][C[y, i]] for i in range(n) if C[x, i] != C[y, i])
                assert abs(lhs - rhs) < 1e-9
    print('D: Schur recurrence on %d random balanced codes: worst normalized min eigenvalue %.2e' % (trials, worst))
    assert worst > -1e-10


# ----------------------------------------------------------------------------- E
LN2_LO = Q(6931471805599453, 10 ** 16)  # ln 2 = 0.69314718055994530942...
LN2_HI = Q(6931471805599454, 10 ** 16)


def ln_interval(z, terms=60):
    """Rigorous enclosure of ln z for rational z>0 via atanh series + geometric tail."""
    k = 0
    while z > 2:
        z /= 2
        k += 1
    while z < 1:
        z *= 2
        k -= 1
    t = (z - 1) / (z + 1)
    s = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    lo, hi = s, s + tail
    if k >= 0:
        return lo + k * LN2_LO, hi + k * LN2_HI
    return lo + k * LN2_HI, hi + k * LN2_LO


def log2_interval(z):
    lo, hi = ln_interval(z)
    lo2 = lo / LN2_HI if lo >= 0 else lo / LN2_LO
    hi2 = hi / LN2_LO if hi >= 0 else hi / LN2_HI
    return lo2, hi2


def section_E():
    r = Q('0.2879')
    # puncture cost
    assert log2_interval(Q(50, 41))[1] < r
    # rank exponent H2(x0) + x0 log2 3 < r, x0 = 0.03714
    x0 = Q('0.03714')
    up = (-x0 * log2_interval(x0)[0] - (1 - x0) * log2_interval(1 - x0)[0]
          + x0 * log2_interval(Q(3))[1])
    assert up < r
    print('E: rank exponent H2(x0)+x0 log2 3 <= %.8f < 0.2879 ; puncture cost log2(50/41) <= %.6f'
          % (float(up), float(log2_interval(Q(50, 41))[1])))
    # lambda condition on each row interval: exact dense grid (redundant with concavity)
    margins = []
    for b, c, lo, hi in ROWS:
        worst = None
        for t in range(0, 201):
            v = lo + (hi - lo) * Q(t, 200)
            A = 3 * (1 - x0) - c * v
            assert A > 0
            g = 4 * x0 * A - (3 - 8 * v - 8 * r - b * x0) ** 2
            assert g > 0
            # margin in lambda units, as float
            lam = float(b * x0) + 2 * math.sqrt(float(x0 * A))
            mg = lam - float(3 - 8 * v - 8 * r)
            worst = mg if worst is None else min(worst, mg)
        margins.append(worst)
    print('E: lambda - (3-8v-8r) minimum margins per row:', ['%.5f' % m for m in margins])
    # Concavity: g(v) = 4x0(3(1-x0)-cv) - (3-8v-8r-bx0)^2 has g'' = -128 < 0.


# ----------------------------------------------------------------------------- F
def H2(x):
    return -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def best_r_for(b_of_v, c_of_v, vgrid):
    """Smallest r such that for every v in vgrid there is x in (0,3/4) with
    H2(x)+x log2 3 < r and b x + 2 sqrt(x(3(1-x)-c v)) > 3-8v-8r."""
    def ok(r):
        # largest admissible x: H2(x)+x log2 3 = r (lambda is increasing in x here)
        lo, hi = 1e-12, 0.75
        for _ in range(100):
            mid = (lo + hi) / 2
            if H2(mid) + mid * math.log2(3) < r:
                lo = mid
            else:
                hi = mid
        x = lo
        for v in vgrid:
            b, c = b_of_v(v), c_of_v(v)
            A = 3 * (1 - x) - c * v
            if A <= 0 or b * x + 2 * math.sqrt(x * A) <= 3 - 8 * v - 8 * r:
                return False
        return True
    lo, hi = 0.2, 0.3
    for _ in range(80):
        mid = (lo + hi) / 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def section_F():
    # uniform marginals: K o K = 3J + 2K exactly, so b=2, c irrelevant at v=0
    r_unif = best_r_for(lambda v: 2.0, lambda v: 0.0, [0.0])
    # classical q=4 MRRW1 fixed point R = MRRW1(delta=2R)
    def mrrw(delta):
        th = 0.75 - delta / 2 - 0.5 * math.sqrt(3 * delta * (1 - delta))
        return H2(th) + th * math.log2(3)
    lo, hi = 0.2, 0.3
    for _ in range(100):
        mid = (lo + hi) / 2
        if mrrw(2 * mid) < mid:
            hi = mid
        else:
            lo = mid
    print('F: uniform-marginal limit of the method r=%.6f ; q=4 MRRW1 fixed point R=MRRW1(2R): %.6f'
          % (r_unif, hi))
    rows = [(float(b), float(c), float(lo_), float(hi_)) for b, c, lo_, hi_ in ROWS]

    def pick(v):
        for b, c, l, h in rows:
            if l <= v <= h:
                return b, c
        raise ValueError
    vg = list(np.linspace(0, 0.0588, 600))
    r_rows = best_r_for(lambda v: pick(v)[0], lambda v: pick(v)[1], vg)
    print('F: best r certifiable with the four listed rows (float search): %.6f' % r_rows)


# ----------------------------------------------------------------------------- G
def section_G():
    """Exact tightness of Claim 1: rows (1, 59.2) and (0, 28) have zero discriminant, and the
    matrix K o K - bK - (3 - cV)J is singular PSD (all principal minors >= 0, min = 0)
    at p = (5,5,5,7)/22 and p = (1,1,1,2)/5 respectively."""
    def det(A):
        if len(A) == 1:
            return A[0][0]
        return sum((-1) ** j * A[0][j] * det([r[:j] + r[j + 1:] for r in A[1:]]) for j in range(len(A)))
    for b, c, p in [(Q(1), Q('59.2'), [Q(5, 22)] * 3 + [Q(7, 22)]),
                    (Q(0), Q(28), [Q(1, 5)] * 3 + [Q(2, 5)])]:
        K, e = K_exact(p)
        V = sum(x * x for x in e)
        M = [[K[a][d] ** 2 - b * K[a][d] - (3 - c * V) for d in range(4)] for a in range(4)]
        minors = [det([[M[i][j] for j in S] for i in S])
                  for k in range(1, 5) for S in itertools.combinations(range(4), k)]
        assert min(minors) == 0 and det(M) == 0
        print('G: row b=%s c=%s is exactly tight (singular PSD) at p=%s, V=%s'
              % (b, c, [str(x) for x in p], V))


if __name__ == '__main__':
    section_A()
    section_C()
    section_E()
    section_F()
    section_D()
    section_B()
    section_G()
