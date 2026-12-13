"""Certified computations for the Schur-product rank bound R_4 < 0.2879 (Section VI,
Theorem 2, Lemmas 5 and 7, Proposition 2, Remark 3, Table III and Appendices C-D of the paper).

Pure Python 3 standard library (fractions, math, random).  Section F optionally uses numpy
for floating-point sanity checks and is skipped if numpy is missing.  Run from this directory:

    python3 certify_r4_schur.py > certify_r4_schur.out.txt        # about 5 s

Everything in Sections A-E is exact (rational arithmetic, exact big-integer comparisons, or
rational interval enclosures with outward rounding).  Section F is floating point and is
labelled as a sanity check only; nothing in the paper depends on it.

A. Exact symbolic identities for the local kernel K = 4 P diag(1-4e) P, P = I - J/4,
   e = p - 1/4, computed with a small multivariate polynomial class over Q in the free
   variables e1,e2,e3 (e4 = -e1-e2-e3), u1,u2,u3 (u4 = -u1-u2-u3) and b:
     * K_aa = 3 - 8 e_a and K_ad = -1 + 4(e_a + e_d)                         (Lemma 5(a))
     * K_aa + K_dd - 2 K_ad = 16 (1 - p_a - p_d)                             (factor 16)
     * sum_a p_a K_aa = 3 - 8V,  V = |e|^2                                    (mean diagonal)
     * tr(P diag(e) P) = 0 and |P diag(e) P|_F^2 = V/2                       (spectrum of D)
     * z^T (K o K - bK) z = 3 + 8V + L u^T D u + 32 (e^T u)^2 - 2 u^T (12 I + 4 D) e
       for z = 1/4 + u, u in 1^perp, D = P diag(1-4e) P, L = 4(2-b)          (Appendix C)
     * at e = 0: K o K = 2K + 3J                                              (Lemma 5(e))
B. Lemma 5(d) row certificates (exact rationals): V <= 0.0588 on {min p >= 0.18} (vertex
   enumeration; V is convex), m = 4 sqrt(V/3) <= 0.56 exactly, the worst-corner condition
   h <= 8, and the discriminant condition A2 > 0, B2^2 <= 4 A2 C2 of the quadratic
   (c+8)(L(1-m) + 6m^2) - (16-4m)^2 in m.
C. Exact tightness of rows 3 and 4: K o K - bK - (3-cV)J is singular positive semidefinite
   (all principal minors >= 0, determinant 0) at p = (5,5,5,7)/22 and p = (1,1,1,2)/5.
D. Proposition 2 (exact): log2(50/41) < 0.2879; H2(x0) + x0 log2 3 < 0.2878875 < 0.2879 at
   x0 = 1857/50000 (exact big-integer comparisons); for each row and both endpoints of its
   v-interval, A = 3(1-x0) - c v > 0 and g(v) = 4 x0 A - (3 - 8v - 8r - b x0)^2 > 0 with
   r = 0.2879; g is concave (g'' = -128), so g > 0 on each whole interval; the intervals
   cover [0, 0.0588].
E. Remark 3 (rational interval arithmetic): the q = 4 first linear-programming fixed point
   R = H2(g4(2R)) + g4(2R) log2 3, g4(d) = 3/4 - d/2 - sqrt(3 d (1-d))/2, lies in
   (0.2845312, 0.2845313).
F. Floating-point sanity (numpy, optional): minimum eigenvalue of K o K - bK - (3-cV)J on a
   grid of the region; the Schur recurrence (Lemma 7) on random small instances.
"""
from fractions import Fraction as Q
import itertools
import math
import random

random.seed(20261213)

# ----------------------------------------------------------------------------- polynomials
NV = 7  # e1 e2 e3 u1 u2 u3 b


class Poly:
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = {k: v for k, v in (t or {}).items() if v != 0}

    @staticmethod
    def const(c):
        return Poly({(0,) * NV: Q(c)})

    @staticmethod
    def var(i):
        e = [0] * NV
        e[i] = 1
        return Poly({tuple(e): Q(1)})

    def __add__(self, o):
        o = o if isinstance(o, Poly) else Poly.const(o)
        t = dict(self.t)
        for k, v in o.t.items():
            t[k] = t.get(k, 0) + v
        return Poly(t)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Poly) else Poly.const(o)))

    def __rsub__(self, o):
        return Poly.const(o) - self

    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly({k: v * Q(o) for k, v in self.t.items()})
        t = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                t[k] = t.get(k, 0) + v1 * v2
        return Poly(t)

    __rmul__ = __mul__

    def iszero(self):
        return not self.t


def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(m)), Poly()) for j in range(p)] for i in range(n)]


def section_A():
    e = [Poly.var(0), Poly.var(1), Poly.var(2)]
    e.append(-(e[0] + e[1] + e[2]))
    u = [Poly.var(3), Poly.var(4), Poly.var(5)]
    u.append(-(u[0] + u[1] + u[2]))
    b = Poly.var(6)
    p = [ea + Q(1, 4) for ea in e]
    V = sum((ea * ea for ea in e), Poly())
    P = [[Poly.const((1 if a == d else 0) - Q(1, 4)) for d in range(4)] for a in range(4)]
    Dg = [[(1 - 4 * e[a]) if a == d else Poly() for d in range(4)] for a in range(4)]
    Eg = [[e[a] if a == d else Poly() for d in range(4)] for a in range(4)]
    D = mat_mul(mat_mul(P, Dg), P)              # P diag(1-4e) P
    K = [[4 * D[a][d] for d in range(4)] for a in range(4)]
    for a in range(4):
        assert (K[a][a] - (3 - 8 * e[a])).iszero()
        for d in range(4):
            if a != d:
                assert (K[a][d] - (-1 + 4 * (e[a] + e[d]))).iszero()
                assert (K[a][a] + K[d][d] - 2 * K[a][d] - 16 * (1 - p[a] - p[d])).iszero()
    assert (sum((p[a] * K[a][a] for a in range(4)), Poly()) - (3 - 8 * V)).iszero()
    PEP = mat_mul(mat_mul(P, Eg), P)
    assert sum((PEP[a][a] for a in range(4)), Poly()).iszero()
    fro = sum((PEP[a][d] * PEP[a][d] for a in range(4) for d in range(4)), Poly())
    assert (fro - V * Q(1, 2)).iszero()
    # expansion identity
    z = [ua + Q(1, 4) for ua in u]
    lhs = sum((z[a] * (K[a][d] * K[a][d] - b * K[a][d]) * z[d] for a in range(4) for d in range(4)), Poly())
    L = 4 * (2 - b)
    uDu = sum((u[a] * D[a][d] * u[d] for a in range(4) for d in range(4)), Poly())
    eu = sum((e[a] * u[a] for a in range(4)), Poly())
    uDe = sum((u[a] * D[a][d] * e[d] for a in range(4) for d in range(4)), Poly())
    rhs = 3 + 8 * V + L * uDu + 32 * eu * eu - 2 * (12 * eu + 4 * uDe)
    assert (lhs - rhs).iszero()
    # uniform marginals: K o K = 2K + 3J
    for a in range(4):
        for d in range(4):
            Ku = 3 if a == d else -1
            assert Ku * Ku == 2 * Ku + 3
    print("A: symbolic identities verified exactly (entries, factor 16, mean diagonal 3-8V,"
          " trace 0 and Frobenius V/2, expansion of Appendix C, uniform K o K = 2K + 3J)")


# ----------------------------------------------------------------------------- B, C
ROWS = [(Q("1.14"), Q("69.54"), Q(0), Q("0.004")),
        (Q("1.1"), Q("66.25"), Q("0.004"), Q("0.007")),
        (Q(1), Q("59.2"), Q("0.007"), Q("0.02")),
        (Q(0), Q(28), Q("0.02"), Q("0.0588"))]
PMIN = Q("0.18")


def section_B():
    verts = set(itertools.permutations([1 - 3 * PMIN, PMIN, PMIN, PMIN]))
    Vmax = max(sum((x - Q(1, 4)) ** 2 for x in v) for v in verts)
    assert Vmax == Q("0.0588")
    assert 16 * Vmax / 3 == Q("0.56") ** 2          # m_max = 0.56 exactly
    smin = 1 - Q("0.56")
    for b, c, _, _ in ROWS:
        L = 4 * (2 - b)
        assert L > 0 and c > 0
        assert 32 * Vmax * (4 / smin + 4) <= 8 * L      # h <= 8 everywhere on the region
        A2, B2, C2 = 6 * (c + 8) - 16, 128 - L * (c + 8), L * (c + 8) - 256
        assert A2 > 0 and B2 * B2 <= 4 * A2 * C2
        print("B: row (b,c)=(%s,%s): L=%s, discriminant 4AC-B^2=%s >= 0"
              % (b, c, L, 4 * A2 * C2 - B2 * B2))
    print("B: V <= 0.0588 and m <= 0.56 on the region; h <= 8; all four discriminant certificates hold")


def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1) ** j * A[0][j] * det([r[:j] + r[j + 1:] for r in A[1:]]) for j in range(len(A)))


def K_exact(p):
    e = [x - Q(1, 4) for x in p]
    K = [[(3 - 8 * e[a]) if a == d else (-1 + 4 * (e[a] + e[d])) for d in range(4)] for a in range(4)]
    return K, sum(x * x for x in e)


def section_C():
    for b, c, p in [(Q(1), Q("59.2"), [Q(5, 22)] * 3 + [Q(7, 22)]),
                    (Q(0), Q(28), [Q(1, 5)] * 3 + [Q(2, 5)])]:
        K, V = K_exact(p)
        M = [[K[a][d] ** 2 - b * K[a][d] - (3 - c * V) for d in range(4)] for a in range(4)]
        minors = [det([[M[i][j] for j in S] for i in S])
                  for k in range(1, 5) for S in itertools.combinations(range(4), k)]
        assert min(minors) == 0 and det(M) == 0
        print("C: row (b,c)=(%s,%s) is tight: singular PSD at p=%s (V=%s)" % (b, c, [str(x) for x in p], V))


# ----------------------------------------------------------------------------- D
def section_D():
    r = Q("0.2879")
    # puncturing cost log2(50/41) < 0.2879  <=>  50^10000 < 41^10000 * 2^2879
    assert 50 ** 10000 < 41 ** 10000 * 2 ** 2879
    # rank exponent: x0 = k/n, n = 50000, k = 1857;  H2(x0)+x0 log2 3 = log2(n^n 3^k / (k^k (n-k)^(n-k))) / n
    n, k = 50000, 1857
    x0 = Q(k, n)
    assert x0 == Q("0.03714")
    num = n ** n * 3 ** k
    den = k ** k * (n - k) ** (n - k)
    assert num < den * 2 ** 14395                       # < 0.2879   (0.2879 * 50000 = 14395)
    assert num ** 8 < den ** 8 * 2 ** 115155            # < 0.2878875 (0.2878875 * 400000 = 115155)
    assert Q("0.2878875") * 400000 == 115155 and r * 50000 == 14395
    print("D: log2(50/41) < 0.2879 and H2(x0)+x0*log2(3) < 0.2878875 < 0.2879 at x0 = 0.03714 (exact integers)")
    # rows cover [0, Vmax]
    assert ROWS[0][2] == 0 and ROWS[-1][3] == Q("0.0588")
    assert all(ROWS[i][3] == ROWS[i + 1][2] for i in range(3))
    for b, c, lo, hi in ROWS:
        worst = None
        for v in (lo, hi):
            A = 3 * (1 - x0) - c * v
            assert A > 0
            g = 4 * x0 * A - (3 - 8 * v - 8 * r - b * x0) ** 2
            assert g > 0
            lam = float(b * x0) + 2 * math.sqrt(float(x0 * A))
            mg = lam - float(3 - 8 * v - 8 * r)
            worst = mg if worst is None else min(worst, mg)
        # g(v) is a concave quadratic in v (leading coefficient -64), so g > 0 on [lo, hi];
        # the lambda-margin is concave too, so its minimum over [lo, hi] is at an endpoint.
        print("D: row (b,c)=(%s,%s), v in [%s,%s]: A>0, g>0 at both ends; min margin lambda-(3-8v-8r) = %.5f"
              % (b, c, lo, hi, worst))
    print("D: Proposition 2 certified")


# ----------------------------------------------------------------------------- E
def ln_iv(z, terms=45):
    """Rational enclosure [lo, hi] of ln z, z > 0 rational (atanh series with tail bound)."""
    z = Q(z)
    j = 0
    while z >= 2:
        z /= 2
        j += 1
    while z < 1:
        z *= 2
        j -= 1

    def atanh2(t):  # 2 atanh(t) for 0 <= t <= 1/3
        s = 2 * sum(t ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
        return s, s + 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))

    l2lo, l2hi = atanh2(Q(1, 3))
    lo, hi = atanh2((z - 1) / (z + 1))
    return (lo + j * l2lo, hi + j * l2hi) if j >= 0 else (lo + j * l2hi, hi + j * l2lo)


def rnd(x, down, D=10 ** 30):
    """Round a rational outward to denominator D (keeps fractions small)."""
    f = math.floor(x * D) if down else math.ceil(x * D)
    return Q(f, D)


def sqrt_iv(x, D=10 ** 30):
    s = math.isqrt(math.floor(x * D * D))
    return Q(s, D), Q(s + 1, D)


def H4_iv(x):
    """Enclosure of H2(x) + x log2 3 (bits) for rational 0 < x < 3/4."""
    l2 = ln_iv(Q(2))
    l3 = ln_iv(Q(3))
    lx = ln_iv(x)
    l1x = ln_iv(1 - x)
    # nats: -x ln x - (1-x) ln(1-x) + x ln 3 ; ln x < 0, ln(1-x) < 0
    lo = -x * lx[1] - (1 - x) * l1x[1] + x * l3[0]
    hi = -x * lx[0] - (1 - x) * l1x[0] + x * l3[1]
    return lo / l2[1], hi / l2[0]


def g4_iv(d):
    s = sqrt_iv(3 * d * (1 - d))
    return rnd(Q(3, 4) - d / 2 - s[1] / 2, True), rnd(Q(3, 4) - d / 2 - s[0] / 2, False)


def section_E():
    # Phi(R) = R - H4(g4(2R)) is increasing: g4 decreases on (0,3/4), H4 increases on (0,3/4).
    lo, hi = Q("0.2845312"), Q("0.2845313")
    glo = g4_iv(2 * lo)        # enclosure of g4(2 lo)
    ghi = g4_iv(2 * hi)
    assert 0 < glo[0] and ghi[1] < Q(3, 4)
    # Phi(lo) < 0:  lo < H4(g4(2 lo)) >= H4(lower end)
    assert lo < H4_iv(glo[0])[0]
    # Phi(hi) > 0:  hi > H4(g4(2 hi)) <= H4(upper end)
    assert hi > H4_iv(ghi[1])[1]
    print("E: q=4 first-LP fixed point R = H4(g4(2R)) lies in (0.2845312, 0.2845313) (rational intervals)")


# ----------------------------------------------------------------------------- F
def section_F():
    try:
        import numpy as np
    except ImportError:
        print("F: numpy not available; floating-point sanity checks skipped")
        return
    rng = np.random.default_rng(20261213)

    def Kf(p):
        e = np.asarray(p, float) - 0.25
        P = np.eye(4) - 0.25
        return 4 * P @ np.diag(1 - 4 * e) @ P, float(e @ e)

    N = 70
    for b, c, _, _ in ROWS:
        b, c = float(b), float(c)
        worst = 1e9
        for i in range(N + 1):
            for j in range(N + 1 - i):
                for k in range(N + 1 - i - j):
                    p = 0.18 + 0.28 * np.array([i, j, k, N - i - j - k]) / N
                    K, V = Kf(p)
                    worst = min(worst, np.linalg.eigvalsh(K * K - b * K - (3 - c * V))[0])
        print("F: row (b,c)=(%.2f,%.2f): grid min eigenvalue %.2e (float; >= -1e-12 expected)" % (b, c, worst))
        assert worst > -1e-10
    worst = 0.0
    for _ in range(30):
        n = int(rng.integers(3, 6))
        M = int(rng.choice([12, 16, 20]))
        cols = []
        for i in range(n):
            lo = math.ceil(0.18 * M)
            cnt = [lo] * 4
            for _ in range(M - 4 * lo):
                cnt[int(rng.integers(4))] += 1
            col = np.repeat(np.arange(4), cnt)
            rng.shuffle(col)
            cols.append(col)
        C = np.array(cols).T
        Ks, Vs = [], []
        for i in range(n):
            p = np.bincount(C[:, i], minlength=4) / M
            K, V = Kf(p)
            Ks.append(K[np.ix_(C[:, i], C[:, i])])
            Vs.append(V)
        v = sum(Vs) / n
        b, c = next((float(bb), float(cc)) for bb, cc, l, h in ROWS if float(l) <= v <= float(h))
        T = sum(Ks)

        def E(j):
            if j == 0:
                return np.ones((M, M))
            S = np.zeros((M, M))
            for sub in itertools.combinations(range(n), j):
                Pm = np.ones((M, M))
                for i in sub:
                    Pm = Pm * Ks[i]
                S += Pm
            return S
        for j in range(1, n):
            Dm = T * E(j) - (j + 1) * E(j + 1) - b * j * E(j) - (3 * (n - j + 1) - c * n * v) * E(j - 1)
            worst = min(worst, np.linalg.eigvalsh((Dm + Dm.T) / 2)[0] / max(1.0, np.abs(Dm).max()))
    print("F: Schur recurrence (Lemma 7) on 30 random instances: worst normalized min eigenvalue %.1e" % worst)
    assert worst > -1e-10


if __name__ == "__main__":
    section_A()
    section_B()
    section_C()
    section_D()
    section_E()
    section_F()
    print("ALL CERTIFIED")
