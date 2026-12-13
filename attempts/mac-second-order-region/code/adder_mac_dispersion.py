#!/usr/bin/env python3
"""Binary additive erasure MAC (Kosut 2007.15664v2, Sec. VI-A): exact dispersion matrices.

Channel: X1, X2 in {0,1}; output Z = e w.p. g (erasure prob.), Z = X1 + X2 w.p. 1-g.
g = 0 is the noiseless binary adder MAC.  Inputs: the unique sum-rate-optimal product
input (uniform x uniform), no time sharing.

Information densities (units of log 2, so all values are exact integers here):
  i1  = log W(z|x1,x2) / P_{Z|X2}(z|x2)
  i2  = log W(z|x1,x2) / P_{Z|X1}(z|x1)
  i12 = log W(z|x1,x2) / P_Z(z)

Computed exactly with Fractions (entries in units of (log 2)^2):
  V_iid   = Cov[i]                                   (i.i.d. random coding, Tan-Kosut / Huang-Moulin)
  V_cc    = Cov[i] - Cov[E(i|X1)] - Cov[E(i|X2)]      (Scarlett-Martinez-Guillen i Fabregas, eq. (13))
  V_joint = E[Cov(i | X1, X2)]                        (SMG eq. (25): "impossible without cooperation")
and compared with the matrix gamma*(1-gamma)*[[5/2,3/2],[3/2,1]] used for the achievability
curve in Kosut, eq. (312) (ordering there: (sum, user 1)).

Part 2: exact uniqueness check of the sum-rate maximiser on a rational grid (illustration;
the analytic proof is in the attempt file).

Part 3: a small simulation of random constant-composition codebooks for the noiseless adder MAC
(g=0).  For a deterministic channel the optimal (ML) success probability of a code equals
(#distinct outputs x1+x2 over all message pairs)/(M1 M2), computed exactly per codebook.

Usage: python3 adder_mac_dispersion.py   (runtime ~1 min; seeds fixed)
"""
from fractions import Fraction as F
from itertools import product
import math
import numpy as np
from scipy.stats import norm


def exact_log2(r):
    """log2 of a positive Fraction that is a power of two (asserted)."""
    num, den = r.numerator, r.denominator
    if num >= den:
        k = num // den
        assert num == k * den and (k & (k - 1)) == 0, r
        return k.bit_length() - 1
    k = den // num
    assert den == k * num and (k & (k - 1)) == 0, r
    return -(k.bit_length() - 1)


def matrices(g):
    g = F(g)
    half = F(1, 2)
    outs = [0, 1, 2, 'e']

    def W(z, x1, x2):
        if z == 'e':
            return g
        return (1 - g) if z == x1 + x2 else F(0)

    PZ = {z: sum(half * half * W(z, a, b) for a in (0, 1) for b in (0, 1)) for z in outs}
    PZ_x2 = {(z, b): sum(half * W(z, a, b) for a in (0, 1)) for z in outs for b in (0, 1)}
    PZ_x1 = {(z, a): sum(half * W(z, a, b) for b in (0, 1)) for z in outs for a in (0, 1)}
    rows = []  # (prob, x1, x2, vector (i12, i1, i2))
    for a, b in product((0, 1), repeat=2):
        for z in outs:
            w = W(z, a, b)
            if w == 0:
                continue
            p = half * half * w
            i12 = exact_log2(w / PZ[z])
            i1 = exact_log2(w / PZ_x2[(z, b)])
            i2 = exact_log2(w / PZ_x1[(z, a)])
            rows.append((p, a, b, (F(i12), F(i1), F(i2))))

    def mean_vec(rs, wsum):
        return [sum(r[0] * r[3][k] for r in rs) / wsum for k in range(3)]

    def cov(rs):
        w = sum(r[0] for r in rs)
        m = mean_vec(rs, w)
        return [[sum(r[0] * (r[3][i] - m[i]) * (r[3][j] - m[j]) for r in rs) / w
                 for j in range(3)] for i in range(3)]

    Viid = cov(rows)
    # conditional means E[i | X1], E[i | X2], E[i | X1, X2]
    def cond_mean_cov(key):
        groups = {}
        for r in rows:
            groups.setdefault(key(r), []).append(r)
        pts = []
        for k, rs in groups.items():
            w = sum(r[0] for r in rs)
            pts.append((w, mean_vec(rs, w)))
        mu = [sum(w * m[i] for w, m in pts) for i in range(3)]
        return [[sum(w * (m[i] - mu[i]) * (m[j] - mu[j]) for w, m in pts) for j in range(3)]
                for i in range(3)], groups

    C1, _ = cond_mean_cov(lambda r: r[1])
    C2, _ = cond_mean_cov(lambda r: r[2])
    _, g12 = cond_mean_cov(lambda r: (r[1], r[2]))
    Vjoint = [[F(0)] * 3 for _ in range(3)]
    for k, rs in g12.items():
        w = sum(r[0] for r in rs)
        c = cov(rs)
        for i in range(3):
            for j in range(3):
                Vjoint[i][j] += w * c[i][j]
    Vcc = [[Viid[i][j] - C1[i][j] - C2[i][j] for j in range(3)] for i in range(3)]
    return Viid, Vcc, Vjoint


def fmt(M):
    return "[" + ", ".join("[" + ", ".join(str(x) for x in row) + "]" for row in M) + "]"


def part1():
    print("Part 1: dispersion matrices, ordering (i12, i1, i2), units (log 2)^2")
    for g in [F(0), F(1, 4), F(1, 2)]:
        Viid, Vcc, Vjoint = matrices(g)
        gb = 1 - g
        kosut = g * gb * F(5, 2)
        print(f" gamma={g}:")
        print("   V_iid  =", fmt(Viid))
        print("   V_cc   =", fmt(Vcc))
        print("   V_joint=", fmt(Vjoint))
        print(f"   sum entry: V_cc = {Vcc[0][0]}, Kosut (312) uses {kosut}, "
              f"formula 5/2*g*gb + gb^2/4 = {F(5,2)*g*gb + gb*gb/4}")
        assert Vcc[0][0] == F(5, 2) * g * gb + gb * gb / 4
        assert Vjoint[0][0] == kosut
        assert Vcc[0][1] == Vjoint[0][1] == F(3, 2) * g * gb and Vcc[1][1] == g * gb
    # Kosut Fig. 3(a)/(b) sum-rate point, gamma = 1/4, eps = 1e-3, in nats
    eps = 1e-3
    for g in [0.25]:
        gb = 1 - g
        v_claim = 2.5 * g * gb
        v_true = 2.5 * g * gb + gb * gb / 4
        print(f" gamma={g}, eps={eps}: sum second-order coefficient (nats)")
        print(f"   with conditional variance (Kosut (310)-(312)): {math.sqrt(v_claim)*norm.ppf(eps)*math.log(2):.4f}")
        print(f"   with the actual i.i.d./cc ensemble variance:   {math.sqrt(v_true)*norm.ppf(eps)*math.log(2):.4f}")
    print()


def H(ps):
    return -sum(p * math.log2(p) for p in ps if p > 0)


def part2(N=400):
    print("Part 2: H(X1+X2) over product Bern(p) x Bern(q) on a grid (max must be 1.5 only at 1/2,1/2)")
    best = (-1, None)
    second = -1
    for i in range(N + 1):
        p = i / N
        for j in range(N + 1):
            q = j / N
            h = H([(1 - p) * (1 - q), p + q - 2 * p * q, p * q])
            if h > best[0]:
                best = (h, (p, q))
            if abs(p - 0.5) + abs(q - 0.5) >= 0.05:
                second = max(second, h)
    print(f"   grid max {best[0]:.12f} at {best[1]};  max with |p-1/2|+|q-1/2|>=0.05: {second:.6f}\n")


def part3(seed=11):
    print("Part 3: random constant-composition codes, noiseless adder MAC (gamma=0)")
    print("   success = #distinct outputs / (M1 M2), averaged over codebook draws;")
    print("   normal approx with V=1/4 bit^2: Phi((log2 M1M2 - 1.5n)/sqrt(n/4) * (-1)) ;")
    print("   the conditional-variance claim (V=0) would predict success -> 1 for any L<0.")
    rng = np.random.default_rng(seed)
    for n, k1, k2, draws in [(12, 8, 8, 6), (16, 10, 10, 4), (16, 11, 11, 3), (16, 12, 12, 1), (20, 12, 12, 1)]:
        M1, M2 = 2 ** k1, 2 ** k2
        succ = []
        for _ in range(draws):
            def cb(M):
                A = np.zeros((M, n), dtype=np.int64)
                for r in range(M):
                    A[r, rng.permutation(n)[: n // 2]] = 1
                return A
            A, B = cb(M1), cb(M2)
            w = 3 ** np.arange(n, dtype=np.int64)
            a = A @ w
            b = B @ w
            ys = (a[:, None] + b[None, :]).ravel()
            succ.append(np.unique(ys).size / ys.size)
        L = (k1 + k2 - 1.5 * n) / math.sqrt(n)
        pred = norm.cdf(-L / 0.5)
        print(f"   n={n} log2(M1M2)={k1+k2} (1.5n={1.5*n}) L={L:+.3f}: "
              f"success={np.mean(succ):.4f}  normal approx (V=1/4)={pred:.4f}")
    print()


if __name__ == "__main__":
    part1(); part2(); part3()
