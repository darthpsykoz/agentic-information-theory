"""Independent referee checks (second review pass), written from the paper's statements only.

Part 1 (exact rational arithmetic, fractions.Fraction): Lemma 1 at parameters NOT used by the
  drafting script, r = sqrt(rho) in {1/4, 2/5, 3/4, 5/7, 7/8}, d in {D_c/3, 2 D_c/3, D_c}, all
  words of length n <= 6.  The joint law of (H, Y, Z) is enumerated directly from the
  construction (hidden path, emissions A_y/T, i.i.d. Bern(d) flips), and we check
    (a) X ~ P_n and Pr(Y=y, X=x) = Q(y) w_d(d_H(x,y));
    (b) N_H ~ Bin(n,p);
    (c) given (H,X)=(h,x) the Z_i are conditionally independent, Pr(Z_i=1|h,x) = d on hidden flips;
    (d) with Z_i ~ Bern(d') (d' in {1/7, 5/6}) the X_i are conditionally independent given H
        and Pr(X_i = +-1 | H) >= min(d', 1-d');
    lag-j correlation E[Y_1 Y_{1+j}] = rho^j / (1-2d)^2 (j >= 1), and the entries of A_{+-1}(d)
    are >= 0 at d = D_c and some entry is < 0 at d = D_c + 10^-6.
Part 2 (exact integer arithmetic): rational enclosure of D_c(1/4) = (3 - 2 sqrt 2)/6.
Part 3 (floating point, a spot check, NOT a proof): Lemma 2(a) on random Poisson-binomial laws,
  Lemma 2(b) on all 1 <= j <= N-1, N <= 400, and a grid of d.
Part 4 (Monte Carlo, NOT a proof): two rows of Table II recomputed with a different seed and a
  different algorithm (direct forward recursion over (hidden state, Hamming distance) on the
  reconstruction word, which does not use the sphere identity (eq:sphere)).
Run: python3 referee_independent_checks.py   (about 1-2 minutes)
"""
import math
import random
from fractions import Fraction as Fr
from itertools import product
from math import isqrt

import numpy as np
from statistics import NormalDist

S = (1, -1)


def A(y, d, r):
    rho = r * r
    z = 1 - 2 * d
    return {(1, 1): (1 + rho + 2 * y * r / z) / 4, (1, -1): (1 - rho) / 4,
            (-1, 1): (1 - rho) / 4, (-1, -1): (1 + rho - 2 * y * r / z) / 4}


def lemma1(r, d, n, dprime=None):
    """Enumerate Pr(H=h, Y=y, Z=z) exactly. Returns dict keyed by (h, y, z)."""
    rho = r * r
    p = (1 - rho) / 2
    T = {(a, b): (1 - p if a == b else p) for a in S for b in S}
    As = {y: A(y, d, r) for y in S}
    q = d if dprime is None else dprime
    out = {}
    for h in product(S, repeat=n + 1):
        ph = Fr(1, 2)
        for i in range(n):
            ph *= T[(h[i], h[i + 1])]
        for y in product(S, repeat=n):
            py = ph
            for i in range(n):
                e = (h[i], h[i + 1])
                py *= As[y[i]][e] / T[e]
            if py == 0:
                continue
            for z in product((0, 1), repeat=n):
                pz = py
                for zi in z:
                    pz *= q if zi else 1 - q
                out[(h, y, z)] = pz
    return out


def part1():
    for r in (Fr(1, 4), Fr(2, 5), Fr(3, 4), Fr(5, 7), Fr(7, 8)):
        rho = r * r
        p = (1 - rho) / 2
        Dc = (1 - r) ** 2 / (2 * (1 + rho))
        assert Dc == (1 - 2 * r / (1 + rho)) / 2 and 0 < Dc < p
        assert all(v >= 0 for y in S for v in A(y, Dc, r).values())
        assert any(v < 0 for y in S for v in A(y, Dc + Fr(1, 10 ** 6), r).values())
        for d in (Dc / 3, 2 * Dc / 3, Dc):
            for n in range(1, 7):
                J = lemma1(r, d, n)
                assert sum(J.values()) == 1
                PX, PYX, PHX, QY, PH = {}, {}, {}, {}, {}
                for (h, y, z), v in J.items():
                    x = tuple(yi * (-1) ** zi for yi, zi in zip(y, z))
                    PX[x] = PX.get(x, 0) + v
                    PYX[(y, x)] = PYX.get((y, x), 0) + v
                    QY[y] = QY.get(y, 0) + v
                    PHX.setdefault((h, x), {})
                    PHX[(h, x)][z] = PHX[(h, x)].get(z, 0) + v
                    PH[h] = PH.get(h, 0) + v
                # (a)
                for x in product(S, repeat=n):
                    F = sum(x[i] != x[i + 1] for i in range(n - 1))
                    assert PX.get(x, 0) == Fr(1, 2) * p ** F * (1 - p) ** (n - 1 - F)
                for (y, x), v in PYX.items():
                    j = sum(a != b for a, b in zip(x, y))
                    assert v == QY[y] * (1 - d) ** (n - j) * d ** j
                # (b) N_H ~ Bin(n,p)
                dist = {}
                for h, v in PH.items():
                    N = sum(h[i] != h[i + 1] for i in range(n))
                    dist[N] = dist.get(N, 0) + v
                for N, v in dist.items():
                    assert v == math.comb(n, N) * p ** N * (1 - p) ** (n - N)
                # (c) conditional independence and fairness on hidden flips
                for (h, x), zd in PHX.items():
                    tot = sum(zd.values())
                    marg = [sum(v for z, v in zd.items() if z[i] == 1) / tot for i in range(n)]
                    for z, v in zd.items():
                        pr = Fr(1)
                        for i in range(n):
                            pr *= marg[i] if z[i] else 1 - marg[i]
                        assert v / tot == pr
                    for i in range(n):
                        if h[i] != h[i + 1]:
                            assert marg[i] == d
                # lag-j correlation of Y
                for j in range(1, n):
                    c = sum(v * y[0] * y[j] for y, v in QY.items())
                    assert c == rho ** j / (1 - 2 * d) ** 2
            # (d) modified flip law
            for dp in (Fr(1, 7), Fr(5, 6)):
                n = 5
                J = lemma1(r, d, n, dprime=dp)
                HX = {}
                for (h, y, z), v in J.items():
                    x = tuple(yi * (-1) ** zi for yi, zi in zip(y, z))
                    HX.setdefault(h, {})
                    HX[h][x] = HX[h].get(x, 0) + v
                for h, xd in HX.items():
                    tot = sum(xd.values())
                    marg = [sum(v for x, v in xd.items() if x[i] == 1) / tot for i in range(n)]
                    for i in range(n):
                        assert min(marg[i], 1 - marg[i]) >= min(dp, 1 - dp)
                    for x, v in xd.items():
                        pr = Fr(1)
                        for i in range(n):
                            pr *= marg[i] if x[i] == 1 else 1 - marg[i]
                        assert v / tot == pr
        print(f"part 1: r = {r}: p = {p}, D_c = {Dc}: Lemma 1 (a)-(d), correlations, threshold OK (n <= 6)")


def part2():
    s = 10 ** 30
    lo = isqrt(2 * s * s)          # floor(sqrt(2) * s)
    hi = lo + 1
    Dlo = Fr(3 * s - 2 * hi, 6 * s)
    Dhi = Fr(3 * s - 2 * lo, 6 * s)
    assert Fr(285, 10 ** 4) < Dlo and Dhi < Fr(2865, 10 ** 5)   # rounds to 0.0286
    # cross-check the first closed form: D_c = (1 - sqrt(1 - (p/(1-p))^2))/2 with p = 1/4
    lo2 = isqrt(8 * s * s // 9)
    assert Fr(s - (lo2 + 1), 2 * s) <= Dhi and Fr(s - lo2, 2 * s) >= Dlo
    print(f"part 2: D_c(1/4) in [{float(Dlo):.12f}, {float(Dhi):.12f}]; printed 0.0286 OK")


def part3():
    rng = random.Random(7)
    worst_a = 0.0
    for _ in range(3000):
        m = rng.randint(1, 80)
        eta = rng.uniform(0.01, 0.5)
        qs = [rng.uniform(eta, 1 - eta) for _ in range(m)]
        pmf = np.zeros(m + 1)
        pmf[0] = 1.0
        for k, q in enumerate(qs, 1):
            pmf[1:k + 1] = pmf[1:k + 1] * (1 - q) + pmf[0:k] * q
            pmf[0] *= 1 - q
        worst_a = max(worst_a, pmf.max() / (0.5 * math.sqrt(math.pi / (eta * m))))
    assert worst_a < 1
    worst_b = -1e9
    for N in range(2, 401):
        for d in (1e-3, 0.01, 0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 0.9, 0.99, 0.999):
            for j in range(1, N):
                la = (math.lgamma(N + 1) - math.lgamma(j + 1) - math.lgamma(N - j + 1)
                      + j * math.log(d) + (N - j) * math.log1p(-d))
                lb = -1 / 6 - 0.5 * math.log(math.pi * N / 2) - (j - N * d) ** 2 / (N * d * (1 - d))
                worst_b = max(worst_b, lb - la)
    assert worst_b < -1e-9
    print(f"part 3: Lemma 2(a) max atom/bound = {worst_a:.4f} < 1; "
          f"Lemma 2(b) max log(bound/atom) = {worst_b:.4f} < 0 (float spot check)")


def part4():
    P, EPS, SEED = 0.25, 0.1, 99991
    rho = 1 - 2 * P
    r = math.sqrt(rho)
    DC = (1 - r) ** 2 / (2 * (1 + rho))
    h = lambda q: -q * math.log(q) - (1 - q) * math.log(1 - q)
    V = P * (1 - P) * math.log((1 - P) / P) ** 2
    QINV = NormalDist().inv_cdf(1 - EPS)
    rng = np.random.default_rng(SEED)
    for D, n in ((0.02, 100), (DC, 100), (0.02, 400)):
        d, k, NS = D, int(math.floor(n * D)), 8000
        Ap, Am = (np.array([[A(y, d, r)[(a, b)] for b in S] for a in S]) for y in S)
        x0 = rng.choice([1, -1], NS)
        fl = rng.random((NS, n - 1)) < P
        x = np.empty((NS, n), int)
        x[:, 0] = x0
        for i in range(1, n):
            x[:, i] = np.where(fl[:, i - 1], -x[:, i - 1], x[:, i - 1])
        # alpha[s, state, m] = Q(Y_1^i = y_1^i with m mismatches to x, H_i = state), truncated at m <= k
        al = np.zeros((NS, 2, k + 1))
        al[:, :, 0] = 0.5
        logZ = np.zeros(NS)
        for i in range(n):
            plus = (x[:, i] == 1)[:, None, None]
            Mmatch = np.where(plus, Ap[None], Am[None])     # y_i = x_i
            Mmis = np.where(plus, Am[None], Ap[None])       # y_i = -x_i
            new = np.einsum('nhm,nhk->nkm', al, Mmatch)
            new[:, :, 1:] += np.einsum('nhm,nhk->nkm', al[:, :, :-1], Mmis)
            s = new.sum(axis=(1, 2))
            al = new / s[:, None, None]
            logZ += np.log(s)
        lQB = np.log(al.sum(axis=(1, 2))) + logZ          # log Q(B_k(x))
        lo, hi = 0.0, 5000.0
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            fail = np.exp(-np.exp(np.minimum(mid + lQB, 700))).mean()
            lo, hi = (mid, hi) if fail > EPS else (lo, mid)
        lwk = (n - k) * math.log(1 - D) + k * math.log(D)
        resid = 0.5 * (lo + hi) - (n * h(P) + lwk + math.sqrt(n * V) * QINV + 0.5 * math.log(n))
        print(f"part 4 (simulation): D = {D:.4f}, n = {n}: residual = {resid:.3f} (8000 words, seed {SEED})")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    print("all referee checks passed")
