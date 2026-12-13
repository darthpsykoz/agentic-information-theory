#!/usr/bin/env python3
"""Referee checks for the Gilbert-Elliott transcendence attempts (2026-12-12).

Run:  python3 referee_transcendence_check.py        (numpy only; ~20 s)

Parameter order everywhere: u = (b, g, pG, pB), with
P = [[1-b, b], [g, 1-g]] (state order G, B) and E_t ~ Bern(pG) / Bern(pB).

Checks
 1. Exact (Fraction) check of the renewal-face parametrisation R(z) of
    2026-12-12-codex-new-r1-d.md: R(1), trace/determinant of M, and
    w_n = e_B^T M^n P e_B (1-d) == A lam^n (1 + z q^n) for n <= 60 at
    z = 1, 11/10, 9/10; sum n w_n and r = 1/(1 + sum n w_n) = b(1-d)/(b+g).
 2. Same for the two-parameter face surface sigma(lam, z) (q = mu/lam = 2/3
    fixed) used in the referee strengthening: exact check of
    w_n == alpha (lam^n + z (q lam)^n) at several rational points, and that
    sigma(lam, z) lies in {0<b,g<1, pG=0, 0<pB<1/2}.
 3. Floating point: renewal entropy rate -r sum w ln w vs the Mushkin-Bar-David
    sandwich H(E_n|E^{n-1},S_1) <= Hbar <= H(E_n|E^{n-1}) by brute-force
    enumeration of all 2^n noise words (n = 20) at the face point R(1).
 4. Interior continuity: sandwich at (b,g,pG,pB) = R(1) + (0,0,pG,0) for
    pG = 1e-2, 1e-3, 1e-4, compared with the face value.
 5. Face formula decomposition: -r sum w ln w == -r[ln A + ln(lam) A(12+2z)
    + A F(z)], and the q-difference identity L(z) - L(qz)/3 = 1/(1+z) for
    L = F''; F'' compared with a finite difference of F.
 6. Psi(c, z) = sum_n c^n/(1+z q^n) vs its z-expansion sum_k (-z)^k/(1-c q^k).
 7. Exact finite certificate (mod a prime, hence over Q) that Psi(c, z) at
    q = 2/3 satisfies no polynomial PDE P(c, z, partials of order <= 2) = 0
    with total degree <= 2 in the partials and degree <= 2 in (c, z):
    the coefficient matrix of all such monomials, truncated at total
    Taylor degree T = 34 at (0, 0), has full column rank. This is a sanity
    check of the referee's Claim 3 on a finite window, not a proof of it.
"""
from fractions import Fraction as Fr
import math
import numpy as np


# ---------------------------------------------------------------- helpers
def matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def face_point_from_lam_mu_h(lam, mu, h):
    """(x, y, d) with x = 1-b, y = 1-g, d = 1-pB from eigenvalues lam, mu and h = w_0."""
    tau, delta = lam + mu, lam * mu
    d = delta / (tau - 1 + h)
    y = h / (1 - d)
    x = tau - d * y
    return x, y, d


def check_w(x, y, d, coeffs, nmax=60):
    """Exact check w_n = sum_k c_k e_k^n for n <= nmax; returns sum w_n, sum n w_n (partial)."""
    P = [[x, 1 - x], [1 - y, y]]
    M = [[P[0][0] * 1, P[0][1] * d], [P[1][0] * 1, P[1][1] * d]]
    Mn = [[Fr(1), Fr(0)], [Fr(0), Fr(1)]]
    for n in range(nmax + 1):
        # e_B^T M^n P e_B (1-d)
        row = Mn[1]
        wn = (row[0] * P[0][1] + row[1] * P[1][1]) * (1 - d)
        pred = sum(c * e ** n for c, e in coeffs)
        assert wn == pred, (n, wn, pred)
        Mn = matmul(Mn, M)
    return True


# ---------------------------------------------------------------- check 1
def check1():
    lam, mu = Fr(3, 4), Fr(1, 2)
    q = mu / lam
    for z in (Fr(1), Fr(11, 10), Fr(9, 10)):
        A = 1 / (4 + 2 * z)
        h = A * (1 + z)
        d = Fr(3, 8) / (h + Fr(1, 4))
        y = h / (1 - d)
        x = Fr(5, 4) - d * y
        b, g, pB = 1 - x, 1 - y, 1 - d
        if z == 1:
            assert (b, g, pB) == (Fr(7, 20), Fr(1, 15), Fr(5, 14)), (b, g, pB)
        assert 0 < b < 1 and 0 < g < 1 and 0 < pB < Fr(1, 2)
        M_tr = x + y * d
        M_det = d * (x + y - 1)
        assert M_tr == Fr(5, 4) and M_det == Fr(3, 8)
        check_w(x, y, d, [(A, lam), (A * z, mu)])
        sum_nw = A * (lam / (1 - lam) ** 2 + z * mu / (1 - mu) ** 2)
        assert sum_nw == A * (12 + 2 * z)
        r = b * (1 - d) / (b + g)
        assert r == 1 / (1 + sum_nw), (r, 1 / (1 + sum_nw))
        print(f"  z={z}: R(z)=(b,g,pG,pB)=({b},0+{g},0,{pB}) -> w_n exact ok (n<=60), r={r}")
    print("check 1 PASS")


# ---------------------------------------------------------------- check 2
def sigma(lam, z, q=Fr(2, 3)):
    mu = q * lam
    alpha = 1 / (1 / (1 - lam) + z / (1 - mu))
    h = alpha * (1 + z)
    x, y, d = face_point_from_lam_mu_h(lam, mu, h)
    return x, y, d, alpha, mu


def check2():
    q = Fr(2, 3)
    for lam in (Fr(3, 4), Fr(7, 10), Fr(4, 5), Fr(73, 100)):
        for z in (Fr(1), Fr(6, 5), Fr(4, 5)):
            x, y, d, alpha, mu = sigma(lam, z, q)
            b, g, pB = 1 - x, 1 - y, 1 - d
            assert 0 < b < 1 and 0 < g < 1 and 0 < pB < Fr(1, 2), (lam, z, b, g, pB)
            check_w(x, y, d, [(alpha, lam), (alpha * z, mu)], nmax=40)
            r = b * (1 - d) / (b + g)
            sum_nw = alpha * (lam / (1 - lam) ** 2 + z * mu / (1 - mu) ** 2)
            assert r == 1 / (1 + sum_nw)
            print(f"  lam={lam}, z={z}: (b,g,pB)=({float(b):.4f},{float(g):.4f},{float(pB):.4f}) ok")
    print("check 2 PASS")


# ---------------------------------------------------------------- check 3/4
def sandwich(b, g, pG, pB, n):
    """Return (lower, upper) = (H(E_n|E^{n-1},S_1), H(E_n|E^{n-1})) in nats."""
    P = np.array([[1 - b, b], [g, 1 - g]])
    pi = np.array([g, b]) / (b + g)
    emit = np.array([[1 - pG, pG], [1 - pB, pB]])  # emit[s, e]

    def block_entropy(init):
        # joint array J[word, s_t]; start with S_1 distribution init
        J = (init[None, :] * emit.T)  # shape (2 words, 2 states): word = e_1
        Hs = []
        for t in range(1, n + 1):
            p = J.sum(axis=1)
            p = p[p > 0]
            Hs.append(-np.sum(p * np.log(p)))
            if t == n:
                break
            Jn = J @ P  # predicted next state
            J = np.concatenate([Jn * emit[:, 0][None, :], Jn * emit[:, 1][None, :]], axis=0)
        return Hs

    Hup = block_entropy(pi)
    upper = Hup[-1] - Hup[-2]
    lows = []
    for s in (0, 1):
        init = np.zeros(2); init[s] = 1.0
        Hc = block_entropy(init)
        lows.append(pi[s] * (Hc[-1] - Hc[-2]))
    return sum(lows), upper


def renewal_rate(b, g, pB, lam, mu, alpha, z, terms=4000):
    d = 1 - pB
    r = b * (1 - d) / (b + g)
    n = np.arange(terms)
    w = alpha * (lam ** n + z * mu ** n)
    w = w[w > 0]
    return -r * np.sum(w * np.log(w)), r


def check3_4():
    lam, mu, z = 0.75, 0.5, 1.0
    b, g, pB = 7 / 20, 1 / 15, 5 / 14
    face, r = renewal_rate(b, g, pB, lam, mu, 1 / 6, z)
    lo, up = sandwich(b, g, 0.0, pB, 20)
    print(f"  face R(1): renewal Hbar = {face:.15f} nats; sandwich n=20: [{lo:.15f}, {up:.15f}]")
    assert lo - 1e-12 <= face <= up + 1e-12
    print(f"  capacity C(R(1)) = 1 - Hbar/ln2 = {1 - face / math.log(2):.12f} bits")
    for pG in (1e-2, 1e-3, 1e-4):
        lo, up = sandwich(b, g, pG, pB, 20)
        print(f"  pG={pG:g}: sandwich [{lo:.12f}, {up:.12f}], mid - face = {(lo + up) / 2 - face:+.3e}")
    print("check 3/4 PASS")


# ---------------------------------------------------------------- check 5/6
def check5_6():
    lam, q = 0.75, 2 / 3
    mu = lam * q

    def F(z, terms=3000):
        n = np.arange(terms)
        v = 1 + z * q ** n
        return np.sum(lam ** n * v * np.log(v))

    def L(z, terms=3000):
        n = np.arange(terms)
        return np.sum((1 / 3) ** n / (1 + z * q ** n))

    for z in (0.9, 1.0, 1.1):
        A = 1 / (4 + 2 * z)
        n = np.arange(600)
        w = A * (lam ** n + z * mu ** n)
        r = 1 / (1 + A * (12 + 2 * z))
        lhs = -r * np.sum(w * np.log(w))
        rhs = -r * (math.log(A) + math.log(lam) * A * (12 + 2 * z) + A * F(z, 600))
        assert abs(lhs - rhs) < 1e-13, (lhs, rhs)
        qd = L(z) - L(q * z) / 3 - 1 / (1 + z)
        hstep = 1e-3
        fd = (F(z + hstep) - 2 * F(z) + F(z - hstep)) / hstep ** 2
        print(f"  z={z}: decomposition err {abs(lhs - rhs):.1e}, q-difference residual {qd:.1e}, "
              f"F''(fd)-L = {fd - L(z):.1e}")
        assert abs(qd) < 1e-13 and abs(fd - L(z)) < 1e-5
    # Psi expansion
    for c, z in ((1 / 3, 0.5), (0.2, -0.4), (0.5, 0.7)):
        n = np.arange(4000)
        direct = np.sum(c ** n / (1 + z * q ** n))
        k = np.arange(4000)
        series = np.sum((-z) ** k / (1 - c * q ** k))
        print(f"  Psi(c={c}, z={z}): direct {direct:.15f}, z-series {series:.15f}")
        assert abs(direct - series) < 1e-12
    print("check 5/6 PASS")


# ---------------------------------------------------------------- check 7
PR = 1000003


def check7(T=34, order=2, deg=2, cdeg=2, control=False):
    """control=True replaces Psi by 1/((1-c)(1-z)); the rank must then drop."""
    from itertools import combinations_with_replacement
    q = 2 * pow(3, PR - 2, PR) % PR
    # Psi = sum_{n,k} c^n (-z)^k q^{nk}; array S[n, k] (truncated, total degree < T)
    S = np.zeros((T, T), dtype=np.int64)
    for n in range(T):
        for k in range(T - n):
            S[n, k] = 1 if control else ((-1) ** k * pow(q, n * k, PR)) % PR
    def dc(A):
        B = np.zeros_like(A); B[:-1, :] = (A[1:, :] * np.arange(1, T)[:, None]) % PR; return B
    def dz(A):
        B = np.zeros_like(A); B[:, :-1] = (A[:, 1:] * np.arange(1, T)[None, :]) % PR; return B
    def mul(A, B):
        C = np.zeros_like(A)
        for i in range(T):
            for j in range(T - i):
                if A[i, j]:
                    C[i:, j:] = (C[i:, j:] + A[i, j] * B[:T - i, :T - j]) % PR
        return C
    derivs = []
    for i in range(order + 1):
        for j in range(order + 1 - i):
            A = S.copy()
            for _ in range(i): A = dc(A)
            for _ in range(j): A = dz(A)
            derivs.append(A)
    one = np.zeros((T, T), dtype=np.int64); one[0, 0] = 1
    monos = [one]
    for d in range(1, deg + 1):
        for combo in combinations_with_replacement(range(len(derivs)), d):
            A = one
            for idx in combo: A = mul(A, derivs[idx])
            monos.append(A)
    cols = []
    mask = np.add.outer(np.arange(T), np.arange(T)) < T - order  # reliable window
    for M in monos:
        for a in range(cdeg + 1):
            for b in range(cdeg + 1 - a):
                A = np.zeros_like(M); A[a:, b:] = M[:T - a, :T - b]
                cols.append(A[mask])
    Mat = np.array(cols, dtype=np.int64).T % PR
    # rank mod PR by Gaussian elimination
    Mat = Mat.copy(); rows, ncols = Mat.shape; r = 0
    for col in range(ncols):
        piv = next((i for i in range(r, rows) if Mat[i, col] % PR), None)
        if piv is None: continue
        Mat[[r, piv]] = Mat[[piv, r]]
        inv = pow(int(Mat[r, col]), PR - 2, PR)
        Mat[r] = (Mat[r] * inv) % PR
        f = Mat[:, col].copy(); f[r] = 0
        Mat = (Mat - np.outer(f, Mat[r]) % PR) % PR
        r += 1
    print(f"  {'CONTROL ' if control else ''}{ncols} unknowns (monomials x (c,z)-powers), {rows} equations, rank mod p = {r}")
    if control:
        assert r < ncols
        return
    assert r == ncols
    print("check 7 PASS")


if __name__ == "__main__":
    check1()
    check2()
    check3_4()
    check5_6()
    check7()
    check7(control=True)  # negative control: a rational function must fail
    print("ALL CHECKS PASS")
