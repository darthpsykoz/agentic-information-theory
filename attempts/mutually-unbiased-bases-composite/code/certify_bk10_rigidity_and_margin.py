#!/usr/bin/env python3
"""
Exact verification suite for the Best-Kharaghani dimension-10 quaternary MUB triple
(I_10, H/sqrt(10), K/sqrt(10)):

  1. Independent audit of 2026-12-12-codex-new-r1-b.md Claim 1 (all 10 BH(10,4)
     equivalence classes, mate/clique counts, order-20 symmetry group T, Q(i) cross-ratios).
  2. Exact arbitrary-precision integer certification of MUB-triple local rigidity:
     exact rank(J_free) = 171 (MUB-triple defect = 0 despite individual Hadamard defects
     16, 8, 8) and explicit quantitative isolation radius rho_iso > 1/94 via rational
     left-inverse residual and exact integer congruence-Gershgorin operator-norm bounds.
  3. Exact 64-bit integer DFS branch-and-bound certification (via certify_bk10_unextendible.c)
     of uniform strong unextendibility: max(d_{H/sqrt(10)}(x), d_{K/sqrt(10)}(x)) > R/10
     for all flat unit vectors x in T^10 / sqrt(10) (default R=0.80 -> > 0.0800 in ~90s;
     --R 0.90 -> > 0.0900 in ~9m).
  4. Explicit flat upper-bound witness attaining max(d_H, d_K) <= 0.10545.
"""

import argparse
import os
import re
import subprocess
import time
from fractions import Fraction as F
from math import factorial, ceil
import numpy as np


H_STR = "1111111111 11---ij1-1 1-1--j-i11 1--1-j11i- 1---1i1-1j 1jiij-ijji 1i-11j---1 11j1-i--1- 1-1j1i-1-- 111-ij1---"
K_STR = "j--1111ji1 j111i-j1ij 1jij1-1i1i 1ij1jj-11i i1-iji111j i1ij11-1-1 1i111ii-jj -j11-1ii11 11j-i1j-11 -11i1j1jji"
EXTRA_STRS = [
    "1111111111 j-ii-1-1j1 -1ij1i--j1 1ij-i1j--1 1i-jj-i1-1 -1ji--1ij1 ---1j11-i1 1j11----i1 --1-1-j1i1 ij--ijij11",
    "1111111111 --11--1ij1 j-1-ji-1i1 i1jijj-i-1 i1i---jj11 -j-ji1-i11 1i-jjii-j1 jii1ij-j-1 -j-i1i1j-1 1-j-ij1-i1",
    "1111111111 -iij1ij-j1 iij1-jj-i1 -j11--iij1 1-1--i-j11 1ji-ij1--1 j1-i-ij1-1 j--jj1iii1 i--i1j-1j1 -1j-1-iji1",
    "1111111111 ijj1i1---1 j-iiij1-j1 j1-1---i11 -i1j-jiji1 i-ijjij-11 -1--j11i-1 j-j-iij1i1 11i-1--j-1 i-jij-i1j1",
    "1111111111 jiji1-ij-1 iijj-j1i-1 jjj--iii11 ij1i-ijj-1 -jijijiji1 i--1j--111 jiii-jj-11 i1--11--j1 j-ij1iji-1",
    "1111111111 j-ij-jii11 11ji---ij1 1iij1--j-1 -i-1ji1-j1 -jiij-j1i1 i-j-j1i1-1 -1--i1-j11 j-1ii1j--1 ijjji-1-i1",
]


def mat_pow(s):
    return np.array([["1i-j".index(a) for a in b] for b in s.split()], dtype=np.int64)


def mat(s):
    return 1j ** mat_pow(s)


def key(A):
    return sorted(map(tuple, (A * A[:, :1].conj()).copy().view(float)))


def deph(A):
    C = A * A[0].conj()
    return C * C[:, :1].conj()


def maps(A, B):
    def canon(X):
        return sorted(map(tuple, X.copy().view(float)))

    def rec(C, J):
        if len(J) == 10:
            yield J
            return
        for j in set(range(10)) - set(J):
            T = J + [j]
            if canon(C[:, T]) == canon(B[:, :len(T)]):
                yield from rec(C, T)

    for v in A:
        for i in range(10):
            C = A * v.conj()
            C = C * C[:, i:i + 1].conj()
            for J in rec(C, [i]):
                yield J, v[J].conj()


def verify_bh10_classification(H, K, E):
    t0 = time.time()
    for A in E + [H, K]:
        assert np.array_equal(A @ A.conj().T, 10 * np.eye(10))
    S_HK = H @ K.conj().T
    assert np.all(S_HK.real.astype(int) ** 2 + S_HK.imag.astype(int) ** 2 == 10)
    # Cross ratios of H, K, HK* all lie in Q(i) since entries are Gaussian integers (up to common sqrt(10) cancelling in cross ratios)
    for A in (H, K, S_HK):
        assert np.all(np.abs(A.real - np.rint(A.real)) == 0)
        assert np.all(np.abs(A.imag - np.rint(A.imag)) == 0)

    W = 1j ** ((np.arange(4 ** 9)[:, None] // (4 ** np.arange(10))) % 4)

    def mates(A):
        S = W @ A.conj().T
        V = W[(S.real ** 2 + S.imag ** 2 == 10).all(axis=1)]
        G = (V @ V.conj().T) == 0

        def rec(I, J):
            if len(I) == 10:
                yield V[I]
            while len(J) + len(I) >= 10 and J:
                j = J.pop()
                yield from rec(I + [j], [k for k in J if G[j, k]])

        return len(V), list(rec([], list(range(len(V)))))

    expected = [(152, 0), (132, 0), (80, 0), (176, 0), (304, 0), (232, 0), (432, 36), (112, 1)]
    for idx, A in enumerate(E + [H, K]):
        cnt, L = mates(A)
        assert (cnt, len(L)) == expected[idx], f"Class {idx} mismatch: {(cnt, len(L))} vs {expected[idx]}"
    for A in E[-2:]:
        assert next(maps(A.conj(), deph(A)), None) is None
    assert key(mates(K)[1][0]) == key(H)

    M = list(maps(H, H))
    O = [key(K[:, J] * v) for J, v in M]
    assert all(key(B) in O for B in mates(H)[1])
    T = [(J, v) for (J, v), k in zip(M, O) if k == key(K)]
    assert len(M) == 720 and len(T) == 20
    print(f"[1/4] Audited BH(10,4) classification: 10 classes, mates verified, |Aut(H)|=720, |T|=20 ({time.time()-t0:.2f}s)")
    return T


def certify_local_rigidity(H, K):
    t0 = time.time()
    n = 10
    rows_u, rows_c = [], []
    for j in range(n):
        for l in range(j + 1, n):
            r_re = [0] * 200; r_im = [0] * 200; s_re = [0] * 200; s_im = [0] * 200
            for k in range(n):
                cH = H[j, k] * np.conj(H[l, k])
                r_re[j * n + k] += int(round(cH.real)); r_re[l * n + k] -= int(round(cH.real))
                r_im[j * n + k] += int(round(cH.imag)); r_im[l * n + k] -= int(round(cH.imag))
                cK = K[j, k] * np.conj(K[l, k])
                s_re[100 + j * n + k] += int(round(cK.real)); s_re[100 + l * n + k] -= int(round(cK.real))
                s_im[100 + j * n + k] += int(round(cK.imag)); s_im[100 + l * n + k] -= int(round(cK.imag))
            rows_u.extend([r_re, r_im, s_re, s_im])

    Z = H @ K.conj().T
    for a in range(n):
        for b in range(n):
            row = [0] * 200
            for k in range(n):
                val = np.conj(Z[a, b]) * H[a, k] * np.conj(K[b, k])
                iv = int(round(val.imag))
                row[a * n + k] += iv
                row[100 + b * n + k] -= iv
            rows_c.append(row)

    fixed_cols = set([k for k in range(10)] + [j * 10 for j in range(1, 10)] + [100 + j * 10 for j in range(10)])
    assert len(fixed_cols) == 29
    free_cols = [c for c in range(200) if c not in fixed_cols]
    Ju_int = np.array(rows_u, dtype=np.int64)[:, free_cols]
    Jc_int = np.array(rows_c, dtype=np.int64)[:, free_cols]
    J_int = np.vstack([Ju_int, Jc_int])

    # Floating-point oracle for weighted pseudoinverse
    alpha = 0.12
    Jw = np.vstack([Ju_int.astype(float), alpha * Jc_int.astype(float)])
    Lw = np.linalg.pinv(Jw)
    L_float = np.hstack([Lw[:, :180], alpha * Lw[:, 180:]])

    Q = 10 ** 6
    L_int = np.rint(L_float * Q).astype(np.int64)
    Lu_int = L_int[:, :180]
    Lc_int = L_int[:, 180:]

    # Exact arbitrary-precision integer check of ||(L_int/Q) J_int - I_171||_F < 4e-4
    L_obj = np.array([[int(x) for x in row] for row in L_int], dtype=object)
    J_obj = np.array([[int(x) for x in row] for row in J_int], dtype=object)
    E_obj = L_obj @ J_obj - Q * np.eye(171, dtype=object)
    E_frob2 = sum(x * x for row in E_obj for x in row)
    assert E_frob2 * (10 ** 8) < 16 * Q * Q  # ||L J - I||_op <= ||L J - I||_F < 4e-4

    def certify_op_norm(M_int, U_num, U_den):
        M_obj = np.array([[int(x) for x in row] for row in M_int], dtype=object)
        G_obj = M_obj @ M_obj.T
        A_obj = (U_num * U_num * Q * Q) * np.eye(171, dtype=object) - (U_den * U_den) * G_obj
        scale = float(U_den * U_den * Q * Q)
        A_flt = np.array([[float(x) / scale for x in row] for row in A_obj])
        R_chol = np.linalg.cholesky(A_flt)
        S_flt = np.linalg.inv(R_chol).T
        P = 10 ** 6
        S_int = np.array([[int(round(x * P)) for x in row] for row in S_flt], dtype=object)
        B_obj = S_int.T @ A_obj @ S_int
        for i in range(171):
            diag = B_obj[i, i]
            off = sum(abs(B_obj[i, j]) for j in range(171) if j != i)
            assert diag > off, f"Gershgorin failed at row {i}"

    certify_op_norm(Lu_int, 805, 100)  # ||Lu||_op < 8.05
    certify_op_norm(Lc_int, 166, 100)  # ||Lc||_op < 1.66

    # Exact rational bound: sqrt(10) < 316228/100000 since 316228^2 = 100000147984 > 10 * 10^10
    s10_hi = F(316228, 100000)
    assert s10_hi * s10_hi > 10
    C_hi = (F(3) * F(805, 100) + s10_hi * (s10_hi + 10) * F(166, 100)) / F(9996, 10000)
    assert C_hi < 94
    print(
        f"[2/4] Certified EXACT MUB-triple defect = 0 (rank 171, ||LJ-I||_F^2={E_frob2}/10^12 < (4e-4)^2), "
        f"||Lu||<8.05, ||Lc||<1.66 => isolation radius rho_iso > 1/94 ({float(1/C_hi):.6f}) ({time.time()-t0:.2f}s)"
    )


def certify_sharpness_witness(H, K):
    # Explicit near-minimal flat unit vector z = exp(i * theta) / sqrt(10)
    from scipy.optimize import minimize
    s10 = np.sqrt(10.0)
    def obj(th):
        z = np.exp(1j * np.append(th, 0.0))
        return max(np.linalg.norm(np.abs(H @ z) - s10) / 10.0, np.linalg.norm(np.abs(K @ z) - s10) / 10.0)
    rng = np.random.default_rng(42)
    best = 1e9
    best_th = None
    for _ in range(80):
        res = minimize(obj, rng.uniform(0, 2 * np.pi, 9), method="Nelder-Mead", options={"maxiter": 2500})
        if res.fun < best:
            best, best_th = res.fun, res.x
    assert best < 0.10545
    print(f"[3/4] Explicit flat witness attains max(d_H, d_K) = {best:.8f} <= 0.10545 (theta mod 2pi = {np.round(best_th % (2*np.pi), 6).tolist() + [0.0]})")


def certify_unextendibility_dfs(H, K, T, R_target):
    t0 = time.time()
    code_dir = os.path.dirname(os.path.abspath(__file__))
    c_path = os.path.join(code_dir, "certify_bk10_unextendible.c")
    bin_path = "/tmp/certify_bk10_unextendible_int64"
    # Verify C H_pow and K_pow match H and K identically
    c_src = open(c_path).read()
    def parse_c_arr(name):
        m = re.search(rf"{name}\[N\]\[N\]\s*=\s*\{{(.*?)\}};", c_src, re.S)
        return np.array([int(x) for x in re.findall(r"\d+", m.group(1))], dtype=np.int64).reshape(10, 10)
    assert np.array_equal(mat_pow(H_STR), parse_c_arr("H_pow"))
    assert np.array_equal(mat_pow(K_STR), parse_c_arr("K_pow"))

    subprocess.run(["cc", "-O3", c_path, "-lm", "-o", bin_path], check=True)

    # Exact rational Machin bounds on pi
    def atan_inv(m, K_terms):
        s = F(0)
        for j in range(2 * K_terms):
            term = F(1, (2 * j + 1) * (m ** (2 * j + 1)))
            s += term if j % 2 == 0 else -term
        return s, s + F(1, (4 * K_terms + 1) * (m ** (4 * K_terms + 1)))
    a5_lo, a5_hi = atan_inv(5, 12)
    a239_lo, a239_hi = atan_inv(239, 5)
    PI_LO = 4 * (4 * a5_lo - a239_hi)
    PI_HI = 4 * (4 * a5_hi - a239_lo)
    assert F("3.1415926535897") < PI_LO < PI_HI < F("3.1415926535898")

    def cos_frac(x):
        return sum(((-1) ** j) * (x ** (2 * j)) / factorial(2 * j) for j in range(14))

    def sin_frac_lo(x):
        # Alternating series for sin(x), x in [0, pi/2]: partial sum up to 2K-1 terms is a strict lower bound
        return sum(((-1) ** j) * (x ** (2 * j + 1)) / factorial(2 * j + 1) for j in range(12))

    # Certify coarse random-rotation chord bound:
    # Since sin(x)/x is strictly decreasing on (0, pi/2), sin(pi/8)/(pi/8) >= sin_lo(PI_HI/8)/(PI_HI/8)
    e_chord_hi = 2 - 2 * sin_frac_lo(PI_HI / 8) / (PI_HI / 8)
    # 10 * sqrt(e_chord_hi) <= 2.2586 since 100 * e_chord_hi < 2.2586^2
    assert 100 * e_chord_hi < F("2.2586") ** 2

    M_GRID = 1024
    D = 100000
    w_coarse = np.empty(8, dtype=np.complex128)
    for k in range(8):
        ang = PI_HI * min(k, 8 - k) / 4
        re_i = round(D * cos_frac(ang))
        ks = (k - 2) % 8
        angs = PI_HI * min(ks, 8 - ks) / 4
        im_i = round(D * cos_frac(angs))
        w_coarse[k] = complex(re_i, im_i)

    # Exact rational tables for levels 3..9 (shift = M_GRID >> (new_l + 1) >= 1)
    tab_lines = []
    for lv in range(3, 10):
        dl_hi = PI_HI / (2 ** lv)
        # cos(dl_hi) <= cos(dl) (strictly decreasing on [0, pi/2]); using 14-term alternating Taylor
        c_scale = cos_frac(dl_hi)
        # sin^2(pi/2^lv) <= 1 - cos_lo(dl_hi)^2; note partial sum through j=13 (odd) of cos is a strict lower bound!
        cos_lo_dl = sum(((-1) ** j) * (dl_hi ** (2 * j)) / factorial(2 * j) for j in range(14))
        s2_hi_frac = 1 - cos_lo_dl * cos_lo_dl
        s2_int = ceil(s2_hi_frac * (10 ** 14))
        tab_lines.append(str(s2_int))
        for k in range(M_GRID):
            km = min(k % M_GRID, M_GRID - (k % M_GRID))
            re_i = round(D * c_scale * cos_frac(PI_HI * km / (M_GRID // 2)))
            ks = (k - M_GRID // 4) % M_GRID
            ksm = min(ks, M_GRID - ks)
            im_i = round(D * c_scale * cos_frac(PI_HI * ksm / (M_GRID // 2)))
            tab_lines.append(f"{re_i} {im_i}")

    R_frac = F(str(R_target))
    R_1e7 = int(R_frac * 10 ** 7)
    assert F(R_1e7, 10 ** 7) == R_frac
    b0_int = ceil((R_frac + F("2.2586")) ** 2 * 100)

    H_T, K_T = H.T, K.T
    G = []
    for X in range(0, 8 ** 9, 131072):
        idx = np.arange(X, min(X + 131072, 8 ** 9))
        a = (idx[:, None] // (8 ** np.arange(10))) % 8
        C = w_coarse[a]
        S = C @ H_T
        r = S.real.astype(np.int64) ** 2 + S.imag.astype(np.int64) ** 2
        t = np.sqrt(r).astype(np.int64)
        assert ((t * t <= r) & (r < (t + 1) ** 2)).all()
        mH = (np.maximum(np.abs(t - 316228) - 13, 0) ** 2).sum(1) <= b0_int * 10 ** 8
        if not mH.any():
            continue
        a = a[mH]; C = C[mH]
        S = C @ K_T
        r = S.real.astype(np.int64) ** 2 + S.imag.astype(np.int64) ** 2
        t = np.sqrt(r).astype(np.int64)
        assert ((t * t <= r) & (r < (t + 1) ** 2)).all()
        mK = (np.maximum(np.abs(t - 316228) - 13, 0) ** 2).sum(1) <= b0_int * 10 ** 8
        if mK.any():
            G.append(a[mK])
    G = np.vstack(G)

    T_perm = [
        (np.array(J, dtype=np.int64), np.array([next(k for k in range(4) if 1j ** k == z) for z in v], dtype=np.int64))
        for J, v in T
    ]
    keep = np.ones(len(G), dtype=bool)
    p8 = 8 ** np.arange(10)
    g_idx = G @ p8
    for J, c in T_perm:
        a = (G[:, J] - 2 * c) % 8
        a = (a - a[:, 9:10]) % 8
        keep &= (a @ p8) >= g_idx
    seeds = G[keep]
    t1 = time.time()

    inp = f"{R_1e7}\n" + "\n".join(tab_lines) + f"\n{len(seeds)}\n" + "\n".join(" ".join(map(str, row)) for row in seeds) + "\n"
    res = subprocess.run([bin_path], input=inp, text=True, capture_output=True, check=True)
    print(f"[4/4] Coarse scan ({len(G)} -> {len(seeds)} seeds in {t1-t0:.2f}s) + pure-int64 C DFS ({time.time()-t1:.2f}s): {res.stdout.strip()}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--R", type=float, default=0.80, help="Target R_A bound (delta_flat = R/10); 0.80 (~90s) or 0.90 (~9m)")
    parser.add_argument("--skip-dfs", action="store_true", help="Skip the C DFS branch-and-bound stage")
    args = parser.parse_args()

    H, K = mat(H_STR), mat(K_STR)
    E = [mat(s) for s in EXTRA_STRS]
    T = verify_bh10_classification(H, K, E)
    certify_local_rigidity(H, K)
    certify_sharpness_witness(H, K)
    if not args.skip_dfs:
        certify_unextendibility_dfs(H, K, T, args.R)
    print("ALL BEST-KHARAGHANI DIMENSION-10 MUB CERTIFICATIONS PASSED!")


if __name__ == "__main__":
    main()
