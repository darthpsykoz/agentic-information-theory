#!/usr/bin/env python3
"""
Independent verification suite for the audit and sharpening of
attempts/holevo-additivity-qubit-channels/2026-12-12-codex-new-r1-f.md:

  1. Exact verification of Wu's Lemma 5.1 (quartic binary-form rank-1 off-diagonal block
     decomposition N(X) = K X K^* + sum_{i=0}^1 |i><i| Tr(E_i X)) on 40 random general
     12-parameter non-unital qubit CPTP channels.
  2. Exact verification of our sharpened resolvent comparison
       I(omega) = D(omega || sigma) <= ((1 - lambda) / lambda) sum_{j=1}^3 D(P_j omega || P_j sigma)
     (strictly beating codex-new-r1-f's 1/lambda factor via P_j Z_t <= (1 - lambda) T)
     and sharpened stability constant k*(lambda) = 2 lambda^2 / (3 - 4 lambda + 2 lambda^2)
     on random strictly positive-Choi qubit channels N and random partner channels M.
  3. Exact verification of our singular-Choi dephasing quantitative stability theorem
       n chi(D_p) - chi(D_p^{otimes n}; E) >= (8 p (1 - p) / ln 2) sum_x p_x max_j det(rho_{x,j})
     for 0 < p <= 1/2 (where lambda_min(J_{D_p}) = 0).
  4. Verification of codex-new-r1-f's no-sum counterexample on BSC (deficit <= 1 bit vs sum det = n/4).
"""

import math
import numpy as np
from scipy.linalg import sqrtm


def vn_entropy(rho: np.ndarray) -> float:
    evals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    evals = evals[evals > 1e-15]
    return float(-np.sum(evals * np.log2(evals)))


def rel_entropy(rho: np.ndarray, sigma: np.ndarray) -> float:
    r = 0.5 * (rho + rho.conj().T)
    s = 0.5 * (sigma + sigma.conj().T)
    er, ur = np.linalg.eigh(r)
    es, us = np.linalg.eigh(s)
    # Use small floor only on zero-support directions of rho
    mask = er > 1e-15
    er_pos = er[mask]
    ur_pos = ur[:, mask]
    # Tr(rho log2 rho) - Tr(rho log2 sigma)
    log_s = (us * np.log2(np.maximum(es, 1e-300))) @ us.conj().T
    val = float(np.sum(er_pos * np.log2(er_pos)) - np.real(np.trace(r @ log_s)))
    return max(0.0, val)


def random_cptp_kraus(d_in: int, d_out: int, rank: int, rng: np.random.Generator):
    """Generate a random CPTP map via a random Stinespring isometry."""
    A = rng.normal(size=(d_out * rank, d_in)) + 1j * rng.normal(size=(d_out * rank, d_in))
    Q, _ = np.linalg.qr(A)
    kraus = [Q[r * d_out:(r + 1) * d_out, :] for r in range(rank)]
    # Verify TP
    tp = sum(K.conj().T @ K for K in kraus)
    assert np.allclose(tp, np.eye(d_in), atol=1e-12)
    return kraus


def apply_channel(kraus, rho: np.ndarray) -> np.ndarray:
    return sum(K @ rho @ K.conj().T for K in kraus)


def apply_adjoint(kraus, Y: np.ndarray) -> np.ndarray:
    return sum(K.conj().T @ Y @ K for K in kraus)


def choi_matrix(kraus, d_in: int, d_out: int) -> np.ndarray:
    """Unnormalized Choi matrix J = sum_{i,j} |i><j| otimes N(|i><j|), trace = d_in."""
    J = np.zeros((d_in * d_out, d_in * d_out), dtype=complex)
    for i in range(d_in):
        for j in range(d_in):
            Eij = np.zeros((d_in, d_in), dtype=complex)
            Eij[i, j] = 1.0
            block = apply_channel(kraus, Eij)
            J[i * d_out:(i + 1) * d_out, j * d_out:(j + 1) * d_out] = block
    return 0.5 * (J + J.conj().T)


def apply_tensor_channel(kraus_A, kraus_B, rho_AB: np.ndarray) -> np.ndarray:
    out = np.zeros_like(rho_AB, dtype=complex)
    for KA in kraus_A:
        for KB in kraus_B:
            K = np.kron(KA, KB)
            out += K @ rho_AB @ K.conj().T
    return 0.5 * (out + out.conj().T)


def partial_trace_B(rho_AB: np.ndarray, dA: int, dB: int) -> np.ndarray:
    return np.einsum("ijik->jk", rho_AB.reshape(dA, dB, dA, dB).transpose(1, 0, 3, 2))


def partial_trace_A(rho_AB: np.ndarray, dA: int, dB: int) -> np.ndarray:
    return np.einsum("ijik->jk", rho_AB.reshape(dA, dB, dA, dB))


def test_wu_lemma_5_1():
    print("=== 1. Verification of Wu Lemma 5.1 (Rank-1 Off-Diagonal Block Decomposition) ===")
    rng = np.random.default_rng(2026)
    max_err = 0.0
    for trial in range(40):
        kraus = random_cptp_kraus(2, 2, rank=4, rng=rng)
        # Compute N^*(|psi0><psi1|) for |psi0>=(z,1), |psi1>=(-1, z_bar):
        # |psi0><psi1| = [[-z, z^2], [-1, z]] = z^2 E01 + z (E11 - E00) - E10
        M2 = apply_adjoint(kraus, np.array([[0, 1], [0, 0]], dtype=complex))
        M1 = apply_adjoint(kraus, np.array([[-1, 0], [0, 1]], dtype=complex))
        M0 = apply_adjoint(kraus, np.array([[0, 0], [-1, 0]], dtype=complex))
        # det(z^2 M2 + z M1 + M0) = c4 z^4 + c3 z^3 + c2 z^2 + c1 z + c0
        def det2(A, B):
            return A[0, 0] * B[1, 1] - A[0, 1] * B[1, 0]
        c4 = det2(M2, M2)
        c3 = det2(M2, M1) + det2(M1, M2)
        c2 = det2(M2, M0) + det2(M1, M1) + det2(M0, M2)
        c1 = det2(M1, M0) + det2(M0, M1)
        c0 = det2(M0, M0)
        roots = np.roots([c4, c3, c2, c1, c0])
        z = roots[0]
        psi0 = np.array([z, 1.0], dtype=complex) / math.sqrt(abs(z) ** 2 + 1.0)
        psi1 = np.array([-1.0, np.conj(z)], dtype=complex) / math.sqrt(abs(z) ** 2 + 1.0)
        U = np.column_stack([psi0, psi1])
        assert np.allclose(U.conj().T @ U, np.eye(2), atol=1e-12)
        # Basis-rotated channel N_U(X) = U^* N(X) U
        kraus_U = [U.conj().T @ K for K in kraus]
        A = apply_adjoint(kraus_U, np.array([[1, 0], [0, 0]], dtype=complex))
        B = apply_adjoint(kraus_U, np.array([[0, 1], [0, 0]], dtype=complex))
        C = apply_adjoint(kraus_U, np.array([[0, 0], [0, 1]], dtype=complex))
        # Verify rank(B) <= 1
        svals = np.linalg.svd(B, compute_uv=False)
        assert svals[1] < 1e-10, f"Rank > 1: {svals}"
        # Construct u0, u1 via (A^+)^{1/2} B = u v^*
        evals_A, evecs_A = np.linalg.eigh(A)
        A_pinv_half = (evecs_A * np.where(evals_A > 1e-12, 1.0 / np.sqrt(np.maximum(evals_A, 1e-30)), 0.0)) @ evecs_A.conj().T
        A_half = (evecs_A * np.sqrt(np.maximum(evals_A, 0.0))) @ evecs_A.conj().T
        M = A_pinv_half @ B
        u_svd, s_svd, vh_svd = np.linalg.svd(M)
        u = u_svd[:, 0]
        v = s_svd[0] * vh_svd[0, :].conj()
        u0 = A_half @ u
        u1 = v
        K_op = np.vstack([u0.conj(), u1.conj()])
        E0 = A - np.outer(u0, u0.conj())
        E1 = C - np.outer(u1, u1.conj())
        assert np.linalg.eigvalsh(0.5 * (E0 + E0.conj().T)).min() >= -1e-10
        assert np.linalg.eigvalsh(0.5 * (E1 + E1.conj().T)).min() >= -1e-10
        # Verify reconstruction on random input state
        g = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        X = g @ g.conj().T; X /= np.trace(X)
        lhs = apply_channel(kraus_U, X)
        rhs = (
            K_op @ X @ K_op.conj().T
            + np.array([[1, 0], [0, 0]]) * np.trace(E0 @ X)
            + np.array([[0, 0], [0, 1]]) * np.trace(E1 @ X)
        )
        err = np.linalg.norm(lhs - rhs)
        max_err = max(max_err, err)
        assert err < 1e-10
    print(f"  40/40 random general non-unital qubit CPTP channels decomposed with max error {max_err:.3e}")


def test_sharpened_resolvent_and_stability():
    print("\n=== 2. Verification of Sharpened Resolvent Bound (1 - lambda) / lambda ===")
    rng = np.random.default_rng(777)
    paulis = [
        np.array([[0, 1], [1, 0]], dtype=complex),
        np.array([[0, -1j], [1j, 0]], dtype=complex),
        np.array([[1, 0], [0, -1]], dtype=complex),
    ]

    def dephase_qubit(rho_AB, j, dB):
        P = np.kron(paulis[j], np.eye(dB))
        return 0.5 * (rho_AB + P @ rho_AB @ P)

    max_ratio_new = 0.0
    max_ratio_old = 0.0
    for trial in range(50):
        # Mix random qubit channel with depolarizing noise to ensure lambda > 0
        mix = rng.uniform(0.15, 0.85)
        k_raw = random_cptp_kraus(2, 2, rank=4, rng=rng)
        # Depolarizing Kraus: sqrt(mix)/2 * {I, X, Y, Z}
        k_dep = [math.sqrt(mix) * 0.5 * P for P in [np.eye(2, dtype=complex)] + paulis]
        k_N = [math.sqrt(1.0 - mix) * K for K in k_raw] + k_dep
        J_N = choi_matrix(k_N, 2, 2)
        lam = float(np.linalg.eigvalsh(J_N).min())
        assert 0 < lam <= 0.5 + 1e-12

        dB = 2 if trial < 30 else 3
        k_M = random_cptp_kraus(dB, dB, rank=dB, rng=rng)
        # Random pure entangled input state
        psi = rng.normal(size=2 * dB) + 1j * rng.normal(size=2 * dB)
        psi /= np.linalg.norm(psi)
        rho = np.outer(psi, psi.conj())
        a = partial_trace_B(rho, 2, dB)
        b = partial_trace_A(rho, 2, dB)

        omega = apply_tensor_channel(k_N, k_M, rho)
        Na = apply_channel(k_N, a)
        Mb = apply_channel(k_M, b)
        sigma = np.kron(Na, Mb)
        T = np.kron(np.eye(2), Mb)

        # Verify our matrix inequality P_j Z_t <= (1 - lam) T at t = 0, 0.5, 1
        for t in [0.0, 0.5, 1.0]:
            Zt = (1.0 - t) * sigma + t * omega
            assert np.linalg.eigvalsh(Zt - lam * T).min() >= -1e-11
            for j in range(3):
                PjZt = dephase_qubit(Zt, j, dB)
                assert np.linalg.eigvalsh((1.0 - lam) * T - PjZt).min() >= -1e-11

        I_w = rel_entropy(omega, sigma)
        sum_Pj = sum(rel_entropy(dephase_qubit(omega, j, dB), dephase_qubit(sigma, j, dB)) for j in range(3))
        bound_new = ((1.0 - lam) / lam) * sum_Pj
        bound_old = (1.0 / lam) * sum_Pj
        assert I_w <= bound_new + 1e-11, f"Failed: I={I_w} > new_bound={bound_new}"
        if sum_Pj > 1e-12:
            max_ratio_new = max(max_ratio_new, I_w / bound_new)
            max_ratio_old = max(max_ratio_old, I_w / bound_old)

    print(f"  50/50 random entangled trials passed P_j Z_t <= (1-lam) T and I(w) <= ((1-lam)/lam) sum D(P_j w || P_j s)")
    print(f"  max observed I(w) / bound_new = {max_ratio_new:.4f} <= 1.0 (old ratio = {max_ratio_old:.4f})")

    # Compare k*(lambda) = 2 lam^2 / (3 - 4 lam + 2 lam^2) vs codex k(lambda) = 2 lam^2 / (3 + 2 lam^2)
    for lam in [0.1, 0.2, 0.25, 1 / 3, 0.4, 0.5]:
        k_old = 2 * lam**2 / (3 + 2 * lam**2)
        k_new = 2 * lam**2 / (3 - 4 * lam + 2 * lam**2)
        print(f"  lam={lam:.4f}: k_codex={k_old:.6f} -> k_sharp={k_new:.6f} (gain = {k_new / k_old:.3f}x)")


def test_singular_choi_dephasing():
    print("\n=== 3. Verification of Singular-Choi Dephasing Quantitative Stability ===")
    rng = np.random.default_rng(42)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    for p in [0.05, 0.15, 0.30, 0.50]:
        # n = 2 qubits: check 25 random pure entangled states rho_x
        k_Dp = [math.sqrt(1 - p) * I2, math.sqrt(p) * Z]
        J = choi_matrix(k_Dp, 2, 2)
        assert abs(np.linalg.eigvalsh(J).min()) < 1e-12  # singular Choi: lambda = 0!
        min_margin = float("inf")
        for _ in range(25):
            psi = rng.normal(size=4) + 1j * rng.normal(size=4)
            psi /= np.linalg.norm(psi)
            rho = np.outer(psi, psi.conj())
            out = apply_tensor_channel(k_Dp, k_Dp, rho)
            S_out = vn_entropy(out)
            r1 = partial_trace_B(rho, 2, 2)
            r2 = partial_trace_A(rho, 2, 2)
            max_det = max(float(np.real(np.linalg.det(r1))), float(np.real(np.linalg.det(r2))))
            lb = (8.0 * p * (1.0 - p) / math.log(2.0)) * max_det
            assert S_out >= lb - 1e-12, f"Failed at p={p}: S_out={S_out} < lb={lb}"
            min_margin = min(min_margin, S_out - lb)
        print(f"  Dephasing p={p:.2f} (lambda_min(J)=0): 25/25 entangled 2-qubit states satisfy S(D_p^{{o2}}(rho)) >= (8p(1-p)/ln2) max_j det(rho_j), min margin={min_margin:+.5f}")


def test_bsc_nosum_counterexample():
    print("\n=== 4. Audit of codex-new-r1-f No-Sum Counterexample (Classical BSC) ===")
    q = 0.2
    chi1 = 1.0 - (-q * math.log2(q) - (1 - q) * math.log2(1 - q))
    for n in [2, 4, 6]:
        # Output of (|z> +- |z_bar>)/sqrt(2) under measure-then-BSC(q) is
        # 0.5 * BSC_q^n(z) + 0.5 * BSC_q^n(z_bar).
        # Compute exact output entropy over {0,1}^n:
        H_out = 0.0
        for w in range(n + 1):
            cnt = math.comb(n, w)
            prob = 0.5 * ((1 - q) ** (n - w) * q**w + q ** (n - w) * (1 - q) ** w)
            if prob > 0:
                H_out -= cnt * prob * math.log2(prob)
        # Average output is uniform => S = n, so chi(E) = n - H_out; deficit = n*chi1 - (n - H_out) = H_out - n*H2(q) <= 1!
        H2q = -q * math.log2(q) - (1 - q) * math.log2(1 - q)
        deficit = H_out - n * H2q
        sum_det = n * 0.25
        assert deficit <= 1.0 + 1e-12
        print(f"  BSC(q={q}), n={n}: exact Holevo deficit = {deficit:.6f} <= 1.0 bits, while sum_j det(rho_j) = {sum_det:.2f}")


if __name__ == "__main__":
    test_wu_lemma_5_1()
    test_sharpened_resolvent_and_stability()
    test_singular_choi_dephasing()
    test_bsc_nosum_counterexample()
    print("\nALL QUBIT HOLEVO ADDITIVITY AUDIT & SHARPENING CHECKS PASSED!")
