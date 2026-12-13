"""Fourth-order low-SNR coefficient K for the continuous-time symmetric Gaussian BC
with feedback, scheme family
    X_t = eps*(s1 f_t(B1) + s2 g_t(B2)) + eps^2 * gamma_t   (gamma optimised analytically),
    f_t = a_t + int_0^t k(t,u) dB1_u,   g_t = b_t + int_0^t m(t,u) dB2_u,
s1, s2 independent, mean 0, variance 1.  Expansion derived in the attempt file
(2026-12-12-claude-opus-5-5-fourth-order-low-snr.md, Claims 2-4):
    V - E/2 = (eps^4/2) * K + o(eps^4),
    K = int J(t) dt + int ||Psi_s||^2 ds.
Time grid on [0,1] with M cells, left-point Riemann sums, kernels strictly lower
triangular (k[i,j] = 0 unless j < i).
"""
import numpy as np


def K_value(a, b, k, m, dt):
    M = len(a)
    k = np.tril(k, -1)
    m = np.tril(m, -1)
    L = np.tril(np.ones((M, M)), -1)  # mask j < i
    # F[i,j] = E f_i f_j, G[i,j] = E g_i g_j
    F = np.outer(a, a) + (k @ k.T) * dt
    G = np.outer(b, b) + (m @ m.T) * dt
    cf = k @ a * dt                     # c_f[i] = E[f_i F1_i]
    cg = m @ b * dt
    Ck = (k @ k) * dt                   # Ck[i,j] = sum_{j<u<i} k[i,u] k[u,j] dt
    Cm = (m @ m) * dt
    E1 = ((G * (F + Ck)) * L).sum(1) * dt
    E2 = ((F * (G + Cm)) * L).sum(1) * dt

    def prefix(W):
        # P[i,j] = sum_{r<j} W[i,r] dt
        c = np.cumsum(W, axis=1) * dt
        P = np.zeros_like(W)
        P[:, 1:] = c[:, :-1]
        return P

    P_ma = prefix(m * a[None, :])
    P_ka = prefix(k * a[None, :])
    P_mb = prefix(m * b[None, :])
    P_kb = prefix(k * b[None, :])
    am = (m * a[None, :]).sum(1) * dt   # am[j] = sum_{r<j} m[j,r] a_r dt
    bk = (k * b[None, :]).sum(1) * dt   # bk[j] = sum_{r<j} k[j,r] b_r dt
    KK = (k @ k.T) * dt                 # KK[r,i] = sum_{u<r} k[r,u] k[i,u] dt
    MM = (m @ m.T) * dt
    Q1 = (m @ (np.outer(a, a) + KK)) * dt   # Q1[j,i] = sum_{r<j} m[j,r](a_r a_i + KK[r,i]) dt
    Q2 = (k @ (np.outer(b, b) + MM)) * dt
    # EA[i,j] = E[A_j g_j psi_{i,j}],  EB[i,j] = E[B_j f_j psi_{i,j}]
    EA = k * (am[None, :] * b[:, None] + b[None, :] * P_ma) \
        + m * (b[None, :] * P_ka + Q1.T)
    EB = m * (bk[None, :] * a[:, None] + a[None, :] * P_kb) \
        + k * (a[None, :] * P_mb + Q2.T)
    T1 = 2 * ((EA + EB) * L).sum(1) * dt
    J = T1 - 2 * cf * cg - 2 * E1 - 2 * E2
    # Psi_j = sum_{i>j} psi_{i,j} dt ; ||Psi_j||^2 = mean^2 + var
    mean = (k * b[:, None]).sum(0) * dt + (m * a[:, None]).sum(0) * dt
    KM = (k.T @ m) * dt   # KM[j,u] = sum_i k[i,j] m[i,u] dt
    MK = (m.T @ k) * dt
    var = ((KM ** 2) * L).sum(1) * dt + ((MK ** 2) * L).sum(1) * dt
    Psi2 = (mean ** 2 + var).sum() * dt
    K = J.sum() * dt + Psi2
    E1st = (np.diag(F) + np.diag(G)).sum() * dt
    return K, E1st, J.sum() * dt, Psi2


def refine(a, b, k, m, R):
    """Piecewise-constant coarse data (M cells on [0,1]; kernels strictly block-lower-
    triangular, i.e. f on cell i uses dB1 on cells < i only) -> fine grid with R
    sub-steps per cell.  As R -> infinity the Riemann sums converge to the exact
    continuous-time integrals for this genuine adapted scheme."""
    M = len(a)
    cell = np.repeat(np.arange(M), R)
    strict = cell[:, None] > cell[None, :]
    af = a[cell]
    bf = b[cell]
    kf = np.where(strict, k[cell][:, cell], 0.0)
    mf = np.where(strict, m[cell][:, cell], 0.0)
    return af, bf, kf, mf, 1.0 / (M * R)


def K_exact(a, b, k, m, Rs=(20, 40)):
    """Richardson extrapolation (Riemann error is affine in 1/R for piecewise-constant
    data) of (K, E1st, int J, int Psi^2)."""
    r1, r2 = Rs
    v1 = np.array(K_value(*refine(a, b, k, m, r1)))
    v2 = np.array(K_value(*refine(a, b, k, m, r2)))
    return (r2 * v2 - r1 * v1) / (r2 - r1)


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    M = 6
    h = 1.0 / M
    a = rng.normal(size=M)
    b = rng.normal(size=M)
    k = np.tril(rng.normal(size=(M, M)), -1)
    z = np.zeros((M, M))
    print("k=m=0 :", K_exact(a, b, z, z)[0], " closed -2(int ab)^2 =", -2 * (a @ b * h) ** 2)
    mean = np.array([sum(k[i, j] * b[i] for i in range(j + 1, M)) * h for j in range(M)])
    print("m=0   :", K_exact(a, b, k, z)[0], " closed =",
          -(mean ** 2).sum() * h - 2 * (a @ b * h) ** 2)
