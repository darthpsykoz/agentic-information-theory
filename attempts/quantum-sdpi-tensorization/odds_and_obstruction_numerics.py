"""Companion numerics for the 2026-12-12 claude-opus-5-5 attempt.

Usage: python3 odds_and_obstruction_numerics.py [seed]   (default seed 1)

Part A (classical): global eta_KL(BSC_d1 x BSC_d2).  Classically
eta_KL(W) = sup_P eta_chi2(W, P) = sup_P s_2(W, P)^2, where s_2 is the
second singular value of diag(P)^{1/2} W diag(PW)^{-1/2}.  We maximize
s_2^2 over input laws P on {0,1}^2 (softmax parameterization, random
restarts) and compare with the odds formula S/(1+S), S = sum g_i/(1-g_i),
g_i = (1-2 d_i)^2, and with the percolation value 1-(1-g1)(1-g2).
Optimization gives a lower bound on the supremum only.

Part B (quantum obstruction): the classical percolation proof uses the
conditional SDPI  I(U;B2|B1) <= eta(N2) I(U;A2|B1).  We test it with a
quantum side system B1 (qubit), A2 a qubit, U a uniform bit, N2 the
qubit depolarizing channel D_p (eta = (1-p)^2), maximizing the ratio
I(U;B2|B1)/I(U;A2|B1) over the two conditional states on A2 B1.
A ratio above (1-p)^2 means the conditional SDPI fails with quantum
side information.
"""
import sys
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)


# ---------------- Part A ----------------
def bsc(d):
    return np.array([[1 - d, d], [d, 1 - d]])


def s2sq(P, W):
    Q = P @ W
    M = np.sqrt(P)[:, None] * W / np.sqrt(Q)[None, :]
    s = np.linalg.svd(M, compute_uv=False)
    return s[1] ** 2


def eta_kl_classical(W, restarts=200):
    n = W.shape[0]
    best = 0.0
    for _ in range(restarts):
        def f(z):
            z = np.clip(z, -30, 30)
            P = np.exp(z - z.max()); P = P / P.sum()
            return -s2sq(np.clip(P, 1e-300, None), W)
        r = minimize(f, rng.normal(size=n) * 2, method="Nelder-Mead",
                     options={"maxiter": 4000, "xatol": 1e-10, "fatol": 1e-13})
        best = max(best, -r.fun)
    return best


print("Part A: classical BSC products")
for d1, d2 in [(0.1, 0.1), (0.2, 0.2), (0.1, 0.3), (0.25, 0.05)]:
    g1, g2 = (1 - 2 * d1) ** 2, (1 - 2 * d2) ** 2
    S = g1 / (1 - g1) + g2 / (1 - g2)
    e = eta_kl_classical(np.kron(bsc(d1), bsc(d2)))
    print(f"  BSC({d1}) x BSC({d2}): numeric {e:.6f}  odds S/(1+S) {S/(1+S):.6f}"
          f"  percolation {1-(1-g1)*(1-g2):.6f}")


# ---------------- Part B ----------------
def logm_h(r):
    w, v = np.linalg.eigh((r + r.conj().T) / 2)
    return (v * np.log(np.clip(w, 1e-300, None))) @ v.conj().T


def H(r):
    w = np.linalg.eigvalsh((r + r.conj().T) / 2)
    w = w[w > 1e-15]
    return float(-(w * np.log(w)).sum())


def ptrace_first(r):   # trace out first qubit of a 2x2 system
    return np.einsum("ijik->jk", r.reshape(2, 2, 2, 2))


def depol_first(r, p):  # D_p on the first qubit (A2), B1 untouched
    return (1 - p) * r + p * np.kron(np.eye(2) / 2, ptrace_first(r))


def state(x):
    A = (x[:16] + 1j * x[16:]).reshape(4, 4)
    r = A @ A.conj().T
    return r / np.trace(r).real


def cmi(w0, w1):
    """I(U;X|B1) for uniform U, conditional states w_u on X B1."""
    avg = (w0 + w1) / 2
    I_XB = H(avg) - (H(w0) + H(w1)) / 2
    b0, b1 = ptrace_first(w0), ptrace_first(w1)
    I_B = H((b0 + b1) / 2) - (H(b0) + H(b1)) / 2
    return I_XB - I_B


print("Part B: conditional SDPI with quantum side information")
for p in [0.3, 0.5, 0.8]:
    eta = (1 - p) ** 2

    def f(x):
        w0, w1 = state(x[:32]), state(x[32:])
        den = cmi(w0, w1)
        if den < 1e-9:
            return 0.0
        return -cmi(depol_first(w0, p), depol_first(w1, p)) / den

    best = 0.0
    for _ in range(40):
        r = minimize(f, rng.normal(size=64), method="L-BFGS-B")
        best = max(best, -r.fun)
    print(f"  p={p}: eta(D_p)={eta:.4f}  max ratio found {best:.4f}  "
          f"{'FAILS' if best > eta + 1e-6 else 'holds (numerically)'}")
