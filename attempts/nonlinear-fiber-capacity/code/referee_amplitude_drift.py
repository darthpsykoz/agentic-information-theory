"""Referee sanity check for Claim 1 of 2026-12-12-codex-new-r1-g.md.

Simulates the n-sample periodic SDE
    dU = (i H U + i gamma |U|^2 U) dz + sigma dW,   U(0) = X ~ CN(0, P I_n),
with H the circulant (DFT-diagonal) dispersion matrix, by Strang splitting
(exact linear step in DFT domain, exact Kerr rotation, Gaussian increments).
Reports E|q_j(L) - q_j(0)| with q = |U|^2 / P, averaged over j.
Claim 1's key estimate predicts O(P^{-1/2}) when gamma > 0; with gamma = 0
(pure dispersion) the drift is O(1).  This checks the averaging mechanism only;
it proves nothing about the converse (Claim 2).

Parameters: n=3, beta2*(2*pi*B/n)^2/2 normalised so that symbol = k^2 (k=-1,0,1),
gamma=1, sigma^2 = 0.5 per real component, L=1, step h = 0.02/(gamma*P),
M = 4000 Monte Carlo paths, seed 1.
"""
import numpy as np

def run(P, gamma, n=3, L=1.0, M=4000, seed=1):
    rng = np.random.default_rng(seed)
    k = np.fft.fftfreq(n, d=1.0 / n)          # 0, 1, -1
    sym = k ** 2                               # dispersion symbol
    h = min(0.02 / (max(gamma, 1e-12) * P), 1e-3) if gamma > 0 else 1e-3
    K = int(np.ceil(L / h)); h = L / K
    lin_half = np.exp(1j * sym * h / 2)
    sigma = np.sqrt(0.5)
    X = np.sqrt(P / 2) * (rng.standard_normal((M, n)) + 1j * rng.standard_normal((M, n)))
    U = X.copy()
    for _ in range(K):
        U = np.fft.ifft(lin_half * np.fft.fft(U, axis=1), axis=1)
        U = U * np.exp(1j * gamma * np.abs(U) ** 2 * h)
        U = U + sigma * np.sqrt(h) * (rng.standard_normal((M, n)) + 1j * rng.standard_normal((M, n)))
        U = np.fft.ifft(lin_half * np.fft.fft(U, axis=1), axis=1)
    dq = np.abs(np.abs(U) ** 2 - np.abs(X) ** 2) / P
    return dq.mean(), K

if __name__ == "__main__":
    for gamma in (1.0, 0.0):
        for P in (10.0, 40.0, 160.0, 640.0):
            m, K = run(P, gamma)
            print(f"gamma={gamma} P={P:7.1f} steps={K:6d} E|dq|={m:.4f}  E|dq|*sqrt(P)={m*np.sqrt(P):.3f}")
