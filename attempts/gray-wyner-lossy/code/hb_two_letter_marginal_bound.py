"""Claim 6 of 2026-12-12-claude-opus-5-5-two-letter-test.md: the marginal-envelope bound
breve G^(2)(q) >= breve G(q_A) + breve G(q_B) (Claim 5) is too weak to certify V_2 = 2 V_1.
Evaluates Psi(q) = H1^(2)(q) + sum_j [breve G_j(q_A) + breve G_j(q_B)] - 2 breve Phi(1/2)
(lambda = 0, mu = (0.934, 2.6523), D = 0.05) on 2e5 Dirichlet(0.3) priors and at X_A = X_B.
Usage: python3 hb_two_letter_marginal_bound.py
"""
import numpy as np

from hb_two_letter_dual import Level, W1, funcs, kron_pow, lower_env

m1, m2 = 0.934, 2.6523
rf = np.linspace(0, 1, 20001)
L = Level(1, np.stack([rf, 1 - rf], 1))
c1 = lower_env(L.Q, -L.H1 + m1 * L.e1)
c2 = lower_env(L.Q, -L.H2 + m2 * L.e2)
F = L.H1 + c1 + c2
cF = lower_env(L.Q, F)
i = 10000
print(f"breve Phi(1/2) = {cF[i]:.6f}, breve G1(1/2) = {c1[i]:.6f}, breve G2(1/2) = {c2[i]:.6f}")


def g(a):  # a = P(letter = 0); both functions are symmetric about 1/2
    return np.interp(a, rf, c1) + np.interp(a, rf, c2)


rng = np.random.default_rng(0)
Q = np.vstack([rng.dirichlet([0.3] * 4, 200000), [[0.5, 0, 0, 0.5]]])
H1q, _ = funcs(Q, 2, kron_pow(W1, 2))
qa, qb = Q[:, 0] + Q[:, 1], Q[:, 0] + Q[:, 2]
Psi = H1q + g(qa) + g(qb) - 2 * cF[i]
k = np.argmin(Psi)
print(f"min Psi = {Psi[k]:.4f} at q = {np.round(Q[k], 4)}; Psi(X_A = X_B) = {Psi[-1]:.4f}")
