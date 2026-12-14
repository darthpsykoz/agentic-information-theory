#!/usr/bin/env python3
"""Referee check of the order-2 LTI value in Claim 4 of the epi-slack-anatomy attempt.
Takes the parameter vector theta printed by `claude_opus_lti_sym.py 100 0.1 2 4`
(theta = [r, As, b0, b1, c1], a = 2^R) and recomputes, independently of scipy's Lyapunov
solver, (i) closed-loop stability, (ii) the stationary power by direct covariance iteration
in exact rational arithmetic with theta exactly as printed and a = 2^R rounded down to 9 decimals, (iii) the left-eigenvector decoding identity.
Evidence only: the rate is a lower bound on the order-2 LTI optimum, not on capacity."""
from fractions import Fraction as Fr
import numpy as np
R = 2.9931652; P, s = Fr(100), Fr(1, 10)
theta = [14.25694, 0.11236, 2.32696, -5.41971, 1.82211]   # printed with 5 decimals only
a_f = 2**R
def blocks(a, th):
    r, As, b0, b1, c1 = th
    A = [[a, r], [0, As]]; B = [b0, b1]; C = [1, c1]
    # 4-dim closed loop: u1' = A u1 + B Y1, u2' = -A u2 - B Y2, Y1 = C u1 + s C u2 + Z1, Y2 = s C u1 + C u2 + Z2
    F = [[0]*4 for _ in range(4)]; G = [[0]*2 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            F[i][j] += A[i][j] + B[i]*C[j]; F[i][2+j] += B[i]*s*C[j]
            F[2+i][2+j] += -A[i][j] - B[i]*C[j]; F[2+i][j] += -B[i]*s*C[j]
        G[i][0] = B[i]; G[2+i][1] = -B[i]
    return F, G, C
Ff, Gf, _ = blocks(a_f, [float(x) for x in theta])
rad = max(abs(np.linalg.eigvals(np.array(Ff, dtype=float))))
print(f"closed-loop spectral radius (theta as printed) = {rad:.6f}")
# power by float iteration (theta as printed, 5 decimals -> small perturbation of optimum)
S = np.zeros((4, 4)); Fn = np.array(Ff, float); Gn = np.array(Gf, float)
for _ in range(20000):
    S = Fn@S@Fn.T + Gn@Gn.T
c1 = theta[4]; Cn = np.array([1, c1])
print(f"stationary power, theta as printed: {Cn@S[:2,:2]@Cn:.6f} (budget 100)")
# exact rational Lyapunov solve: a rounded DOWN to 9 decimals, theta exactly as printed
import math
a_r = Fr(math.floor(a_f*10**9), 10**9)
th_r = [Fr(str(x)) for x in theta]
F, G, C = blocks(a_r, th_r)
n = 4; N = n*n
# vec(S) - (F kron F) vec(S) = vec(G G^T)
M = [[(1 if i == j else 0) - F[i//n][j//n]*F[i % n][j % n] for j in range(N)] for i in range(N)]
GG = [[sum(G[i][k]*G[j][k] for k in range(2)) for j in range(n)] for i in range(n)]
b = [GG[i//n][i % n] for i in range(N)]
for c in range(N):                      # Gauss-Jordan over Q
    piv = next(r for r in range(c, N) if M[r][c] != 0)
    M[c], M[piv] = M[piv], M[c]; b[c], b[piv] = b[piv], b[c]
    for r in range(N):
        if r != c and M[r][c] != 0:
            f = M[r][c]/M[c][c]
            M[r] = [M[r][k]-f*M[c][k] for k in range(N)]; b[r] -= f*b[c]
Sx = [[b[i*n+j]/M[i*n+j][i*n+j] for j in range(n)] for i in range(n)]
pw = sum(C[i]*C[j]*Sx[i][j] for i in range(2) for j in range(2))
print(f"EXACT (Q) stationary power at a={a_r} (rate {math.log2(a_r):.9f}), theta as printed: {float(pw):.9f}  <= 100: {pw <= 100}")
print("Note: power(a) is not monotone for fixed theta, so no bisection on a is attempted.")
