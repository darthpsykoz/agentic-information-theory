"""Numerical upper bounds on the single-letter quantity E_p^(1)(rho, D).

Uses the reformulation (Claim 1 of the attempt file)

    E_p^(1)(rho, D) = min { S(K(rho)) : K : A -> B (x) B' CPTP,
                                        1 - F_e(rho, Tr_{B'} o K) <= D },

parametrising K by a Stinespring isometry U : C^2 -> C^2_B (x) C^m_{B'} (x) C^r_{R'}.
Every returned value is the entropy of an explicit feasible K, hence a rigorous
UPPER bound on E_p^(1) (up to floating-point error); it is NOT a certified minimum.

Usage: python3 ep1_numerics.py p m r seed [tries]
"""
import sys
import numpy as np
from scipy.optimize import minimize


def ent(s):
    w = np.linalg.eigvalsh(s)
    w = w[w > 1e-15]
    return float(-(w * np.log2(w)).sum())


def build(x, m, r):
    n = 2 * m * r
    X = (x[:2 * n] + 1j * x[2 * n:]).reshape(n, 2)
    w, V = np.linalg.eigh(X.conj().T @ X)
    return X @ (V @ np.diag(w ** -0.5) @ V.conj().T)


def obj_fid(x, p, m, r):
    U = build(x, m, r)
    rho = np.diag([p, 1 - p]).astype(complex)
    out = (U @ rho @ U.conj().T).reshape(2 * m, r, 2 * m, r)
    sig = np.einsum('ajbj->ab', out)          # state of B B'
    S = ent(sig)
    A = U.reshape(2, m * r, 2).transpose(1, 0, 2)   # Kraus ops of N = Tr_{B'R'} U.U^dag
    F = float(sum(abs(np.trace(rho @ Aj)) ** 2 for Aj in A))
    return S, F


def solve(p, D, m, r, tries, rng):
    best = None
    n = 2 * m * r
    for _ in range(tries):
        x0 = rng.normal(size=4 * n)
        cons = [{'type': 'ineq', 'fun': lambda x: obj_fid(x, p, m, r)[1] - (1 - D)}]
        res = minimize(lambda x: obj_fid(x, p, m, r)[0], x0, method='SLSQP',
                       constraints=cons, options={'maxiter': 400, 'ftol': 1e-10})
        S, F = obj_fid(res.x, p, m, r)
        if F >= 1 - D - 1e-7 and (best is None or S < best[0]):
            best = (S, F, res.x)
    return best


if __name__ == '__main__':
    p = float(sys.argv[1]); m = int(sys.argv[2]); r = int(sys.argv[3])
    rng = np.random.default_rng(int(sys.argv[4]))
    tries = int(sys.argv[5]) if len(sys.argv) > 5 else 8
    Dmax = 1 - max(p, 1 - p) ** 2
    for D in [0.02, 0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]:
        if D >= Dmax:
            print(D, 0.0)
            continue
        b = solve(p, D, m, r, tries, rng)
        print(D, None if b is None else round(b[0], 5),
              None if b is None else round(b[1], 6), flush=True)
