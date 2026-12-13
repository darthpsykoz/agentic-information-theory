"""Numerical search for violations of the quantum percolation bound
    eta_D(N1 (x) N2) <= 1 - (1 - eta_D(N1)) (1 - eta_D(N2))
for two-qubit products of qubit channels.

Usage:  python3 percolation_numerics.py [seed] [restarts]
Defaults: seed 0, restarts 60 per channel pair.

What it does: for each channel pair it maximizes the ratio
    D(N(rho) || N(sigma)) / D(rho || sigma)       (natural log)
over full-rank 4x4 density matrices rho, sigma, parameterized as
A A^dag / tr(A A^dag), with L-BFGS-B (finite-difference gradients) from
random starts, plus starts near the "repetition" family
    rho = |00><00|-heavy mixture, sigma = mixture of |00>,|11>
and near entangled (Bell-diagonal) states.  Each run reports the best
ratio found, which is a rigorous LOWER bound on eta_D(N1 (x) N2) up to
floating-point error, never an upper bound.  A best ratio above the
percolation value would refute the conjectured bound; a best ratio below
it is only evidence.

Single-qubit coefficients used (exact, Hiai-Ruskai Thm 6.1 for unital
qubit maps): eta_D(depolarizing_p) = (1-p)^2.  For amplitude damping the
single-qubit coefficient is estimated by the same optimizer in dimension 2
(reported, labelled as numerical).
"""
import sys
import numpy as np
from scipy.optimize import minimize

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)


def kraus_depol(p):
    return [np.sqrt(1 - 3 * p / 4) * I2, np.sqrt(p / 4) * X,
            np.sqrt(p / 4) * Y, np.sqrt(p / 4) * Z]


def kraus_ad(g):
    return [np.array([[1, 0], [0, np.sqrt(1 - g)]], dtype=complex),
            np.array([[0, np.sqrt(g)], [0, 0]], dtype=complex)]


def tensor_kraus(K1, K2):
    return [np.kron(a, b) for a in K1 for b in K2]


def apply(K, r):
    return sum(k @ r @ k.conj().T for k in K)


def logm_h(r):
    w, v = np.linalg.eigh((r + r.conj().T) / 2)
    w = np.clip(w, 1e-300, None)
    return (v * np.log(w)) @ v.conj().T


def relent(r, s):
    return float(np.real(np.trace(r @ (logm_h(r) - logm_h(s)))))


def state(x, d):
    A = (x[:d * d] + 1j * x[d * d:]).reshape(d, d)
    r = A @ A.conj().T
    return r / np.trace(r).real


def neg_ratio(x, K, d):
    n = 2 * d * d
    r, s = state(x[:n], d), state(x[n:], d)
    den = relent(r, s)
    if den < 1e-9:
        return 0.0
    return -relent(apply(K, r), apply(K, s)) / den


def best_ratio(K, d, restarts, rng):
    best, bx = 0.0, None
    n = 2 * d * d
    for t in range(restarts):
        x0 = rng.normal(size=2 * n)
        if t % 3 == 1 and d == 4:
            # repetition family: rho ~ |00>, sigma ~ (|00>+|11>) mixture
            a = np.zeros((d, d)); a[0, 0] = 1
            b = np.zeros((d, d)); b[0, 0] = 1; b[3, 3] = 1
            x0 = np.concatenate([a.ravel(), np.zeros(d * d), b.ravel(),
                                 np.zeros(d * d)]) + 0.3 * rng.normal(size=2 * n)
        if t % 3 == 2 and d == 4:
            # entangled family: rho ~ Bell state, sigma ~ Bell mixture
            bell = np.zeros(d); bell[0] = bell[3] = 1 / np.sqrt(2)
            a = np.outer(bell, np.ones(d)) * 0 + np.diag(rng.uniform(0, .2, d))
            a[:, 0] += bell
            x0 = np.concatenate([a.ravel(), np.zeros(d * d),
                                 rng.normal(size=2 * d * d)]) + 0.1 * rng.normal(size=2 * n)
        res = minimize(neg_ratio, x0, args=(K, d), method="L-BFGS-B",
                       options={"maxiter": 3000})
        if -res.fun > best:
            best, bx = -res.fun, res.x
    return best, bx


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    restarts = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    rng = np.random.default_rng(seed)
    print("single-qubit sanity checks")
    for p in [0.3, 0.5]:
        b, _ = best_ratio(kraus_depol(p), 2, 20, rng)
        print(f"  depol p={p}: numeric {b:.6f}  exact (1-p)^2={(1-p)**2:.6f}")
    etas_ad = {}
    for g in [0.3, 0.6]:
        b, _ = best_ratio(kraus_ad(g), 2, 40, rng)
        etas_ad[g] = b
        print(f"  ampdamp g={g}: numeric lower bound {b:.6f}")
    print("two-qubit products")
    cases = [("depol", 0.5, "depol", 0.5), ("depol", 0.3, "depol", 0.3),
             ("depol", 0.7, "depol", 0.7), ("depol", 0.3, "depol", 0.7),
             ("depol", 0.1, "depol", 0.6),
             ("ad", 0.3, "ad", 0.3), ("ad", 0.6, "depol", 0.5)]
    for n1, a, n2, b in cases:
        K1 = kraus_depol(a) if n1 == "depol" else kraus_ad(a)
        K2 = kraus_depol(b) if n2 == "depol" else kraus_ad(b)
        e1 = (1 - a) ** 2 if n1 == "depol" else etas_ad[a]
        e2 = (1 - b) ** 2 if n2 == "depol" else etas_ad[b]
        perc = 1 - (1 - e1) * (1 - e2)
        S = e1 / (1 - e1) + e2 / (1 - e2)
        best, _ = best_ratio(tensor_kraus(K1, K2), 4, restarts, rng)
        print(f"  {n1}({a}) x {n2}({b}): best ratio {best:.6f}  "
              f"max(eta)={max(e1, e2):.6f}  odds {S/(1+S):.6f}  percolation {perc:.6f}  "
              f"{'VIOLATION' if best > perc + 1e-6 else 'ok'}")


if __name__ == "__main__":
    main()
