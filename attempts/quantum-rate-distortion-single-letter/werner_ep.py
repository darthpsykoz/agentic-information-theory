"""Numerical upper bound on E_p of the two-qubit isotropic (Werner) state
(1-D) Phi + (D/3)(other Bell states), i.e. the depolarizing-channel point used in
Wilde-Datta-Hsieh-Winter (2013, Fig. 2), compared with the amplitude-damping value.
E_p = min over isometries W : E(4) -> R'(r) (x) B'(m) of S(R R'), E = Bell-label purifier.
Usage: python3 werner_ep.py r m seed tries"""
import sys
import numpy as np
from scipy.optimize import minimize
from small_D_scan import ad


def ent(s):
    w = np.linalg.eigvalsh(s); w = w[w > 1e-15]
    return float(-(w * np.log2(w)).sum())


I2 = np.eye(2); X = np.array([[0, 1], [1, 0]]); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1, -1])
phi = np.array([1, 0, 0, 1]) / np.sqrt(2)


def omega(D):
    """Purification |Omega>_{R B E}, E = 4-dim Pauli label."""
    w = [1 - D, D / 3, D / 3, D / 3]
    vecs = [np.kron(I2, P) @ phi for P in (I2, X, Y, Z)]
    return sum(np.sqrt(w[k]) * np.kron(vecs[k], np.eye(4)[k]) for k in range(4))  # R,B,E


def ep_upper(D, r, m, tries, rng):
    Om = omega(D).reshape(2, 2, 4)
    best = 10.0
    for _ in range(tries):
        def f(x):
            M = (x[:r * m * 4] + 1j * x[r * m * 4:]).reshape(r * m, 4)
            w, V = np.linalg.eigh(M.conj().T @ M)
            W = M @ (V @ np.diag(w ** -0.5) @ V.conj().T)            # isometry E -> R'B'
            st = np.einsum('abe,ke->abk', Om, W).reshape(2, 2, r, m)  # R,B,R',B'
            rr = np.einsum('abcd,ebfd->acef', st, st.conj()).reshape(2 * r, 2 * r)
            return ent(rr)
        x0 = rng.normal(size=2 * r * m * 4)
        res = minimize(f, x0, method='BFGS', options={'maxiter': 2000})
        best = min(best, f(res.x))
    return best


if __name__ == '__main__':
    r, m = int(sys.argv[1]), int(sys.argv[2])
    rng = np.random.default_rng(int(sys.argv[3])); tries = int(sys.argv[4])
    for D in [0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]:
        print(D, 'Ep(Werner)<=', round(ep_upper(D, r, m, tries, rng), 5),
              'AD', round(ad(0.5, D), 5), flush=True)
