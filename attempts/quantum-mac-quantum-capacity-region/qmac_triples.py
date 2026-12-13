"""Rate triples (F1, F2, F12) = (H(R1|E), H(R2|E), H(R1R2|E)) of a degradable QMAC
for one and two channel uses, with product-across-senders inputs.

For a pure global state on R1 R2 B E the YDH right-hand sides are
I(R1>B R2) = H(R1|E), I(R2>B R1) = H(R2|E), I(R1R2>B) = H(R1R2|E).
"""
import numpy as np
from scipy.optimize import minimize


def H(rho):
    ev = np.linalg.eigvalsh((rho + rho.conj().T) / 2)
    ev = ev[ev > 1e-15]
    return float(-(ev * np.log2(ev)).sum())


def iso_from_kraus_env(M, phis):
    """Hadamard-type isometry V|psi> = sum_k <m_k|psi> |k>_B |phi_k>_E.
    M: d x K, columns m_k with sum_k m_k m_k^dag = I.  Returns tensor V[b, e, a]."""
    d, K = M.shape
    dE = len(phis[0])
    V = np.zeros((K, dE, d), complex)
    for k in range(K):
        V[k] = np.outer(phis[k], M[:, k].conj())
    return V


def sqrtm_psd(rho):
    w, U = np.linalg.eigh((rho + rho.conj().T) / 2)
    w = np.clip(w, 0, None)
    return (U * np.sqrt(w)) @ U.conj().T


def _triple_from_rse(rse, dr, ds, DE):
    rse = rse.reshape(dr, ds, DE, dr, ds, DE)
    rho_RSE = rse.reshape(dr * ds * DE, -1)
    rho_RE = np.einsum('rsetsf->retf', rse).reshape(dr * DE, -1)
    rho_SE = np.einsum('rsertf->setf', rse).reshape(ds * DE, -1)
    rho_E = np.einsum('rsersf->ef', rse)
    hE = H(rho_E)
    return np.array([H(rho_RE) - hE, H(rho_SE) - hE, H(rho_RSE) - hE])


def triple_1(V, rho1, rho2, d1, d2):
    K, dE, d = V.shape
    S1, S2 = sqrtm_psd(rho1), sqrtm_psd(rho2)  # [a, r]
    Vt = V.reshape(K, dE, d1, d2)
    T = np.einsum('bexy,xr,ys->rsbe', Vt, S1, S2)
    rse = np.einsum('rsbe,tubf->rsetuf', T, T.conj())
    return _triple_from_rse(rse, d1, d2, dE)


def triple_2(V, rho1, rho2, d1, d2):
    """Two uses; rho1 acts on A1(use 1) A1(use 2), index a11*d1 + a12."""
    K, dE, d = V.shape
    S1 = sqrtm_psd(rho1).reshape(d1, d1, d1 * d1)
    S2 = sqrtm_psd(rho2).reshape(d2, d2, d2 * d2)
    Vt = V.reshape(K, dE, d1, d2)
    T = np.einsum('bexy,cfzw,xzr,yws->rsbecf', Vt, Vt, S1, S2, optimize=True)
    rse = np.einsum('rsbecf,tubgch->rseftugh', T, T.conj(), optimize=True)
    return _triple_from_rse(rse, d1 * d1, d2 * d2, dE * dE)


def rho_from(x, d):
    A = (x[:d * d] + 1j * x[d * d:]).reshape(d, d)
    r = A @ A.conj().T
    return r / np.trace(r).real


def unpack(x, D1, D2):
    return rho_from(x[:2 * D1 * D1], D1), rho_from(x[2 * D1 * D1:], D2)


def opt_w(V, w, d1, d2, n, restarts=8, rng=None, x0s=()):
    """max over product (across senders) n-use inputs of w . triple (unnormalized)."""
    rng = rng if rng is not None else np.random.default_rng(0)
    D1, D2 = d1 ** n, d2 ** n
    tf = triple_1 if n == 1 else triple_2

    def f(x):
        r1, r2 = unpack(x, D1, D2)
        return -float(np.dot(w, tf(V, r1, r2, d1, d2)))

    best = None
    starts = list(x0s) + [rng.normal(size=2 * D1 * D1 + 2 * D2 * D2) for _ in range(restarts)]
    for x0 in starts:
        res = minimize(f, x0, method='L-BFGS-B')
        if best is None or res.fun < best.fun:
            best = res
    r1, r2 = unpack(best.x, D1, D2)
    return -best.fun, tf(V, r1, r2, d1, d2), r1, r2
