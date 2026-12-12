"""Block Bhattacharyya comparison for shared-bias Z-basis encoders on the
qubit depolarizing channel D_p (p = total Pauli error).

Block encoder: U = +/-1.  Given U, draw a bias x from mu (U=+) or its mirror
(U=-); send m Z-basis letters (I + x Z)/2 (x is the Bloch z-component).
A_B, A_E are the affinities Tr sqrt(rho_+) sqrt(rho_-) of Bob's and Eve's
block states.  If A_B < A_E, repeating the block k times gives positive
private information for large k (Chernoff exponents; see attempt file).
"""
import numpy as np
from math import comb, lgamma, log

def jmats(J):
    n = int(round(2 * J)) + 1
    mvals = J - np.arange(n)
    jp = np.zeros((n, n))
    for k in range(1, n):
        mm = mvals[k]
        jp[k - 1, k] = np.sqrt(J * (J + 1) - mm * (mm + 1))
    jy = (jp - jp.T) / 2.0  # J_y = (J+ - J-)/(2i); real antisym part times -i
    return mvals, jy

_cache = {}
def rot(J, theta):
    # exp(-i theta J_y) is real: exp(theta * A) with A = (J- - J+)/2
    key = (J,)
    if key not in _cache:
        mvals, jy = jmats(J)
        A = -jy  # exp(-i theta Jy) = exp(theta * (-jy_real)) with jy_real = (J+ - J-)/2
        w, V = np.linalg.eig(A)
        _cache[key] = (mvals, w, V, np.linalg.inv(V))
    mvals, w, V, Vi = _cache[key]
    return np.real((V * np.exp(theta * w)) @ Vi)

def sym_power(J, lam1, lam2, theta):
    """Sym^{2J} of the real 2x2 PSD matrix with eigenvalues lam1>=lam2,
    top eigenvector at Bloch angle theta from +z in the x-z plane."""
    n = int(round(2 * J))
    k = np.arange(n + 1)
    with np.errstate(divide="ignore"):
        logd = (n - k) * np.log(lam1) + k * (np.log(lam2) if lam2 > 0 else -np.inf)
    D = rot(J, theta)
    return D, logd

def psd_sqrt(M):
    w, V = np.linalg.eigh((M + M.T) / 2)
    w = np.clip(w, 0, None)
    return (V * np.sqrt(w)) @ V.T

def params(p, errors=3):
    a, b = 1 - p, p / errors
    if errors != 3:
        raise NotImplementedError("only the depolarizing law is implemented")
    c, eta = 2 * b, a - b
    w = a + b
    r = (a - b) / (a + b)
    return a, b, c, w, r, eta

def affinities(p, m, xs, ws, errors=3):
    a, b, c, w, r, eta = params(p, errors)
    xs = np.asarray(xs, float); ws = np.asarray(ws, float)
    d = np.sqrt(1 - r * r)
    # Bob
    k = np.arange(m + 1)
    logC = np.array([lgamma(m + 1) - lgamma(i + 1) - lgamma(m - i + 1) for i in k])
    def bob(sign):
        q = (1 + sign * eta * xs[:, None]) / 2
        with np.errstate(divide="ignore"):
            lp = k * np.log(q) + (m - k) * np.log1p(-q)
        mx = lp.max(axis=0)
        return mx + np.log((ws[:, None] * np.exp(lp - mx)).sum(axis=0))
    lp, lmn = bob(1), bob(-1)
    AB = np.exp(logC + 0.5 * (lp + lmn)).sum()
    # Eve: tau(x) = (I + r Z + d x X)/2 ; Bloch length L(x), angle theta(x)
    L = np.sqrt(r * r + (d * xs) ** 2)
    lam1, lam2 = (1 + L) / 2, (1 - L) / 2
    th = np.arctan2(d * xs, r)
    AE = 0.0
    for l in range(m + 1):
        h = m - l
        if c == 0 and l > 0:
            break
        lw = (l * log(c) if l else 0.0) + (h * log(w) if h else 0.0) + log(comb(m, l))
        for s in range(l + 1):
            def pis(sign):
                q = (1 + sign * xs) / 2
                with np.errstate(divide="ignore"):
                    return s * np.log(q) + (l - s) * np.log1p(-q)
            lpi_p, lpi_m = pis(1), pis(-1)
            Jvals = [h / 2 - t for t in range(int(h // 2) + 1)]
            for J in Jvals:
                mult = comb(h, int(round(h / 2 - J))) - (comb(h, int(round(h / 2 - J)) - 1) if h / 2 - J >= 1 else 0)
                # det^{h/2-J} * Sym^{2J}
                e = int(round(h / 2 - J))
                blocks = []
                logs = []
                for sign, lpi in ((1, lpi_p), (-1, lpi_m)):
                    mats = []
                    lws = []
                    for i in range(len(xs)):
                        D, logd = sym_power(J, lam1[i], lam2[i], sign * th[i])
                        base = np.log(ws[i]) + lpi[i] + e * np.log(lam1[i] * lam2[i])
                        lws.append(base + logd.max())
                        mats.append((D, np.exp(logd - logd.max())))
                    lws = np.array(lws)
                    top = lws.max()
                    M = sum(np.exp(lws[i] - top) * (mats[i][0] * mats[i][1]) @ mats[i][0].T for i in range(len(xs)))
                    blocks.append(M); logs.append(top)
                val = np.trace(psd_sqrt(blocks[0]) @ psd_sqrt(blocks[1]))
                if val > 0:
                    AE += mult * comb(l, s) * np.exp(lw + 0.5 * (logs[0] + logs[1])) * val
    return AB, AE

if __name__ == "__main__":
    import sys
    # sanity: m=1 single point x=1 -> AB = sqrt(1-eta^2), AE = w r^2
    p = 0.2
    a, b, c, w, r, eta = params(p)
    print(affinities(p, 1, [1.0], [1.0]), np.sqrt(1 - eta**2), w * r * r)
    print(affinities(p, 2, [0.3], [1.0]))
    AB1, AE1 = affinities(p, 1, [0.3], [1.0])
    print(AB1**2, AE1**2)
