"""Referee check (2026-12-13-claude-opus-5-5-referee-vector-scalar.md) of Claim 6 of
2026-12-13-claude-opus-5-5-full-certificate.md, written independently of the attempt's code (no imports from it).

Normalised vector-scalar KKT data (d2 = 1):  E = [[I, c], [c^T, 1]], c = sigma*e (|e| = 1),
  L1 >= 0, l2 >= 0,  M1 = I - L1 - s*l2*e e^T >= 0,  m2 = 1 - l2 - s*e^T L1 e >= 0   (s = sigma^2).
Certificate target (Claims 1-5 of the attempt, re-derived in the referee file):
  V = c1 + sqrt(m2) M1^{1/2} Ball,  c1 = L1 c + l2 c;  need dist_2(2c, V) < 1.
dist is computed here by an exact secular-equation projection onto the ellipsoid (bisection), not by an SDP.

Part 1  random data: extreme points (scaled to the boundary of the KKT spectrahedron along random directions,
        random rank of L1) and interior points; d1 = 1..5; sigma from several distributions incl. 1 - 10^-k.
Part 2  adversarial Nelder-Mead maximisation of dist over (sigma, L1 factor, l2, boundary scaling), d1 = 2,3,4.
Part 3  explicit certificate (Y, h, F, G0, M') built from the projection for every Part-1 sample; reports
        minimum eigenvalues of G0, E - G0, ELE + M' - E + G0, M' and |bd(M') - M|.
Part 4  the analytic chain of Claim 6: dist <= max(sigma, sqrt(A+^2 + B+^2)); A <= sigma; end-value
        f(l1) < 1; rational check of f = Phi_R1 - 4 s (1-s) l1 and of the cube identity.
Usage: python3 referee_vs_abstract.py SEED N1 N2
"""
import sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import minimize

def msqrt(X):
    w, U = np.linalg.eigh((X + X.T) / 2); return (U * np.sqrt(np.maximum(w, 0))) @ U.T

def mine(X):
    return np.linalg.eigvalsh((X + X.T) / 2).min()

def proj_ellipsoid(p, R):
    """min_{|z|<=1} |p - R z| for symmetric PSD R; returns (dist, z)."""
    w, U = np.linalg.eigh(R); w = np.maximum(w, 0); q = U.T @ p
    big = w > 1e-14 * max(1, w.max())
    z0 = np.zeros_like(q); z0[big] = q[big] / w[big]
    if np.linalg.norm(z0) <= 1:
        z = U @ z0; return np.linalg.norm(p - R @ z), z
    nz = lambda mu: np.linalg.norm(w * q / (w ** 2 + mu))
    lo, hi = 0.0, 1.0
    while nz(hi) > 1: hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if nz(mid) > 1: lo = mid
        else: hi = mid
    z = U @ (w * q / (w ** 2 + hi)); return np.linalg.norm(p - R @ z), z

def kkt_parts(sig, e, L1, l2):
    s = sig ** 2; d1 = len(e)
    M1 = np.eye(d1) - L1 - s * l2 * np.outer(e, e); m2 = 1 - l2 - s * e @ L1 @ e
    return M1, m2

def to_boundary(sig, e, L1d, l2d, frac=1.0):
    """scale direction (L1d >= 0, l2d >= 0) by t* (largest t keeping M1 >= 0, m2 >= 0), times frac"""
    s = sig ** 2; d1 = len(e)
    # M1(t) = I - t (L1d + s l2d e e^T) >= 0  <=>  t <= 1/lambda_max(...)
    lam = np.linalg.eigvalsh(L1d + s * l2d * np.outer(e, e)).max()
    den = l2d + s * e @ L1d @ e
    t = min(1 / lam if lam > 0 else np.inf, 1 / den if den > 0 else np.inf)
    return frac * t * L1d, frac * t * l2d

def dist_of(sig, e, L1, l2):
    M1, m2 = kkt_parts(sig, e, L1, l2)
    c = sig * e; c1 = L1 @ c + l2 * c
    R = np.sqrt(max(m2, 0)) * msqrt(M1)
    d, z = proj_ellipsoid(2 * c - c1, R)
    return d, c1 + R @ z, c1, M1, m2

def analytic(sig, l1, l2):
    s = sig ** 2; x2 = 1 - l1 - s * l2; y = np.sqrt(max(1 - l2 - s * l1, 0))
    if x2 <= 1e-15: return sig, None
    x = np.sqrt(x2); A = sig * (2 - l1 - l2) - x * y
    B = (sig * x - y) * np.sqrt(l1 / (x2 + l1)) if l1 > 0 else 0.0
    return max(sig, np.hypot(max(A, 0), max(B, 0))), A

def certificate(sig, e, L1, l2):
    """explicit certificate; returns min eigs (G0, E-G0, N'+G0, M') and |bd M' - M|"""
    d1 = len(e); s = sig ** 2; c = sig * e
    d, Ystar, c1, M1, m2 = dist_of(sig, e, L1, l2)
    if d >= 1: return None
    # move toward c1 so both |Y| < 1 and |Y - 2c| < 1 strictly
    nc1 = np.linalg.norm(c1); best = None
    for th in np.linspace(0, 1, 401):
        Y = (1 - th) * Ystar + th * c1
        m = max(np.linalg.norm(Y), np.linalg.norm(Y - 2 * c))
        if best is None or m < best[0]: best = (m, Y)
    Y = best[1]; W = Y - c; h = (1 + s - W @ W) / 2
    E = np.block([[np.eye(d1), c[:, None]], [c[None, :], np.ones((1, 1))]])
    F = np.block([[np.outer(c, c) / h, c[:, None]], [c[None, :], np.array([[h]])]])
    G0 = E - F
    L = np.zeros((d1 + 1, d1 + 1)); L[:d1, :d1] = L1; L[d1, d1] = l2
    Q = np.block([[np.eye(d1), Y[:, None]], [Y[None, :], np.ones((1, 1))]])
    Mp = Q - E @ L @ E
    M = np.zeros_like(Mp); M[:d1, :d1] = M1; M[d1, d1] = m2
    bdM = Mp.copy(); bdM[:d1, d1:] = 0; bdM[d1:, :d1] = 0
    return (mine(G0), mine(E - G0), mine(E @ L @ E + Mp - E + G0), mine(Mp), np.abs(bdM - M).max(), best[0])

def sample(rng, d1):
    kind = rng.integers(4)
    sig = [rng.uniform(), 1 - 10 ** -rng.uniform(0, 6), rng.uniform(0.9, 1), rng.uniform() ** 3][kind]
    e = rng.standard_normal(d1); e /= np.linalg.norm(e)
    r = int(rng.integers(0, d1 + 1))
    Rf = rng.standard_normal((d1, r)); L1d = Rf @ Rf.T
    if rng.uniform() < 0.3: L1d += rng.uniform() * np.outer(e, e)
    l2d = [0.0, rng.uniform(), rng.uniform() * 5, 1.0][rng.integers(4)]
    if np.allclose(L1d, 0) and l2d == 0: l2d = 1.0
    frac = 1.0 if rng.uniform() < 0.7 else rng.uniform()
    L1, l2 = to_boundary(sig, e, L1d, l2d, frac)
    return sig, e, L1, l2

if __name__ == '__main__':
    seed, N1, N2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = np.random.default_rng(seed)
    # ---------------- Part 1 + 3 + 4 ----------------
    mx = (0, None); gap = -9; Amax = -9; cert_w = [9, 9, 9, 9, 0, 0]; nfail = 0; nboth = 0
    for k in range(N1):
        d1 = int(rng.integers(1, 6))
        sig, e, L1, l2 = sample(rng, d1)
        d, Y, c1, M1, m2 = dist_of(sig, e, L1, l2)
        if mine(L1) < -1e-12 or mine(M1) < -1e-10 or m2 < -1e-12: continue
        if d > mx[0]: mx = (d, (sig, d1))
        b, A = analytic(sig, e @ L1 @ e, l2)
        gap = max(gap, d - b)
        if A is not None: Amax = max(Amax, A - sig)
        nboth += int(np.linalg.norm(M1) > 1e-9 and m2 > 1e-9)
        cr = certificate(sig, e, L1, l2)
        if cr is None: nfail += 1; continue
        for i in range(4): cert_w[i] = min(cert_w[i], cr[i])
        cert_w[4] = max(cert_w[4], cr[4]); cert_w[5] = max(cert_w[5], cr[5])
    print(f"Part 1 ({N1} samples, d1=1..5): max dist(2c,V) = {mx[0]:.9f} at (sigma,d1)={mx[1]}; "
          f"samples with M1!=0 and m2>0: {nboth}; certificate failures: {nfail}")
    print(f"Part 4a: max(dist - analytic bound) = {gap:.2e} (<=0 expected); max(A - sigma) = {Amax:.2e} (<=0 expected)")
    print(f"Part 3: min eig G0 = {cert_w[0]:.2e}, E-G0 = {cert_w[1]:.2e}, ELE+M'-E+G0 = {cert_w[2]:.2e}, "
          f"M' = {cert_w[3]:.2e}; max|bd M' - M| = {cert_w[4]:.1e}; max max(|Y|,|Y-2c|) = {cert_w[5]:.6f}")
    # ---------------- Part 2: adversarial (sigma fixed; scale-free margin (1-dist)/(1-sigma)) ----------------
    for d1 in (2, 3, 4):
        for sig in (0.3, 0.7, 0.9, 0.99, 0.999):
            e = np.zeros(d1); e[0] = 1
            def obj(x):
                Rf = x[:d1 * d1].reshape(d1, d1); L1d = Rf @ Rf.T
                l2d = x[d1 * d1] ** 2; frac = min(1.0, 1.02 / (1 + np.exp(-np.clip(x[1 + d1 * d1], -50, 50))))
                if np.allclose(L1d, 0) and l2d == 0: return 0
                L1, l2 = to_boundary(sig, e, L1d, l2d, frac)
                return -dist_of(sig, e, L1, l2)[0]
            best = 0
            for st in range(N2):
                x0 = rng.standard_normal(2 + d1 * d1)
                r = minimize(obj, x0, method='Nelder-Mead', options=dict(maxiter=3000, xatol=1e-10, fatol=1e-13))
                best = max(best, -r.fun)
            print(f"Part 2 adversarial d1={d1} sigma={sig}: {N2} Nelder-Mead runs, max dist = {best:.9f}, "
                  f"(1-dist)/(1-sigma) = {(1 - best) / (1 - sig):.4f}")
    # ---------------- Part 4b: exact identities ----------------
    ok1 = ok2 = True
    for sn in range(1, 12):
        for ln in range(0, 12):
            s = Fr(sn, 12); l = Fr(ln, 11) / (1 + s)          # l in [0, 1/(1+s)]
            f = s * (1 - (1 - s) * l) ** 2 + s * (1 - s) * l * (1 - (1 + s) * l) / (1 - s + s * s * l)
            y = (1 + s) * l; p = (1 - s) / (1 + s)
            Phi = s * (1 + p * y) ** 2 + s * y * (1 - y) * (1 - s) / (1 - s * s + s * s * y)
            ok1 &= (Phi - f == 4 * s * (1 - s) * l)
            ok2 &= (1 - Phi == (1 - s) ** 2 * ((1 + s) - s * y) ** 3 / ((1 + s) ** 2 * (1 - s * s + s * s * y)))
    print(f"Part 4b: f = Phi_R1 - 4s(1-s)l1 exact on 132 rational points: {ok1}; cube identity 1-Phi exact: {ok2}")
    # end values numerically on a fine grid
    w = 0
    for s in np.linspace(1e-6, 1 - 1e-9, 2001):
        l = np.linspace(0, 1 / (1 + s), 2001)
        f = s * (1 - (1 - s) * l) ** 2 + s * (1 - s) * l * (1 - (1 + s) * l) / (1 - s + s * s * l)
        w = max(w, f.max())
    print(f"Part 4c: max end-value f(l1) over grid = {w:.12f} (<1 expected)")
