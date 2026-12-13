"""Explicit low-dimensional bounds for the discrete-time Wiener phase-noise channel
Y_k = X_k e^{j Theta_k} + Z_k, Z ~ CN(0,1), Theta_k = Theta_{k-1} + W_k, W ~ N(0, s2).

All quantities in nats internally.

U(P,s2): duality bound on the one-step genie G_1 (memoryless channel with phase
         noise e^{jW} and known previous phase), Gamma(alpha, beta) output law on
         |Y|^2, Lagrange multiplier lambda = c + 1/beta:
   U = min_{alpha>0, c>=0} [ -1 + lnGamma(alpha) + alpha ln((1+P)/alpha) + alpha + cP
         + sup_{s>=0} ( -(alpha-1)(ln s + E1(s)) - K(s) - c s ) ]
   K(s) = I(e^{jW}; sqrt(s) e^{jW} + Z).
L1(P,s2): one-step-lookback rate of i.i.d. CN(0,P) input:
   L1 = ln(1+P) - Lambda,  Lambda = I(A_2; Y_2 | X_1, X_2, Y_1).
Both are estimated here by Monte Carlo with an inner deterministic quadrature
over W.  This is numerical evidence, not interval arithmetic.
"""
import numpy as np
from scipy.special import i0e, gammaln, exp1, logsumexp

def _wgrid(s2, kmax):
    """Quadrature nodes/log-weights for W ~ N(0,s2) acting on 2pi-periodic
    integrands whose features have width >= 1/sqrt(kmax)."""
    sig = np.sqrt(s2)
    feat = 1.0 / np.sqrt(max(kmax, 1e-12))
    if 8 * sig < np.pi:
        h = min(sig, feat) / 4.0
        G = int(np.clip(np.ceil(16 * sig / h), 64, 40000))
        w = np.linspace(-8 * sig, 8 * sig, G)
        lw = -w**2 / (2 * s2)
    else:
        h = feat / 4.0
        G = int(np.clip(np.ceil(2 * np.pi / h), 64, 40000))
        w = np.linspace(-np.pi, np.pi, G, endpoint=False)
        ks = np.arange(-6, 7)
        lw = logsumexp(-(w[:, None] + 2 * np.pi * ks[None, :])**2 / (2 * s2), axis=1)
    lw = lw - logsumexp(lw)
    return w, lw

def log_EW_exp_kcos(kap, delta, s2, chunk=256):
    """ln E_W[exp(kap cos(delta - W))] for arrays kap, delta."""
    out = np.empty_like(kap)
    order = np.argsort(kap)
    for i in range(0, len(kap), chunk):
        idx = order[i:i + chunk]
        w, lw = _wgrid(s2, kap[idx].max())
        k = kap[idx][:, None]
        out[idx] = logsumexp(lw[None, :] + k * np.cos(delta[idx][:, None] - w[None, :]), axis=1)
    return out

def log_pred(k1, k2, delta, s2, chunk=256):
    """ln E_W[ I0(|k1 + k2 e^{j(delta-W)}|) ] - ln I0(k1)."""
    out = np.empty_like(k1)
    order = np.argsort(np.maximum(k1, k2))
    for i in range(0, len(k1), chunk):
        idx = order[i:i + chunk]
        w, lw = _wgrid(s2, max(k1[idx].max(), k2[idx].max()))
        R = np.abs(k1[idx][:, None] + k2[idx][:, None] * np.exp(1j * (delta[idx][:, None] - w[None, :])))
        val = np.log(i0e(R)) + R
        out[idx] = logsumexp(lw[None, :] + val, axis=1) - (np.log(i0e(k1[idx])) + k1[idx])
    return out

def K_of_s(svals, s2, N=4000, seed=1):
    """MC estimate of K(s) on a grid (common random numbers)."""
    rng = np.random.default_rng(seed)
    W0 = rng.normal(0, np.sqrt(s2), N)
    Z = (rng.normal(size=N) + 1j * rng.normal(size=N)) / np.sqrt(2)
    res = []
    for s in svals:
        if s == 0:
            res.append(0.0); continue
        Y = np.sqrt(s) * np.exp(1j * W0) + Z
        kap = 2 * np.sqrt(s) * np.abs(Y)
        lE = log_EW_exp_kcos(kap, np.angle(Y), s2)
        # ln p(Y|A) - ln p(Y) = -|Z|^2 + |Y|^2 + s - lnE
        res.append(np.mean(-np.abs(Z)**2 + np.abs(Y)**2 + s - lE))
    return np.array(res)

def J_of_s(svals, N=4000, seed=1):
    rng = np.random.default_rng(seed)
    Z = (rng.normal(size=N) + 1j * rng.normal(size=N)) / np.sqrt(2)
    res = []
    for s in svals:
        if s == 0:
            res.append(0.0); continue
        Y = np.sqrt(s) + Z
        kap = 2 * np.sqrt(s) * np.abs(Y)
        res.append(np.mean(-np.abs(Z)**2 + np.abs(Y)**2 + s - (np.log(i0e(kap)) + kap)))
    return np.array(res)

def Lambda1(P, s2, N=40000, seed=2):
    rng = np.random.default_rng(seed)
    T1 = rng.exponential(P, N); T2 = rng.exponential(P, N)
    W = rng.normal(0, np.sqrt(s2), N)
    Z1 = (rng.normal(size=N) + 1j * rng.normal(size=N)) / np.sqrt(2)
    Z2 = (rng.normal(size=N) + 1j * rng.normal(size=N)) / np.sqrt(2)
    Y1 = np.sqrt(T1) + Z1
    Y2 = np.sqrt(T2) * np.exp(1j * W) + Z2
    k1 = 2 * np.sqrt(T1) * np.abs(Y1); k2 = 2 * np.sqrt(T2) * np.abs(Y2)
    d = np.angle(Y2) - np.angle(Y1)
    lp = log_pred(k1, k2, d, s2)
    vals = -np.abs(Z2)**2 + np.abs(Y2)**2 + T2 - lp
    return vals.mean(), vals.std() / np.sqrt(N)

def U_dual(P, s2, N=4000):
    s = np.concatenate([[0.0], np.logspace(-3, np.log10(max(400 * P, 50)), 90)])
    K = K_of_s(s, s2, N=N)
    lnE = np.where(s > 0, np.log(np.maximum(s, 1e-300)) + exp1(np.maximum(s, 1e-300)), -np.euler_gamma)
    best = np.inf; arg = None
    for a in np.linspace(0.3, 1.5, 49):
        for c in np.concatenate([[0.0], np.logspace(-5, 1, 40) / max(P, 1e-3)]):
            sup = np.max(-(a - 1) * lnE - K - c * s)
            # guard: tail as s -> inf needs c>0 or a>=1/2 (K ~ 1/2 ln s)
            if c == 0 and a < 0.5:
                continue
            v = -1 + gammaln(a) + a * np.log((1 + P) / a) + a + c * P + sup
            if v < best:
                best, arg = v, (a, c)
    return best, arg

def K_quad(s, s2, nr=1200, nphi=1200):
    """K(s) by a 2-D Riemann sum of -p ln p in polar coordinates; also returns total mass."""
    r = np.linspace(1e-6, np.sqrt(s) + 9, nr); dr = r[1] - r[0]
    phi = np.linspace(-np.pi, np.pi, nphi, endpoint=False); dphi = phi[1] - phi[0]
    w, lw = _wgrid(s2, 2 * np.sqrt(s) * (np.sqrt(s) + 9))
    R, _ = np.meshgrid(r, phi, indexing='ij')
    lE = np.empty_like(R)
    for i in range(nr):
        lE[i] = logsumexp(lw[None, :] + 2 * np.sqrt(s) * r[i] * np.cos(phi[:, None] - w[None, :]), axis=1)
    lp = -np.log(np.pi) - R**2 - s + lE
    p = np.exp(lp)
    h = -np.sum(p * lp * R) * dr * dphi
    return h - np.log(np.pi * np.e), np.sum(p * R) * dr * dphi

if __name__ == "__main__":
    import sys, time
    LN2 = np.log(2)
    Ps = [0.1, 1, 10, 100, 1000, 10000]
    S2 = [1e-6, 1e-4, 1e-3, 1e-2, 1e-1, 1, 10]
    if len(sys.argv) > 1 and sys.argv[1] == "--kcheck":
        # deterministic 2-D polar quadrature of K(s) = h(Y) - ln(pi e) vs the MC estimator
        for s, s2 in [(10, 0.1), (10, 1.0), (100, 0.01)]:
            print(s, s2, K_quad(s, s2), K_of_s(np.array([float(s)]), s2, N=40000), flush=True)
        sys.exit(0)
    if len(sys.argv) > 1:
        Ps = [float(x) for x in sys.argv[1].split(',')]
    if len(sys.argv) > 2:
        S2 = [float(x) for x in sys.argv[2].split(',')]
    print("P s2  U[bits] L1[bits] gap[bits] Lam(se)[nats] alpha c  coh=log2(1+P)")
    for P in Ps:
        for s2 in S2:
            t = time.time()
            U, (a, c) = U_dual(P, s2)
            lam, se = Lambda1(P, s2)
            L = np.log1p(P) - lam
            print(f"{P:g} {s2:g} {U/LN2:.4f} {L/LN2:.4f} {(U-L)/LN2:.4f} {lam:.4f}({se:.4f}) {a:.3f} {c:.3g} {np.log2(1+P):.4f}  [{time.time()-t:.1f}s]", flush=True)
