"""Float exploration (NOT a certificate) at S12=S13=1, C0=1/2 bit:
(1) 2-D power/relay-rate time-sharing of Gaussian CF  -> no gain (0.6315172);
(2) Q decoded at relay+destination, X|Q ~ N(mu_q,P_q), per-q Gaussian CF, K=2,3 -> on-off optimum 0.6328802;
(3) plain CF (relay does not decode Q) with on-off Gaussian input -> no gain.
Run: python3 rpc_search.py  (about 3 minutes)."""
import numpy as np
from scipy.optimize import minimize
LN2 = np.log(2); c0 = 0.5 * LN2
y = np.linspace(-14, 14, 8001); dy = y[1] - y[0]
def IQ(p, mu, v):
    d = np.array([np.exp(-(y - m) ** 2 / (2 * vv)) / np.sqrt(2 * np.pi * vv) for m, vv in zip(mu, v)])
    mix = p @ d
    with np.errstate(divide='ignore', invalid='ignore'):
        t = np.where(d > 1e-300, d * np.log(d / mix), 0)
    return float((p @ t).sum() * dy)
def Rcf(P, c0b):
    S23 = 2 ** (2 * c0b) - 1; S = P
    return 0.5 * np.log2(1 + S + S * (S + 1) * S23 / (S + (S + 1) * (S23 + 1)))
# (1) 2-D time sharing
def f_ts(z):
    lam = 0.001 + 0.998 / (1 + np.exp(-z[0])); a = 1 / (1 + np.exp(-z[1])); b = 1 / (1 + np.exp(-z[2]))
    return -(lam * Rcf(a / lam, 0.5 * b / lam) + (1 - lam) * Rcf((1 - a) / (1 - lam), 0.5 * (1 - b) / (1 - lam)))
rng = np.random.default_rng(0); best = 0
for _ in range(100):
    r = minimize(f_ts, rng.normal(size=3) * 3, method='Nelder-Mead', options={'xatol': 1e-10, 'fatol': 1e-13})
    best = max(best, -r.fun)
print("(1) CF", Rcf(1, .5), " best 2-D time-sharing", best)
# (2) Q decoded at both, per-q CF
def A(P, s2): return 0.5 * np.log(1 + P + P / (1 + s2))
def B(P, s2): return 0.5 * np.log(1 + P) - 0.5 * np.log1p(1 / s2)
def unpack(z, K):
    p = np.exp(np.clip(z[:K], -50, 50)); p /= p.sum()
    e = np.exp(np.clip(z[K:2 * K], -60, 60)); mu = z[2 * K:3 * K].copy(); mu -= p @ mu
    tot = p @ (e + mu ** 2); e /= tot; mu /= np.sqrt(tot)
    s2 = np.exp(np.clip(z[3 * K:4 * K], -60, 60)); return p, e, mu, s2
def rate2(z, K):
    p, e, mu, s2 = unpack(z, K)
    return (IQ(p, mu, 1 + e) + min(p @ A(e, s2), c0 + p @ B(e, s2))) / LN2
for K in (2, 3):
    best = 0; rng = np.random.default_rng(K)
    for _ in range(40):
        r = minimize(lambda z: -rate2(z, K), rng.normal(size=4 * K) * 1.5, method='Nelder-Mead',
                     options={'maxiter': 20000, 'xatol': 1e-9, 'fatol': 1e-12})
        if -r.fun > best: best = -r.fun; bz = r.x
    p, e, mu, s2 = unpack(bz, K)
    print(f"(2) K={K}: {best:.7f} bits; p={p}, P={e}, mu={mu}, s2={s2}")
# (3) plain CF with on-off input
def rate3(z):
    p = 1 / (1 + np.exp(-z[0])); P = 1 / p; s2 = np.exp(z[1]); g = 1 + 1 / (1 + s2)
    r1 = IQ(np.array([1 - p, p]), [0, 0], [1, 1 + P * g]) + p * 0.5 * np.log(1 + P * g)
    r2 = IQ(np.array([1 - p, p]), [0, 0], [1, 1 + P]) + p * 0.5 * np.log(1 + P) + c0 - 0.5 * np.log1p(1 / s2)
    return min(r1, r2) / LN2
best = 0; rng = np.random.default_rng(5)
for _ in range(40):
    r = minimize(lambda z: -rate3(z), rng.normal(size=2) * 2, method='Nelder-Mead', options={'xatol': 1e-10, 'fatol': 1e-13})
    best = max(best, -r.fun)
print("(3) plain CF, on-off input:", best)
