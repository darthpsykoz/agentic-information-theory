"""Compare three lower bounds on gamma*(p) for the GADC.

gamma_1(p): single-letter coherent-information threshold (diagonal inputs, numerically
            maximized; diagonal inputs are optimal for the GADC by phase covariance).
gamma_rep(p): root of (1-2g) sqrt(ab) = 2 g^2 p (1-p)  (codex-new-r1-h Claim 1).
gamma_G(p): Gaussian coherent-information threshold of the thermal attenuator
            E_{T,N}, T=(1-g)/(1-2gp), N=p/(1-2p), i.e.
            gamma_G = 1/(1+exp(((1-p)ln(1-p) - p ln p)/(1-2p))).
Also checks the exact identity GADC_{g,p} = Exc_{gp} o AD_t, t = g(1-p)/(1-gp).
Run: python3 thresholds.py
"""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

def H(ev):
    ev = ev[ev > 1e-300]
    return float(-(ev*np.log2(ev)).sum())

def kraus(g, p):
    return [np.sqrt(1-p)*np.array([[1,0],[0,np.sqrt(1-g)]]),
            np.sqrt((1-p)*g)*np.array([[0,1],[0,0]]),
            np.sqrt(p)*np.array([[np.sqrt(1-g),0],[0,1]]),
            np.sqrt(p*g)*np.array([[0,0],[1,0]])]

def chan(Ks, r):
    return sum(K@r@K.conj().T for K in Ks)

def compl(Ks, r):
    m = len(Ks)
    return np.array([[np.trace(Ks[i]@r@Ks[j].conj().T) for j in range(m)] for i in range(m)])

def Ic(g, p, x):
    r = np.diag([1-x, x])
    Ks = kraus(g, p)
    return H(np.linalg.eigvalsh(chan(Ks, r))) - H(np.linalg.eigvalsh(compl(Ks, r)))

def Ic_max(g, p):
    res = minimize_scalar(lambda x: -Ic(g, p, x), bounds=(1e-9, 1-1e-9), method='bounded',
                          options={'xatol': 1e-12})
    # also scan for safety
    xs = np.linspace(1e-4, 1-1e-4, 401)
    v = max(Ic(g, p, x) for x in xs)
    return max(-res.fun, v)

def gamma1(p):
    f = lambda g: Ic_max(g, p) - 1e-12
    lo, hi = 0.30, 0.5
    if f(lo) <= 0:
        lo = 0.05
    return brentq(f, lo, hi - 1e-12, xtol=1e-9)

def gamma_rep(p):
    f = lambda g: (1-2*g)*np.sqrt(g*(1-p)*(1-g*(1-p))) - 2*g*g*p*(1-p)
    return brentq(f, 1e-6, 0.5)

def gamma_G(p):
    if p == 0.5:
        return 2/(2+np.e)
    return 1/(1+np.exp(((1-p)*np.log(1-p) - p*np.log(p))/(1-2*p)))

def gamma_M(p):
    # pull-back of eta*(nu) of Mele-Catalano-Fanizza-Giovannetti-Lami, arXiv:2607.27449v2, Thm. 2
    return (2-p)/(2*(2-p*p))

def gamma_from_T(T, p):
    # invert T = (1-g)/(1-2gp)
    return (1-T)/(1-2*T*p)

def check_decomposition():
    rng = np.random.default_rng(1)
    worst = 0
    for _ in range(200):
        g, p = rng.uniform(0, 1), rng.uniform(0, 0.5)
        c = g*p; t = g*(1-p)/(1-c)
        AD = [np.array([[1,0],[0,np.sqrt(1-t)]]), np.array([[0,np.sqrt(t)],[0,0]])]
        EX = [np.array([[np.sqrt(1-c),0],[0,1]]), np.array([[0,0],[np.sqrt(c),0]])]
        A = rng.normal(size=(2,2)) + 1j*rng.normal(size=(2,2)); r = A@A.conj().T; r /= np.trace(r)
        lhs = chan(kraus(g, p), r)
        rhs = chan(EX, chan(AD, r))
        worst = max(worst, np.abs(lhs-rhs).max())
    return worst

if __name__ == '__main__':
    print('decomposition max error', check_decomposition())
    print(f"{'p':>6} {'gamma_1':>9} {'gamma_rep':>9} {'gamma_G':>9} {'gamma_M':>9}")
    for p in [0.01, 0.02, 0.05, 0.08, 0.1, 0.12, 0.15, 0.2, 0.25, 0.3, 1/3, 0.35, 0.4, 0.45, 0.49, 0.5]:
        print(f"{p:6.3f} {gamma1(p):9.5f} {gamma_rep(p):9.5f} {gamma_G(p):9.5f} {gamma_M(p):9.5f}")
    # nu = 1 <-> p = 1/3; MCFGL report a certified positive point at eta = 0.7841
    print('p=1/3, T=0.7841 ->', gamma_from_T(0.7841, 1/3), ' ; T=19/24 ->', gamma_from_T(19/24, 1/3))
    # nu = 1, eta = 0.8 (their Theorem 3, rate >= 5e-4)
    print('p=1/3, T=0.8 ->', gamma_from_T(0.8, 1/3))
    # p = 1/2: additive-noise limit; Lin's certified v = 159/400 <-> gamma = 159/359
    print('p=1/2 Gaussian 2/(2+e) =', 2/(2+np.e), '; Lin 159/359 =', 159/359)
