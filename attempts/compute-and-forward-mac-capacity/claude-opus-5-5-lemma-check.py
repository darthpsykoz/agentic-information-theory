"""Scalar (n=1) sanity check of the deficit lemma (Claim 3) of
attempts/compute-and-forward-mac-capacity/2026-12-12-claude-opus-5-5-tangent-and-refined-converse.md

Lemma: X1, X2 independent, E X_i^2 <= P, a=1+t, b=1-t, r=1-b^2, 0<=zeta<r,
a^2 - zeta <= b^2 (1+P), K=(a^2-zeta)/(r-zeta).  With e_i = h(G_B) - h(X_i+Z),
    h(G_V) - h(aX1+bX2+Z) <= e1 + K e2,   V = 1+(a^2+b^2)P, B = 1+P.
We test random finite-support zero-mean inputs (lemma is dimension-free; n=1
is only a sanity check, not a proof).  Seed and parameters fixed.
"""
import numpy as np
rng = np.random.default_rng(20261212)
y = np.linspace(-60, 60, 60001); dy = y[1]-y[0]
phi = lambda x: np.exp(-x**2/2)/np.sqrt(2*np.pi)
def h_mix(pts, w):                 # entropy of sum_j w_j N(pts_j, 1)
    if len(pts) <= 60:
        p = np.zeros_like(y)
        for c, wj in zip(pts, w):
            p += wj*phi(y-c)
    else:                          # linear binning + FFT convolution (fast path)
        m = np.zeros_like(y)
        u = (np.asarray(pts)-y[0])/dy; i = np.floor(u).astype(int); fr = u-i
        np.add.at(m, i, np.asarray(w)*(1-fr)); np.add.at(m, i+1, np.asarray(w)*fr)
        k = phi(y-y[len(y)//2])*dy
        L = 2*len(y)
        p = np.fft.irfft(np.fft.rfft(m, L)*np.fft.rfft(k, L), L)[len(y)//2:len(y)//2+len(y)]/dy
    p = np.maximum(p, 1e-300)
    return -np.sum(p*np.log(p))*dy
hG = lambda v: 0.5*np.log(2*np.pi*np.e*v)
def rand_input(P):
    m = rng.integers(1, 6); x = rng.normal(size=m)*rng.uniform(0.2, 3)
    w = rng.dirichlet(np.ones(m)); x -= np.dot(w, x)
    s = np.dot(w, x*x)
    if s > 0:
        x *= np.sqrt(P*rng.uniform(0.3, 1.0)/s)
    return x, w
worst = np.inf
for trial in range(400):
    P = rng.choice([0.25, 0.5, 1.0, 2.0])
    B = 1+P
    tmax = None
    t = rng.uniform(0.01, 0.4); a, b = 1+t, 1-t; r = 1-b*b
    zmin = max(0.0, a*a-b*b*B)
    if zmin >= r:
        continue
    z = rng.uniform(zmin, zmin+0.9*(r-zmin)); K = (a*a-z)/(r-z)
    x1, w1 = rand_input(P); x2, w2 = rand_input(P)
    e1 = hG(B)-h_mix(x1, w1); e2 = hG(B)-h_mix(x2, w2)
    pts = (a*x1[:, None]+b*x2[None, :]).ravel(); w = (w1[:, None]*w2[None, :]).ravel()
    V = 1+(a*a+b*b)*P
    lhs = hG(V)-h_mix(pts, w); rhs = e1+K*e2
    worst = min(worst, rhs-lhs)
print("min over trials of (rhs - lhs) =", worst, "(must be >= 0 up to quadrature error)")

# Adversarial family: lattice-like inputs X_i = D*k with discretized Gaussian
# weights (variance P), at admissible t with zeta = 0.
worst2 = (np.inf, None)
for P in [0.25, 0.5, 1.0, 2.0, 4.0]:
    B = 1+P
    for t in np.linspace(0.005, 0.6, 25):
        a, b = 1+t, 1-t; r = 1-b*b
        if a*a > b*b*B:
            break
        K = a*a/r; V = 1+(a*a+b*b)*P
        for D1 in [0.3, 0.7, 1.0, 1.5, 2.0, 3.0]:
            for D2 in [0.3, 1.0, 2.0, 3.0]:
                xs = []
                for D in (D1, D2):
                    k = np.arange(-int(6*np.sqrt(P)/D)-1, int(6*np.sqrt(P)/D)+2)
                    x = D*k; w = np.exp(-x**2/(2*P)); w /= w.sum()
                    s = np.sqrt(P/np.dot(w, x*x))
                    x = x*min(s, 3.0); xs.append((x, w))   # power <= P always
                (x1, w1), (x2, w2) = xs
                e1 = hG(B)-h_mix(x1, w1); e2 = hG(B)-h_mix(x2, w2)
                pts = (a*x1[:, None]+b*x2[None, :]).ravel(); w = (w1[:, None]*w2[None, :]).ravel()
                lhs = hG(V)-h_mix(pts, w); rhs = e1+K*e2
                if rhs-lhs < worst2[0]:
                    worst2 = (rhs-lhs, (P, round(t, 4), D1, D2, lhs, rhs))
print("lattice-like family: min (rhs-lhs) =", worst2)
