"""Numerical exploration (numpy/scipy, floating point; NOT certified) for
the asymmetric hybrid scheme of the manuscript (Section IV, Theorem 2):
 (a) best asymmetric Gaussian hybrid (MLK, one scalar auxiliary per user, unequal powers with
     role-swap time sharing) versus the outer bound F(t*) inside the open band
     p_unc(r) < p < p_q(r) = 2/((1+r)^2(1-r)) - 1/2;
 (b) small-correlation slopes (D0 - D)/r for the symmetric VQ scheme (LT Cor. IV.4), and for
     the asymmetric scheme started at 'user 2 uncoded, user 1 vector-quantised', versus the
     outer-bound slope D0(1-D0)/2, D0 = 1/sqrt(1+2p).
Objective = (D1+D2)/2 (role swap), constraints = the three MLK conditions.
Run: python3 numeric_open_band.py   (about 2-4 minutes)
"""
import numpy as np
from scipy.optimize import minimize, brentq

def Fstar(p, r):
    a, b = 1 + r, 1 - r; C = a*(1 + 2*p)
    ts = max(1.0, C/(r + np.sqrt(a*C/b)))
    return 0.5*(a*ts/(C - r*ts) + b/ts)

def ev(r, q1, c1, d1, q2, c2, d2):
    # basis (S1,S2,W1,W2,Z) as combinations of iid N(0,1)
    L = np.zeros((5, 5)); L[0, 0] = 1; L[1, 0] = r; L[1, 1] = np.sqrt(1 - r*r); L[2, 2] = L[3, 3] = L[4, 4] = 1
    S1, S2, W1, W2, Z = L
    U1 = np.sqrt(q1)*S1 + W1; U2 = np.sqrt(q2)*S2 + W2
    Y = c1*S1 + c2*S2 + d1*W1 + d2*W2 + Z
    def cc(X, O):
        X, O = np.array(X), np.array(O); Sxo = X @ O.T
        return X @ X.T - Sxo @ np.linalg.solve(O @ O.T, Sxo.T)
    E = cc([S1, S2], [U1, U2, Y])
    ld = lambda M: np.linalg.slogdet(np.atleast_2d(M))[1]
    return 0.5*(E[0, 0] + E[1, 1]), ld(cc([U1, U2], [Y])), ld(cc([U1], [U2, Y])), ld(cc([U2], [U1, Y]))

def best_asym(p, r, starts):
    def unpack(x):
        l1, t1, l2, t2, dl = x; dl = np.clip(dl, -p, p); p1, p2 = p + dl, p - dl
        return (np.exp(np.clip(l1, -30, 30)), np.sqrt(p1)*np.cos(t1), np.sqrt(p1)*np.sin(t1),
                np.exp(np.clip(l2, -30, 30)), np.sqrt(p2)*np.cos(t2), np.sqrt(p2)*np.sin(t2))
    f = lambda x: ev(r, *unpack(x))[0]
    cons = [{'type': 'ineq', 'fun': (lambda x, i=i: -ev(r, *unpack(x))[1 + i])} for i in range(3)]
    best = None
    for x0 in starts:
        try:
            res = minimize(f, x0, method='SLSQP', constraints=cons, options={'ftol': 1e-15, 'maxiter': 3000})
        except Exception:
            continue
        if np.isfinite(res.fun) and max(ev(r, *unpack(res.x))[1:]) <= 1e-11:
            if best is None or res.fun < best:
                best = res.fun
    return best

def starts(p, n, seed):
    rng = np.random.default_rng(seed); D0 = 1/np.sqrt(1 + 2*p); p2 = np.sqrt(1 + 2*p) - 1; q1 = 1/D0 - 1
    S = [np.array([np.log(q1), np.arctan(1/np.sqrt(q1)), -20, 0.0, p - p2])]
    for _ in range(n):
        S.append(np.array([rng.normal(0, 1.5), rng.uniform(-np.pi, np.pi), rng.normal(0, 1.5),
                           rng.uniform(-np.pi, np.pi), rng.uniform(-p, p)*0.9]))
    return S

def Dvq(p, r):
    a, b = 1 + r, 1 - r
    q = brentq(lambda q: (1 + a*q)*(1 + b*q) - (1 + 2*p*(1 + r*q/(1 + q))), 0, 1e6)
    return (1 + a*b*q)/((1 + a*q)*(1 + b*q))

if __name__ == "__main__":
    print("(a) band points: F(t*) vs best asymmetric Gaussian hybrid found (multi-start SLSQP)")
    for r, p in [(0.5, 1.0), (0.5, 1.2), (0.1, 0.5), (0.1, 1.0), (0.05, 0.464)]:
        pq = 2/((1 + r)**2*(1 - r)) - 0.5
        A = best_asym(p, r, starts(p, 40, 3)); F = Fstar(p, r)
        print(f"  r={r} p={p} (p_q={pq:.4f})  F={F:.9f}  best_asym={A:.9f}  gap={A - F:.2e}")
    print("(b) small-r slopes at p=0.5")
    p = 0.5; D0 = 1/np.sqrt(1 + 2*p); sF = D0*(1 - D0)/2
    p2 = np.sqrt(1 + 2*p) - 1; p1 = 2*p - p2; sA = D0**3*np.sqrt(p1*p2*(1 - D0))
    print(f"  outer-bound slope sF={sF:.6f}  VQ slope sF(1-D0^2)={sF*(1 - D0**2):.6f}  corner formula sA={sA:.6f}")
    for r in [1e-2, 1e-3, 1e-4]:
        A = best_asym(p, r, starts(p, 4, 1))
        print(f"  r={r:g}: (D0-F)/r={(D0 - Fstar(p, r))/r:.6f}  (D0-D_VQ)/r={(D0 - Dvq(p, r))/r:.6f}  (D0-D_asym)/r={(D0 - A)/r:.6f}")
