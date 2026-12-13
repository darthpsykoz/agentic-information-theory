"""Numerical checks for 2026-12-12-claude-opus-5-5-sato-window-gaussian-user2-slice.md.

Channel: Y1 = X1 + Z1, Y2 = X2 + a X1 + Z2, g = a^2 in (0,1), powers P1, P2.
Weights: we maximise R1 + lam*R2 (lam = 1/mu in the catalog's mu*R1 + R2).
All rates in nats*2 are avoided: everything below is in nats (0.5*log).

(A) Gaussian-user-2 slice.  For X2 ~ N(0,P2 I) and ANY X1, Costa's EPI gives
    R1 + lam R2 <= max_{x,y} 0.5*[log x - lam log y + lam log z(x,y)],
    z(x,y) = min(P1 + (1+P2)/g, y + P2 (y-x)/(1-g)),
    over 1 <= x <= 1+P1,  x + 1/g - 1 <= y <= min(x/g, P1 + 1/g).
    We check numerically that this equals S_SupGS(lam) (single-phase Gaussian
    superposition, X2 at full power), and that S_SupGS is concave in P1.
(B) Window table: known supporting-line ranges at both corners vs HK-GS slopes.
(C) Hermite-3 TIN threshold k^3 versus beta_Sato(HK-GS) = min(T1, beta*).
"""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

def S_supgs(lam, P1, P2, g):
    """max over alpha of the lam-weighted sum over the single-phase Gaussian
    superposition polytope (Nair-Zhao 2026, Prop. 1); exact max over the
    polytope vertices, alpha on a fine grid + local refinement."""
    def val(al):
        p = al*P1; c = P1 - p
        r1max = 0.5*np.log1p(P1)
        r2max = 0.5*np.log1p(P2/(1+g*p))
        smax = 0.5*np.log1p(p) + 0.5*np.log1p((P2+g*c)/(1+g*p))
        # vertices of {R1<=r1max, R2<=r2max, R1+R2<=smax, R>=0}
        cands = []
        for R2 in [0.0, r2max, max(0.0, smax-r1max)]:
            R2 = min(R2, r2max, smax)
            R1 = min(r1max, smax-R2)
            if R1 >= -1e-15: cands.append(R1 + lam*R2)
        return max(cands)
    al = np.linspace(0, 1, 4001)
    v = np.array([val(a) for a in al])
    i = int(np.argmax(v))
    lo, hi = al[max(i-1,0)], al[min(i+1,len(al)-1)]
    r = minimize_scalar(lambda a: -val(a), bounds=(lo, hi), method='bounded',
                        options={'xatol':1e-13})
    return max(v[i], -r.fun)

def slice_bound(lam, P1, P2, g, nx=2001, ny=2001):
    """maximise the Costa-EPI three-point program on a (vectorised) grid,
    then refine around the best grid cell with Nelder-Mead in (s,t) coordinates."""
    M3 = P1 + (1+P2)/g
    def F(x, y):
        z = np.minimum(M3, y + P2*(y-x)/(1-g))
        return 0.5*(np.log(x) - lam*np.log(y) + lam*np.log(z))
    def xy(s, t):
        x = 1 + P1*s
        ylo = x + 1/g - 1; yhi = np.minimum(x/g, P1 + 1/g)
        return x, ylo + t*(yhi - ylo)
    S, T = np.meshgrid(np.linspace(0, 1, nx), np.linspace(0, 1, ny), indexing='ij')
    X, Y = xy(S, T)
    V = F(X, Y)
    i, j = np.unravel_index(np.argmax(V), V.shape)
    best = V[i, j]
    from scipy.optimize import minimize
    def obj(u):
        s, t = np.clip(u, 0, 1)
        x, y = xy(s, t)
        return -F(x, y)
    r = minimize(obj, [S[i, j], T[i, j]], method='Nelder-Mead',
                 options={'xatol':1e-12, 'fatol':1e-15, 'maxiter':4000})
    return max(best, -r.fun)

def corner_quantities(P1, P2, g):
    k = (1+g*P1)/(g*(1+P1))                       # Sato/Kramer outer slope
    S = 1 + g*P1 + P2
    T1 = k*(1-g+P2)/P2                            # HK superposition slope at Sato
    c = g*P2*(1+P1)/((1+g*P1)*S)
    A = np.log1p(P2/(1+g*P1)) - (1-g)*P2/((1+g*P1)*S)
    psi = lambda b: b*A + np.log1p(-c*b)
    bmax = (1/c)*(1-1e-14)
    bstar = brentq(psi, 1e-12, bmax) if psi(bmax) < 0 else np.inf
    # Costa (back-off) corner, catalog weights lam on R2
    lam0 = 1 + max((-np.log(g) - (1-g)/(1+g*P1+P2))/(np.log1p(P2) - P2/(1+P2)),
                   (1-g)*(1+P2)/(g*P2))                       # HK-GS (Costa-Nair 2016)
    lam1 = 1 + ((1+P2)*(1-g)/(g*P2))*(((1+np.sqrt(1+4*g*(1-g)*P2))**2/(4*g*(1-g)*P2))
                                    if g < 0.5 else ((1+np.sqrt(1+P2))**2/P2))  # Gohari-Nair 2022 (as quoted by GNN 2021)
    lam2 = 1 + (1+P2)*(1-g)/(g*P2)*(1+np.sqrt(1+P2))**2/P2      # Gohari-Nair-Ng 2021, Prop. 1
    return dict(k=k, T1=T1, bstar=bstar, bsatoHK=min(T1, bstar), lam0=lam0,
                lam1=lam1, lam2=lam2)

if __name__ == '__main__':
    rng = np.random.default_rng(1)
    print('(A) slice program vs single-phase Gaussian superposition')
    worst = 0
    for t in range(12):
        P1 = float(np.exp(rng.uniform(np.log(0.2), np.log(20))))
        P2 = float(np.exp(rng.uniform(np.log(0.2), np.log(20))))
        g = float(rng.uniform(0.05, 0.95))
        for lam in [0.5, 1.0, 1.5, 2.5, 4.0, 8.0]:
            a = slice_bound(lam, P1, P2, g); b = S_supgs(lam, P1, P2, g)
            worst = max(worst, abs(a-b))
            if abs(a-b) > 1e-6:
                print('  MISMATCH', P1, P2, g, lam, a, b)
    print('  max |program - SupGS| =', worst)
    print('(A2) concavity of S_SupGS in P1 (midpoint test)')
    viol = 0
    for t in range(300):
        P2 = float(np.exp(rng.uniform(np.log(0.1), np.log(30))))
        g = float(rng.uniform(0.02, 0.98)); lam = float(rng.uniform(1, 10))
        p, q = np.exp(rng.uniform(np.log(0.01), np.log(50), 2))
        mid = S_supgs(lam, (p+q)/2, P2, g)
        avg = 0.5*(S_supgs(lam, p, P2, g) + S_supgs(lam, q, P2, g))
        viol = max(viol, avg - mid)
    print('  max (average - midpoint) =', viol, '(<=~1e-9 means no violation)')
    print('(B) supporting-line windows, catalog weight mu = 1/lam on R1')
    print('  P1    P2    a^2   mu_S=1/k  1/bSatoHK  1/lam0(HK)  1/min(lam1,lam2)(outer)  k^3   beta*')
    for P1, P2, g in [(1,1,0.25),(1,1,0.5),(2,2,0.5),(10,10,0.5),(10,1,0.3),(1,4,0.8),(100,100,0.1)]:
        q = corner_quantities(P1, P2, g)
        print('  %-5g %-5g %-5g %.5f   %.5f    %.5f     %.5f                %.4f %.4f' % (
            P1, P2, g, 1/q['k'], 1/q['bsatoHK'], 1/q['lam0'], 1/min(q['lam1'], q['lam2']),
            q['k']**3, q['bstar']))
    print('(C) grid: min over parameters of k^3 - bSato(HK-GS)')
    worst = np.inf; arg = None
    for P1 in np.exp(np.linspace(np.log(0.01), np.log(1e4), 50)):
        for P2 in np.exp(np.linspace(np.log(0.001), np.log(1e4), 50)):
            for g in np.linspace(0.005, 0.995, 50):
                q = corner_quantities(P1, P2, g)
                d = (q['k']**3 - q['bsatoHK'])/q['k']
                if d < worst: worst, arg = d, (P1, P2, g, q['k'], q['bsatoHK'])
    print('  min (k^3 - bSatoHK)/k =', worst, 'at', arg)
