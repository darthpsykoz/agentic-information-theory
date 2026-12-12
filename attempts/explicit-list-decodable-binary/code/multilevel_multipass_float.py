"""Floating-point (non-rigorous) exploration of the multilevel + multi-pass limit M(p).

Level [b,e] of the inner code (nested inner rates b < e), binary level rate R:
    Q(R;b,e) = R * int_{b+R}^{e} u(x)/(x-b)^2 dx,   u = h^{-1}(1-.)
Level is safe at radius p iff Q > p.  M(p) = sup over partitions 0=x_0<...<x_s<=1 of
sum_k R*(x_{k-1},x_k), R*(b,e) = sup{R : Q(R;b,e) > p}.  Computed by DP on a grid.
"""
import numpy as np, sys
from scipy.optimize import brentq
from scipy.integrate import quad


def h(t):
    t = np.clip(t, 1e-300, 0.5)
    return -t*np.log2(t) - (1-t)*np.log2(1-t)


_T = np.unique(np.clip(np.concatenate([np.linspace(0, 1e-6, 200, endpoint=False),
                                       np.logspace(-6, np.log10(0.5), 200000)]), 0, 0.5))
_C = 1 - h(_T)
_C[0] = 1.0
_Cr, _Tr = _C[::-1], _T[::-1]


def u(x):
    return np.interp(x, _Cr, _Tr)


def Q(R, b, e, K=2000):
    d = e - b
    if R >= d:
        return 0.0
    y = np.geomspace(R, d, K)
    return R*np.trapezoid(u(b+y)/y**2, y)


def Rstar(p, b, e):
    d = e - b
    lo, hi = 0.0, d
    if Q(1e-12*d + 1e-15, b, e) <= p:
        return 0.0
    for _ in range(50):
        mid = (lo+hi)/2
        if Q(mid, b, e) > p:
            lo = mid
        else:
            hi = mid
    return lo


def DP(p, G):
    xs = np.linspace(0, 1, G+1)
    V = np.zeros(G+1)
    arg = [None]*(G+1)
    for j in range(1, G+1):
        best, a = V[j-1], ('skip', j-1)
        for i in range(j):
            r = Rstar(p, xs[i], xs[j])
            if V[i] + r > best:
                best, a = V[i] + r, (i, r)
        V[j], arg[j] = best, a
    j, levels = G, []
    while j > 0:
        a = arg[j]
        if a[0] == 'skip':
            j = a[1]
            continue
        levels.append((xs[a[0]], xs[j], a[1]))
        j = a[0]
    return V[G], levels[::-1]


def RBZ(p):
    a = 1 - h(p)
    return a - p*quad(lambda x: 1/u(x), 0, a, limit=400)[0]


def RP(p):
    return brentq(lambda R: Q(R, 0, 1) - p, 1e-12, 1-1e-9)


if __name__ == '__main__':
    G = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    ps = [float(s) for s in sys.argv[2:]] or [0.01, 0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.45]
    for p in ps:
        M, lv = DP(p, G)
        cap = 1 - h(p)
        print(f"p={p} M={M:.5f} BZ={RBZ(p):.5f} P={RP(p):.5f} cap={cap:.5f} "
              f"M/cap={M/cap:.4f} levels={len(lv)}")
        print('   ', [(round(b, 3), round(e, 3), round(r, 4)) for b, e, r in lv])


# ---- two-phase profile: infinitely many thin levels on [0,b], one thick level [b,1] ----
def BZpart(p, b, K=4000):
    if b <= 0:
        return 0.0
    x = np.linspace(0, b, K)
    return np.trapezoid(1 - p/u(x), x)


def phi(p, b):
    return BZpart(p, b) + Rstar(p, b, 1.0)


def two_phase(p, n=200):
    a = 1 - float(h(p))
    bs = np.linspace(0, a, n+1)
    vals = [phi(p, b) for b in bs]
    i = int(np.argmax(vals))
    lo, hi = bs[max(i-1, 0)], bs[min(i+1, n)]
    for _ in range(40):
        m1, m2 = lo+(hi-lo)/3, hi-(hi-lo)/3
        if phi(p, m1) < phi(p, m2):
            lo = m1
        else:
            hi = m2
    b = (lo+hi)/2
    return phi(p, b), b


def split_slope(p, K=20000):
    """phi'(0) = (1-2p) + dR*/db at b=0 (implicit differentiation of Q(R*;b,1)=p)."""
    R = RP(p)
    y = np.geomspace(R, 1-1e-12, K)
    uy = u(y)
    du = 1/np.log2((1-uy)/np.maximum(uy, 1e-300))
    return (1-2*p) - R*R*np.trapezoid(du/y**2, y)/(u(R)-p)


def split_threshold():
    return brentq(split_slope, 0.15, 0.35, xtol=1e-6)
