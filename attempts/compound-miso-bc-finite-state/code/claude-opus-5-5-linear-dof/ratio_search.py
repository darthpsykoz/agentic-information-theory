#!/usr/bin/env python3
"""Heuristic search: sup of I(A-B; A+B) / delta(A,B) over joint pmfs of (A,B) on {0..k-1}^2,
delta = 2H(A)+2H(B)+2H(A+B)-3H(A,B)  (GGMT BSG quantity).  Evidence only, not proof.
Usage: python3 ratio_search.py [k] [restarts] [seed]"""
import sys, numpy as np
def H(p):
    p = p[p > 1e-300]; return float(-(p*np.log2(p)).sum())
def stats(P):
    k = P.shape[0]; a = P.sum(1); b = P.sum(0)
    Z = np.zeros(2*k-1); D = np.zeros(2*k-1); DZ = {}
    for i in range(k):
        for j in range(k):
            if P[i,j] > 0:
                Z[i+j] += P[i,j]; D[i-j+k-1] += P[i,j]
    hj = H(P.ravel()); delta = 2*H(a)+2*H(b)+2*H(Z)-3*hj
    I = H(D)+H(Z)-hj            # (D,Z) <-> (A,B) bijective on Z^2
    return I, delta
def search(k, restarts, seed):
    rng = np.random.default_rng(seed); best = (0, None, None)
    for r in range(restarts):
        L = rng.normal(size=(k,k))*rng.uniform(0.5,4)
        mask = rng.random((k,k)) < rng.uniform(0.2,1.0); L[~mask] = -30
        def f(L):
            P = np.exp(L-L.max()); P /= P.sum(); I, d = stats(P); return I/max(d,1e-9), I, d
        cur = f(L); step = 1.0
        for it in range(1500):
            L2 = L + rng.normal(size=(k,k))*step*(rng.random((k,k))<0.3)
            c2 = f(L2)
            if c2[0] > cur[0] and c2[2] > 1e-3: L, cur = L2, c2
            else: step *= 0.999
        if cur[0] > best[0]: best = (cur[0], cur[1], cur[2])
    return best
if __name__ == '__main__':
    k = int(sys.argv[1]) if len(sys.argv)>1 else 5
    R = int(sys.argv[2]) if len(sys.argv)>2 else 30
    s = int(sys.argv[3]) if len(sys.argv)>3 else 0
    for kk in range(2, k+1):
        r, I, d = search(kk, R, s+kk)
        print(f'k={kk}: max I(D;Z)/delta found = {r:.4f}  (I={I:.4f} bits, delta={d:.4f} bits)', flush=True)
    # structured examples
    for N in (4, 16, 64):
        P = np.ones((N,N))/N**2; I, d = stats(P); print(f'iid uniform [N]^2, N={N}: I={I:.3f}, delta={d:.3f}, ratio={I/d:.3f}')
