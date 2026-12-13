"""Exact p-adic 'integral-relaxation' exponent k_p(n,x;r) for H(n,r), r = p (prime).

k_p(n,x;r) := min over integer w : Z_r^n -> Z with w orthogonal to the level-x eigenspace V_x
of H(n,r), of v_p(sum_z w(z)).   (Equivalently, the largest k such that p^{-k} = alpha for an
integer function F = alpha*1 + G, G in V_x.)

Computed by column echelon over Z/p^K (pivot of minimal valuation).  Columns = points z,
rows = an integral basis of V_x (tensor products of (e_i - e_{i+1}) on x coordinates and the
all-ones vector elsewhere), plus a final all-ones row.  Usage: python3 kp_exact.py r nmax
"""
import sys, itertools
import numpy as np
from math import comb

def vp(m, p):
    if m == 0: return 10**9
    c = 0
    while m % p == 0: m //= p; c += 1
    return c

def kp(n, x, r, p, K):
    mod = p**K
    pts = list(itertools.product(range(r), repeat=n))
    P = len(pts)
    rows = []
    for S in itertools.combinations(range(n), x):
        for b in itertools.product(range(r-1), repeat=x):
            row = np.ones(P, dtype=np.int64)
            for idx, z in enumerate(pts):
                val = 1
                for i, bi in zip(S, b):
                    zi = z[i]
                    val *= (1 if zi == bi else (-1 if zi == bi+1 else 0))
                    if val == 0: break
                row[idx] = val
            rows.append(row % mod)
    rows.append(np.ones(P, dtype=np.int64))
    M = np.array(rows, dtype=np.int64) % mod
    R = len(rows) - 1
    active = np.ones(P, dtype=bool)
    for i in range(R):
        cols = np.nonzero(active & (M[i] != 0))[0]
        if len(cols) == 0: continue
        vals = M[i, cols]
        vs = [vp(int(v), p) for v in vals]
        j = int(cols[int(np.argmin(vs))]); v = min(vs)
        if v >= K: continue
        piv = int(M[i, j]); u = piv // p**v; uinv = pow(u, -1, mod)
        active[j] = False
        others = np.nonzero(active & (M[i] != 0))[0]
        if len(others):
            fac = ((M[i, others] // p**v) * uinv) % mod  # exact: v(M[i,c]) >= v
            M[:, others] = (M[:, others] - (M[:, [j]] * fac[None, :]) % mod) % mod
    last = M[R, active]
    ks = [vp(int(t), p) for t in last if t != 0]
    return min(ks) if ks else None

if __name__ == '__main__':
    r = int(sys.argv[1]); nmax = int(sys.argv[2])
    p = r; K = 30 if p == 2 else (18 if p == 3 else 12)
    for n in range(1, nmax+1):
        out = []
        for x in range(1, n+1):
            k = kp(n, x, r, p, K)
            out.append((x, k, n-x+1))
        print(n, ' '.join(f"x={x}:k={k}(HR {h})" for x, k, h in out), flush=True)
