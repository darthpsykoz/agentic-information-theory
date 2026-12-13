"""Lower bounds for k_p(n,x;r), r = p^e, via the subcube subring S = span{T_W}.

An integer F = sum_W F_W T_W (T_W = indicator of {z : supp z subset W}) with (A - theta_x)F = c*1
exists with v_p(c) = min(e+v_p(x), v_p(x) + V - e(x-1)) whenever there is an integer phi on
t-subsets (t = n-x) of [n] such that for every W with t < |W| < n,
     sum_{W0 subset W} phi(W0) = 0  mod r^{|W|-t},
and V = v_p(sum phi).  This gives k_p >= e*x - V (capped at e+v_p(x)).
phi is restricted to be invariant under Sym(B_1) x ... x Sym(B_b) for a block partition.

Usage: python3 subring.py n x p e n1,n2,...   (block sizes summing to n)
"""
import sys, itertools
from math import comb

def vp(m, p):
    if m == 0: return 10**9
    c = 0
    while m % p == 0: m //= p; c += 1
    return c

def comps(t, sizes):
    if not sizes:
        if t == 0: yield ()
        return
    for a in range(min(t, sizes[0]) + 1):
        for rest in comps(t - a, sizes[1:]):
            yield (a,) + rest

def min_val(rows, mods, obj, p, K):
    """min v_p(obj . phi) over integer phi with rows[i].phi = 0 mod mods[i] (p-local)."""
    mod = p**K
    m = len(obj)
    # columns: phi_0..phi_{m-1}, y_0..y_{R-1};  rows: constraints then objective
    R = len(rows)
    ncol = m + R
    M = [[0]*ncol for _ in range(R+1)]
    for i, (row, md) in enumerate(zip(rows, mods)):
        for j in range(m): M[i][j] = row[j] % mod
        M[i][m+i] = (-md) % mod
    for j in range(m): M[R][j] = obj[j] % mod
    active = [True]*ncol
    for i in range(R):
        best = None
        for j in range(ncol):
            if active[j] and M[i][j]:
                v = vp(M[i][j], p)
                if best is None or v < best[0]: best = (v, j)
        if best is None: continue
        v, j = best
        if v >= K: continue
        u = M[i][j] // p**v; uinv = pow(u, -1, mod)
        active[j] = False
        for c in range(ncol):
            if active[c] and M[i][c]:
                f = (M[i][c] // p**v) * uinv % mod
                for rr in range(R+1):
                    if M[rr][j]:
                        M[rr][c] = (M[rr][c] - f*M[rr][j]) % mod
    vals = [vp(M[R][c], p) for c in range(ncol) if active[c] and M[R][c]]
    return min(vals) if vals else 10**9

def k_lower(n, x, p, e, sizes, K=None):
    t = n - x
    if K is None: K = e*x + 40
    A = list(comps(t, sizes))
    rows, mods = [], []
    for w in itertools.product(*[range(s+1) for s in sizes]):
        j = sum(w) - t
        if j < 1 or sum(w) >= n: continue
        rows.append([eval_prod(w, a) for a in A])
        mods.append(p**(e*j))
    obj = [eval_prod(sizes, a) for a in A]
    V = min_val(rows, mods, obj, p, K)
    return min(e + vp(x, p), max(0, e*x - V)), V

def eval_prod(w, a):
    r = 1
    for wi, ai in zip(w, a): r *= comb(wi, ai)
    return r

if __name__ == '__main__':
    n, x, p, e = map(int, sys.argv[1:5])
    sizes = [int(s) for s in sys.argv[5].split(',')]
    assert sum(sizes) == n
    k, V = k_lower(n, x, p, e, sizes)
    print(f"n={n} x={x} p={p} e={e} blocks={sizes}: V_phi={V}  k_lower={k}  "
          f"target=min(e+v_p(x), e(n-x+1))={min(e+vp(x,p), e*(n-x+1))}")
