"""Block-invariant certificate for feasibility of the integral relaxation at one prime p.

phi = p^s * psi on t-subsets (t = n-x), s = e*(x-1-L).  Upper sums of phi over W with
|W| <= n-1-L are then automatically divisible by p^{e(|W|-t)}; the remaining constraints are
  for |W| = n-i (1 <= i <= L):  sum_{W0 subset W} psi(W0) = 0 mod p^{e(L+1-i)}.
Feasibility at p holds if some such psi has v_p(sum psi) <= e*L - v_p(x).
psi is invariant under Sym(B1) x ... x Sym(Bb).  Usage: python3 topblock.py q n p L n1,n2,...
Prints the minimum v_p(sum psi) found and the target, and (if it succeeds) the certificate psi.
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

def prodC(w, a):
    r = 1
    for wi, ai in zip(w, a): r *= comb(wi, ai)
    return r

def solve(n, x, p, e, L, sizes):
    t = n - x
    A = list(comps(t, sizes)); m = len(A)
    K = e*L + 64; mod = p**K
    basis = [[1 if i == j else 0 for j in range(m)] for i in range(m)]  # rows = basis vectors
    cons = []
    for w in itertools.product(*[range(s+1) for s in sizes]):
        i = n - sum(w)
        if 1 <= i <= L:
            cons.append(([prodC(w, a) for a in A], e*(L+1-i)))
    for row, ex in cons:
        vals = [sum(r*b for r, b in zip(row, bv)) % mod for bv in basis]
        vs = [vp(v, p) if v else K for v in vals]
        k = min(range(m), key=lambda i: vs[i])
        if vs[k] >= ex: continue
        u = vals[k] // p**vs[k]; uinv = pow(u, -1, mod)
        for i in range(m):
            if i != k and vals[i]:
                f = (vals[i] // p**vs[k]) * uinv % mod   # v_p(vals[i]) >= vs[k]
                basis[i] = [(bi - f*bk) % mod for bi, bk in zip(basis[i], basis[k])]
        scale = p**(ex - vs[k])
        basis[k] = [(bk*scale) % mod for bk in basis[k]]
    obj = [prodC(sizes, a) for a in A]
    best = None
    for bv in basis:
        v = vp(sum(o*b for o, b in zip(obj, bv)) % mod, p)
        if best is None or v < best[0]: best = (v, bv)
    return best, A, cons

def verify(n, x, p, e, L, sizes, psi, A):
    """Direct check of all top constraints for the integer vector psi (reduced to small reps)."""
    for w in itertools.product(*[range(s+1) for s in sizes]):
        i = n - sum(w)
        if 1 <= i <= L:
            s = sum(prodC(w, a)*c for a, c in zip(A, psi))
            if s % p**(e*(L+1-i)): return False
    return True

if __name__ == '__main__':
    q, n, p, L = map(int, sys.argv[1:5])
    sizes = [int(s) for s in sys.argv[5].split(',')]
    assert sum(sizes) == n
    V = 1 + n*(q-1); x = V // q; e = vp(q, p)
    (v, psi), A, _ = solve(n, x, p, e, L, sizes)
    target = e*L - vp(x, p)
    ok = v <= target
    if ok:
        mod = p**(e*L + 64)
        psi = [c if c <= mod//2 else c - mod for c in psi]
        assert verify(n, x, p, e, L, sizes, psi, A)
    print(f"q={q} n={n} x={x} p={p} e={e} L={L} blocks={sizes}: min v_p(sum psi)={v} target<={target} "
          f"{'CERTIFIED' if ok else 'not certified'}")
    if ok and len(sys.argv) > 6:
        print('psi over block-compositions:', list(zip(A, psi)))
