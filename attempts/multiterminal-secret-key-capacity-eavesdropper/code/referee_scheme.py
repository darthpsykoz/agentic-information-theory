"""Referee: finite-n check of the noninteractive linear scheme (Sec. 1 of the attempt), m terminals.
Finds L <= D^n with B^n cap L^{m-1} = 0 by random search, then verifies by exact GF(2) ranks:
 - every terminal recovers U^n from (X_i^n, F)   [rank of its functionals = nN]
 - key K = phi(U^n) (phi injective on L) is uniform and independent of (Z^n, F):
   rank(Eve + Key) - rank(Eve) = dim L   (exact for linear functions of uniform U).
Usage: python3 -I referee_scheme.py"""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from referee_check import (kernel, reduce_basis, rank, intersect_dim, fls_quantities, k4_source, ev, dot)
from fractions import Fraction

def xor_all(it):
    x = 0
    for v in it:
        x ^= v
    return x

def tensor_rows(rows, N, n):
    """block-diagonal: each row applied to each of n samples"""
    return [r << (j * N) for j in range(n) for r in rows]

def run(A, W, N, n, target, tries=4000, seed=1):
    rnd = random.Random(seed)
    m = len(A)
    d, bvals, Nk, D = fls_quantities(A, W, N)
    # B basis (recompute as in fls_quantities but keep it): rebuild directly
    dims = [len(b) for b in Nk]; off = [0]
    for x in dims: off.append(off[-1] + x)
    tot = off[-1]
    cons = []
    for i in range(m - 1):
        for r in W:
            row = 0
            for k in range(dims[i]):
                if dot(r, Nk[i][k]): row |= 1 << (off[i] + k)
            for k in range(dims[m-1]):
                if dot(r, Nk[m-1][k]): row |= 1 << (off[m-1] + k)
            cons.append(row)
    Q = kernel(cons, tot)
    B = []
    for c in Q:
        xs = []
        for i in range(m):
            x = 0
            for k in range(dims[i]):
                if (c >> (off[i] + k)) & 1: x ^= Nk[i][k]
            xs.append(x)
        B.append([xs[i] ^ xs[m-1] for i in range(m - 1)])
    nN = n * N
    Bn = []
    for j in range(n):
        for y in B:
            v = 0
            for i in range(m - 1):
                v |= (y[i] << (j * N)) << (i * nN)
            Bn.append(v)
    Dn = [v << (j * N) for j in range(n) for v in D]
    for t in range(tries):
        # random subspace L of span(Dn) of dimension target
        L = reduce_basis([xor_all(v for v in Dn if rnd.random() < 0.5) for _ in range(target)])
        if len(L) < target: continue
        Lm = [l << (i * nN) for l in L for i in range(m - 1)]
        if intersect_dim(Bn, Lm) == 0:
            break
    else:
        return None
    # scheme
    assert all(rank(Dn + [l]) == rank(Dn) for l in L)
    Ai_n = [tensor_rows(Ai, N, n) for Ai in A]
    F = []
    for i in range(m):
        Ni_n = [v << (j * N) for j in range(n) for v in Nk[i]]
        F += kernel(Ni_n + L, nN)          # functionals annihilating N_i^n + L (local to i)
        # check locality: each functional is in rowspace of A_i^n
        for f in kernel(Ni_n + L, nN):
            assert rank(Ai_n[i] + [f]) == rank(Ai_n[i])
    omni = all(rank(Ai_n[i] + F) == nN for i in range(m))
    Wn = tensor_rows(W, N, n)
    Eve = Wn + F
    # key functionals: pick rows that are injective on L: complete Eve to full rank greedily
    key = []
    for b in range(nN):
        f = 1 << b
        if rank(Eve + key + [f]) > rank(Eve + key):
            key.append(f)
    keylen = rank(Eve + key) - rank(Eve)
    return dict(d=d, n=n, dimL=len(L), omniscience=omni, key_bits_perfectly_secret=keylen,
                rate=Fraction(keylen, n))

A, N = k4_source()
W = [ev((0, 1), (2, 3)), ev((0, 2), (1, 3)), ev((0, 3), (1, 2))]
print("K4 matching-XOR, n=2, target dim L=3:", run(A, W, N, 2, 3))
print("K4 matching-XOR, n=2, target dim L=4 (should fail: rate 2 > 3/2):", run(A, W, N, 2, 4, tries=3000))
# binary triangle PIN with Eve = sum of edges: capacity 3/2
A3 = [[0b001, 0b010], [0b001, 0b100], [0b010, 0b100]]   # edges e12=bit0, e13=bit1, e23=bit2
print("triangle sum-wiretapper, n=2, L=3:", run(A3, [0b111], 3, 2, 3))

# random binary 3-terminal instances with fractional capacity: n=2 or 3
import random as _r
from referee_check import setparts
rnd = _r.Random(5); done = 0
while done < 6:
    N = rnd.randint(3, 5)
    A = [[rnd.getrandbits(N) for _ in range(rnd.randint(1, N))] for _ in range(3)]
    if rank([r for Ai in A for r in Ai]) < N: continue
    W = [rnd.getrandbits(N) for _ in range(rnd.randint(1, 2))]
    d, bvals, _, _ = fls_quantities(A, W, N)
    C = d - max(Fraction(b, k) for (b, k) in bvals.values())
    if C.denominator == 1 or C <= 0: continue
    n = C.denominator
    res = run(A, W, N, n, int(C * n), tries=20000)
    print("random instance C =", C, "->", res)
    done += 1
