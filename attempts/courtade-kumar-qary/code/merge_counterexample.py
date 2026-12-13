"""Explicit finite counterexample to the pairwise merging inequality for sets (PMS),
checked in 60-digit decimal arithmetic (Python `decimal`).

Set A in [2] x [2] x [M] (uniform), described by section counts:
  n0 sections empty, nf full, n1 = {x1=0}, n2 = {x2=0}, np = {(0,0)}.
L = E Phi((T x T x T) 1_A), R_{ij} = E Phi(T_k x R_{ij} 1_A) (pair ij merged into one block),
Phi(u) = u ln u, retention r.  PMS for pair (1,2) asserts L <= R_12.
Also reports the merges (1,3) and (2,3), SSCI slack G_r(p) - Ent, and the
cylinder comparator value.
Usage: python3 merge_counterexample.py n0 nf n1 n2 np r_num r_den
"""
import sys
from decimal import Decimal as mpf, getcontext
import itertools
getcontext().prec = 60

def Phi(u):
    return u*u.ln() if u > 0 else mpf(0)

def make_set(n0, nf, n1, n2, npnt):
    secs = []
    secs += [set()]*n0
    secs += [{(0,0),(0,1),(1,0),(1,1)}]*nf
    secs += [{(0,0),(0,1)}]*n1
    secs += [{(0,0),(1,0)}]*n2
    secs += [{(0,0)}]*npnt
    M = len(secs)
    A = {(x1,x2,x3) for x3,s in enumerate(secs) for (x1,x2) in s}
    return A, (2,2,M)

def apply_noise(F, shape, blocks, r):
    """F: dict over grid -> value. blocks: list of tuples of axes; each block is
    resampled jointly (keep w.p. r, else redraw the whole block uniformly)."""
    a = 1-r
    pts = list(itertools.product(*[range(k) for k in shape]))
    for blk in blocks:
        # block average: for each point, average F over the block coordinates
        avg = {}
        for x in pts:
            key = tuple(x[i] for i in range(len(shape)) if i not in blk)
            avg.setdefault(key, []).append(F[x])
        avgv = {k: sum(v)/len(v) for k, v in avg.items()}
        F = {x: r*F[x] + a*avgv[tuple(x[i] for i in range(len(shape)) if i not in blk)] for x in pts}
    return F

def EPhi(F):
    return sum(Phi(v) for v in F.values())/len(F)

if __name__ == "__main__":
    n0, nf, n1, n2, npnt, rn, rd = (int(v) for v in sys.argv[1:8])
    r = mpf(rn)/rd
    A, shape = make_set(n0, nf, n1, n2, npnt)
    pts = list(itertools.product(*[range(k) for k in shape]))
    F = {x: mpf(1) if x in A else mpf(0) for x in pts}
    p = sum(F.values())/len(F)
    L = EPhi(apply_noise(F, shape, [(0,), (1,), (2,)], r))
    out = {}
    for pair, other in [((0,1),(2,)), ((0,2),(1,)), ((1,2),(0,))]:
        out[pair] = EPhi(apply_noise(F, shape, [pair, other], r))
    a = 1-r
    Gcomp = p*Phi(r+a*p) + (1-p)*Phi(a*p)  # E Phi of comparator
    print("shape", shape, "p =", p, "r =", r)
    print("L (full product noise)      =", f'{L:.30e}')
    for pair, v in out.items():
        print(f"merge {pair}: R - L =", f'{v-L:.15e}')
    print("comparator - L (SSCI slack) =", f'{Gcomp-L:.15e}')
