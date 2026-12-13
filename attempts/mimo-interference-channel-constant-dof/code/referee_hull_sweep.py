#!/usr/bin/env python3
"""Larger sweep using referee_hull_check.py.  Usage: python3 referee_hull_sweep.py"""
from fractions import Fraction as Fr
from referee_hull_check import codex_d, wgj3, dstar, decomp

def known(K, M, N):
    if K == 3:
        return wgj3(M, N), "WGJ"
    ds = dstar(K, M, N)
    if ds is not None:
        return ds, "Reg1"
    if M * M + N * N <= (K - 1) * M * N:
        return decomp(M, N), "Reg2(conj/WSJ)"
    return None, "gap"

cases = []
cases += [(3, M, N) for N in range(1, 15) for M in range(1, 15)]
cases += [(4, M, N) for N in range(1, 13) for M in range(1, 13)]
cases += [(K, M, N) for K in (5, 6) for N in range(1, 11) for M in range(1, 11)]
cases += [(4, 6, 16), (4, 9, 24), (4, 11, 29), (4, 13, 34), (5, 4, 15), (5, 15, 4), (4, 21, 8), (4, 16, 42)]
mism, gaps = [], []
for (K, M, N) in cases:
    d, g, hull = codex_d(K, M, N)
    print("done", K, M, N, d, flush=True) if (K, M, N) in [(4,6,16),(4,9,24),(4,11,29),(4,13,34),(5,4,15),(5,15,4),(4,21,8),(4,16,42)] else None
    kv, tag = known(K, M, N)
    if kv is None:
        gaps.append((K, M, N, d, decomp(M, N), hull))
    elif kv != d:
        mism.append((K, M, N, d, kv, tag, hull)); print('MISMATCH-LIVE', mism[-1], flush=True)
print("cases:", len(cases), "mismatches:", len(mism))
for m in mism: print("MISMATCH", m)
print("gap-regime cases (no exact known value except WSJ P-sets):")
for gp in gaps: print("  K=%d M=%d N=%d codex=%s decomp=%s hull=%s" % gp)
