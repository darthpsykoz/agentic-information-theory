#!/usr/bin/env python3
"""Second referee: structural self-consistency of the hull formula on a larger grid.
Theorems any correct DoF formula must satisfy (per-user DoF d):
  (a) nondecreasing in M and in N (extra antennas can be left unused);
  (b) nonincreasing in K (give the extra user's message to everyone);
  (c) <= 3-user Wang-Gou-Jafar value for K >= 3, by (b);
  (d) >= MN/(M+N) (Ghasemi-Motahari-Khandani, constant channels a.e.).
Also reported (conjectures, not theorems): reciprocity d(K,M,N)=d(K,N,M) and
spatial scale invariance d(K,2M,2N)=2 d(K,M,N).
Usage: python3 second_referee_structural.py   (~10-20 min)"""
from fractions import Fraction as Fr
from second_referee_hull import formula, wgj3

vals = {}
grid = [(K, M, N) for K in (3, 4) for M in range(1, 13) for N in range(1, 13)]
grid += [(5, M, N) for M in range(1, 10) for N in range(1, 10)]
for t in grid:
    vals[t] = formula(*t)[0]
bad, recip, scale = [], [], []
for (K, M, N), v in vals.items():
    for nb, kind in (((K, M + 1, N), "M"), ((K, M, N + 1), "N")):
        if nb in vals and vals[nb] < v:
            bad.append(("mono" + kind, K, M, N))
    if (K + 1, M, N) in vals and vals[(K + 1, M, N)] > v:
        bad.append(("monoK", K, M, N))
    if v > wgj3(M, N) or v < Fr(M * N, M + N):
        bad.append(("range", K, M, N, v))
    if vals[(K, N, M)] != v:
        recip.append((K, M, N, v, vals[(K, N, M)]))
    if (K, 2 * M, 2 * N) in vals and vals[(K, 2 * M, 2 * N)] != 2 * v:
        scale.append((K, M, N, v, vals[(K, 2 * M, 2 * N)]))
print("cases:", len(vals))
print("theorem violations:", bad)
print("reciprocity failures:", recip)
print("doubling-scale failures:", scale)
