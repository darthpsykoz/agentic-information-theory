"""Table of m3(q) = max number of matching collinear triples in PG(2,q).

Usage: python mct_table.py q1 q2 ...   Starts at g=2 and increases g until UNSAT
(upper bound 3g <= q+3 from GGY Sec. 6.1 is used only to stop early).
"""
import sys
import time

from mct_sat import solve

for q in map(int, sys.argv[1:]):
    best, g = 1, 2
    while 3 * g <= q + 3:
        t0 = time.time()
        A, chk = solve(q, g)
        dt = time.time() - t0
        if A is None:
            print(f"q={q:3d} g={g:2d} UNSAT  ({dt:.1f}s)", flush=True)
            break
        assert chk[0], "witness failed independent verification"
        best = max(best, chk[1])
        print(f"q={q:3d} g={g:2d} SAT, witness has {chk[1]} triples ({dt:.1f}s)", flush=True)
        g = chk[1] + 1
    print(f"RESULT q={q} m3={best} bound floor((q+3)/3)={(q + 3) // 3}", flush=True)
