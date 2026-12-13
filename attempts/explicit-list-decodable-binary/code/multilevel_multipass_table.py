"""Driver for 2026-12-12-claude-opus-5-5-multilevel-multipass.md (floating point, not certified).
Run from the repository root:
    python3 attempts/explicit-list-decodable-binary/code/multilevel_multipass_table.py
Prints (1) the two-phase value M2(p) = max_b [int_0^b (1-p/u) + R*(b,1)] with optimal b,
BZ (integral form), R_P (single-level multipass), capacity; (2) split slope phi'(0) and the
threshold radius p* where it vanishes; (3) a DP over all partitions on a grid of mesh 1/30
(finite levels, so it lies slightly below the thin-level limit)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multilevel_multipass_float import *

print("p  M2  b*  BZ  R_P  cap  M2/cap  BZ/cap  (1-M2)/(1-BZ)")
for p in [1e-4, 1e-3, 0.01, 0.02, 0.05, 0.08, 0.1, 0.15, 0.2, 0.25, 0.3, 0.4, 0.45, 0.49]:
    M2, b = two_phase(p, 200)
    bz, rp, cap = RBZ(p), RP(p), 1-float(h(p))
    print(f"{p:g} {M2:.6f} {b:.4f} {bz:.6f} {rp:.6f} {cap:.6f} {M2/cap:.4f} {bz/cap:.4f} {(1-M2)/(1-bz):.4f}")
print("split slope phi'(0):")
for p in [0.1, 0.2, 0.25, 0.27, 0.3, 0.4]:
    print(p, split_slope(p))
print("threshold p* =", split_threshold())
print("DP over all partitions, grid 1/30:")
for p in [0.05, 0.1, 0.2, 0.3]:
    M, lv = DP(p, 30)
    print(f"p={p} M_DP={M:.5f} levels={len(lv)} thick-top={(round(lv[-1][0],3), round(lv[-1][1],3))} "
          f"thin-widths-max={max([e-b for b,e,_ in lv[:-1]], default=0):.4f}")
