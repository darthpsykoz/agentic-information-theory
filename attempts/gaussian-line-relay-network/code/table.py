#!/usr/bin/env python3
"""Sandwich table at equal-gain points a = s = t (and a few a != s points).

Companion code for
  attempts/gaussian-line-relay-network/2026-12-12-claude-opus-5-5-pooled-converses.md

Columns (bits/use): network cut-set F(a+2s); EGN bound on the pooled-relays RC;
EGN bound on the pooled-(R2,D) RC (a = s only); best of the achievable schemes in line2.py.
Run:  python3 table.py > table_out.txt   (about 20-40 min)
"""
import sys
import numpy as np
from pooled import egn_rc, pooled_relays, pooled_dest
from line2 import sym_gains, best_achievable

LN2 = np.log(2)

pts = [(t, t) for t in (0.01, 0.1, 0.25, 0.5, 1, 2, 4, 10, 100, 1000)]
pts += [(1, 0.25), (4, 1), (0.25, 1), (1, 4)]
if len(sys.argv) > 1:
    pts = [tuple(map(float, p.split(","))) for p in sys.argv[1:]]

print(f"{'a':>7} {'s':>7} {'cutset':>9} {'EGNpoolR':>9} {'EGNpoolD':>9} {'best_ach':>9}  scheme")
for a, s in pts:
    cs = 0.5 * np.log2(1 + a + 2 * s) if s <= a + a * a else float("nan")
    r1, _ = egn_rc(*pooled_relays(a, s), seeds=(1, 2))
    r2 = egn_rc(*pooled_dest(s), seeds=(1, 2))[0] if a == s else float("nan")
    ach, res = best_achievable(sym_gains(a, s))
    name = max(res, key=res.get)
    print(f"{a:7.3g} {s:7.3g} {cs:9.6f} {r1 / LN2:9.6f} {r2 / LN2:9.6f} {ach / LN2:9.6f}  {name}",
          flush=True)
