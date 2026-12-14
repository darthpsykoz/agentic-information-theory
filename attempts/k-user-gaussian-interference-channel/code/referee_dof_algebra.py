"""Referee: exact algebra for Claim 2/3/5 and comparison with every published weighted
Katz-Tao-type entropy inequality H(X-Y) <= alpha_x H(X) + alpha_y H(Y) + gamma H(X+Y).
For independent U,V with Tao's a+b <= 3s-d, the symmetrised inequality gives
s/d >= (1+alpha)/(3 alpha + gamma), alpha=(alpha_x+alpha_y)/2. Also solves the 4-variable LP
(min s, d=1) with all trivial constraints exactly by vertex enumeration in Fractions."""
from fractions import Fraction as F
from itertools import combinations
recs = {
 "trivial (1,1,0)": (F(1), F(1), F(0)),
 "Katz-Tao/Ruzsa (2/3,2/3,1/2)": (F(2,3), F(2,3), F(1,2)),
 "this attempt (3/4,3/4,1/3)": (F(3,4), F(3,4), F(1,3)),
 "Iqbal 2026 (46,46,30)/67": (F(46,67), F(46,67), F(30,67)),
 "Eriksson 2026 (377990,377990,246559)/550576": (F(377990,550576), F(377990,550576), F(246559,550576)),
 "Farnamfar Thm1": (F(80908638342740092,114631769327023765), F(74518340847137328,114631769327023765), F(53930565379970708,114631769327023765)),
 "Farnamfar Thm2": (F(31837334702369419045,45134665396306242632), F(29267304885161681931,45134665396306242632), F(21330043820366437920,45134665396306242632)),
 "Farnamfar (5) /1509": (F(1077,1509), F(962,1509), F(723,1509)),
 "Farnamfar (6) /83": (F(59,83), F(52,83), F(41,83)),
}
for k, (ax, ay, g) in recs.items():
    al = (ax + ay) / 2
    r = (1 + al) / (3 * al + g)
    print("%-48s 3a+2g=%.5f  ratio=%s=%.6f  DoF<=%.6f" % (k, float(3*al+2*g), r if r.denominator < 10**6 else "~", float(r), float(2 - r)))
# exact LP: variables a,b,s with d=1. constraints (<= form): list of (ca,cb,cs,rhs)
cons = [
 (1, 1, -3, -1),            # Tao: a+b+d <= 3s
 (1, 1, 1, 3),              # Tao swapped: s+a+b <= 3d
 (-9, -9, -4, -12),         # new: 12 d <= 9a+9b+4s
 (1, 0, -1, 0), (0, 1, -1, 0),   # a,b <= s
 (0, 0, 1, None),           # s <= a+b  -> handled below
 (1, 0, 0, 1), (0, 1, 0, 1),     # a,b <= d
 (-1, -1, 0, -1),           # d <= a+b
 (-1, 0, 0, 0), (0, -1, 0, 0),
]
cons = [c for c in cons if c[3] is not None] + [(-1, -1, 1, 0)]
def solve3(rows):
    M = [[F(x) for x in r[:3]] + [F(r[3])] for r in rows]
    for i in range(3):
        p = next((j for j in range(i, 3) if M[j][i] != 0), None)
        if p is None: return None
        M[i], M[p] = M[p], M[i]
        for j in range(3):
            if j != i:
                f = M[j][i] / M[i][i]; M[j] = [x - f*y for x, y in zip(M[j], M[i])]
    return [M[i][3] / M[i][i] for i in range(3)]
best = None
for tri in combinations(cons, 3):
    v = solve3(tri)
    if v is None: continue
    if all(c[0]*v[0] + c[1]*v[1] + c[2]*v[2] <= c[3] for c in cons):
        if best is None or v[2] < best[2]: best = v
print("exact LP min s/d =", best[2], " at (a,b,s) =", tuple(best), " -> DoF(H_-1) <=", 2 - best[2])
assert best[2] == F(21, 31) and 2 - best[2] == F(41, 31)
print("4/3 - 41/31 =", F(4,3) - F(41,31))

# Is (3/4,3/4,1/3) implied by a convex combination of known symmetrised inequalities
# (plus the trivial (1,0) and the elementary (1/2,1) from H(X-Y)<=H(X,X+Y))?  Exact check on the
# 2-D (alpha,gamma) points: implied iff some segment between two points passes weakly below-left.
pts = [((ax + ay) / 2, g) for (ax, ay, g) in recs.values() if (ax, ay, g) != (F(3,4), F(3,4), F(1,3))]
pts.append((F(1, 2), F(1)))
tgt = (F(3, 4), F(1, 3))
implied = False
for p in pts:
    for q in pts:
        # find lambda in [0,1] with lam*p+(1-lam)*q <= tgt coordinatewise
        lo, hi = F(0), F(1)
        for i in range(2):
            dlt = p[i] - q[i]; rhs = tgt[i] - q[i]   # lam*dlt <= rhs
            if dlt > 0: hi = min(hi, rhs / dlt)
            elif dlt < 0: lo = max(lo, rhs / dlt)
            elif rhs < 0: lo, hi = F(1), F(0)
        if lo <= hi: implied = True
print("(3/4,3/4,1/3) implied by convex combinations of known inequalities:", implied)
