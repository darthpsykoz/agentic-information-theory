"""Solve the Q7 LP for min 9h(a)+9h(b)+4h(a+b) s.t. h(a-b)=1, extract dual, dump rows
with flats as explicit form lists for exact re-verification."""
import sys, json
sys.path.insert(0, '.')
import glue
from q7 import *
from fractions import Fraction as Fr
# monkeypatch LP to record row metadata
meta_ub, meta_eq = [], []
_le, _eq = glue.LP.le, glue.LP.equal
lp_holder = {}
def le(self, terms, rhs=0.0): self.ub.append((terms, rhs))
glue.LP.le = le
kind = sys.argv[1]
wa, wb, ws = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else (9, 9, 4)
lp, Q, v, (a, b, c, d, t), add, neg = build(kind)
ha, hb, hs, hd = v([a]), v([b]), v([add(a, b)]), v([add(a, neg(b))])
lp.equal([(1, hd)], 1.0)
res = lp.solve([(wa, ha), (wb, hb), (ws, hs)])
print("LP min =", res.fun)
yu = res.ineqlin.marginals; ye = res.eqlin.marginals
rows = []
def flatforms(vid):
    fi = vid - lp.off['Q']
    return [list(Q.lines[e]) for e in sorted(Q.fl[fi])]
for k in np.nonzero(np.abs(yu) > 1e-10)[0]:
    terms, rhs = lp.ub[k]
    rows.append({"kind": "ub", "w": float(-yu[k]), "terms": [[co, flatforms(x)] for co, x in terms], "rhs": rhs})
for k in np.nonzero(np.abs(ye) > 1e-10)[0]:
    terms, rhs = lp.eq[k]
    rows.append({"kind": "eq", "w": float(ye[k]), "terms": [[co, flatforms(x)] for co, x in terms], "rhs": rhs})
rl = res.lower.marginals
for k in np.nonzero(np.abs(rl) > 1e-10)[0]:
    rows.append({"kind": "nn", "w": float(rl[k]), "terms": [[1, flatforms(k)]], "rhs": 0})
json.dump({"objective": [wa, wb, ws], "value": res.fun, "rows": rows}, open(sys.argv[4] if len(sys.argv) > 4 else "kt_dual.json", "w"))
print("rows", len(rows))
