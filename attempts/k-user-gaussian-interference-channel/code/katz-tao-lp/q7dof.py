import sys
sys.path.insert(0, '.')
from q7 import *
kind = sys.argv[1]
lp, Q, v, (a, b, c, d, t), add, neg = build(kind)
ha, hb, hs, hd = v([a]), v([b]), v([add(a, b)]), v([add(a, neg(b))])
S = lp.nv; lp.nv += 1          # scalar s = H(U+V) of the original independent pair
lp.equal([(1, hd)], 1.0)       # d = H(U-V) = 1 (fiber pair has same difference entropy)
lp.le([(1, hs), (-1, S)])      # s' <= s
lp.le([(1, ha), (-1, S)]); lp.le([(1, hb), (-1, S)])     # a' <= a <= s, b' <= b <= s
lp.le([(1, ha), (1, hb), (-3, S)], -1.0)   # a'+b' <= a+b <= 3s - d   (Tao, independent pair)
lp.le([(1, ha), (1, hb), (1, S)], 3.0)     # a'+b' <= a+b <= 3d - s   (Tao, other direction)
res = lp.solve([(1, S)])
print(kind, "min s/d =", res.fun, " => DoF(H_-1) <=", 2 - res.fun)
x = res.x
print("a'", x[ha], "b'", x[hb], "s'", x[hs], "s", x[S])
import numpy as np
yu = res.ineqlin.marginals; ye = res.eqlin.marginals
print("nonzero ub duals", np.sum(np.abs(yu) > 1e-9), "eq duals", np.sum(np.abs(ye) > 1e-9))
for k in np.nonzero(np.abs(yu) > 1e-9)[0]:
    terms, rhs = lp.ub[k]
    if any(x == S for _, x in terms): print("scalar row", k, terms, rhs, yu[k])
