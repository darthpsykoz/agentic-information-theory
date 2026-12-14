"""Joint LP: independent-pair configurations (C0: U1,U2,V1,V2 independent; C1/C2 glued along
sum/difference) give the scalars a=H(U), b=H(V), s=H(U+V), d=H(U-V); the Q7 fiber
configuration (difference-injective dependent pair from the random-selector reduction)
is linked by a' <= a, b' <= b, s' <= s, d' = d."""
import sys, itertools
sys.path.insert(0, '.')
from q7 import *
kind = sys.argv[1]; which = sys.argv[3] if len(sys.argv) > 3 else "SD"  # usage: python3 joint.py q7 - X|SD
lp, Q, v, (a, b, c, d, t), add, neg = build(kind)
coef = [-1, 0, 1]
forms4 = [w for w in itertools.product(coef, repeat=4) if any(w)]
C0 = lp.add(Config("C0", 4, [], forms4, sym=[[1, 0, 2, 3], [0, 1, 3, 2]]))
lp.polymatroid(C0); lp.indep_blocks(C0, [{0}, {1}, {2}, {3}])
if "S" in which:
    C1 = lp.add(Config("C1", 4, [(1, -1, 1, -1)], forms4, sym=[[1, 0, 3, 2]]))
    lp.polymatroid(C1)
    lp.cond_indep(C1, [(1, 0, 0, 0), (0, 0, 1, 0)], [(0, 1, 0, 0), (0, 0, 0, 1)], [(1, 0, 1, 0)])
    lp.law_equal(C0, C1, {0: (1, 0, 0, 0), 2: (0, 0, 1, 0)}, [0, 2])
    lp.law_equal(C0, C1, {1: (1, 0, 0, 0), 3: (0, 0, 1, 0)}, [1, 3])
if "D" in which:
    C2 = lp.add(Config("C2", 4, [(1, -1, -1, 1)], forms4, sym=[[1, 0, 3, 2]]))
    lp.polymatroid(C2)
    lp.cond_indep(C2, [(1, 0, 0, 0), (0, 0, 1, 0)], [(0, 1, 0, 0), (0, 0, 0, 1)], [(1, 0, -1, 0)])
    lp.law_equal(C0, C2, {0: (1, 0, 0, 0), 2: (0, 0, 1, 0)}, [0, 2])
    lp.law_equal(C0, C2, {1: (1, 0, 0, 0), 3: (0, 0, 1, 0)}, [1, 3])
w = lambda f: lp.var(C0, C0.flat_of([f]))
A0, B0, S0, D0 = w((1, 0, 0, 0)), w((0, 0, 1, 0)), w((1, 0, 1, 0)), w((1, 0, -1, 0))
ha, hb, hs, hd = v([a]), v([b]), v([add(a, b)]), v([add(a, neg(b))])
lp.equal([(1, D0)], 1.0); lp.equal([(1, hd), (-1, D0)])
lp.le([(1, ha), (-1, A0)]); lp.le([(1, hb), (-1, B0)]); lp.le([(1, hs), (-1, S0)])
res = lp.solve([(1, S0)])
print(kind, which, "min s/d =", res.fun, " => DoF(H_-1) <=", 2 - res.fun)
x = res.x; print("a b s:", x[A0], x[B0], x[S0], " fiber a' b' s':", x[ha], x[hb], x[hs])
