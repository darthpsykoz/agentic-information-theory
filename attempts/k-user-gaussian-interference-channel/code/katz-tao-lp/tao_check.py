import sys, itertools
sys.path.insert(0, '.')
from glue import *
forms4 = [w for w in itertools.product([-1, 0, 1], repeat=4) if any(w)]
lp = LP()
C0 = lp.add(Config("C0", 4, [], forms4, sym=[[1, 0, 2, 3], [0, 1, 3, 2]]))
lp.polymatroid(C0); lp.indep_blocks(C0, [{0}, {1}, {2}, {3}])
w = lambda f: lp.var(C0, C0.flat_of([f]))
A, B, S, D = w((1, 0, 0, 0)), w((0, 0, 1, 0)), w((1, 0, 1, 0)), w((1, 0, -1, 0))
lp.equal([(1, D)], 1.0)
r = lp.solve([(3, S), (-1, A), (-1, B)]); print("min 3s-a-b given d=1:", r.fun)
