"""Independent-pair LP (C0 [+C1,C2]) augmented with Katz-Tao-type inequalities applied to
every pair of linear forms (f,g) (dependent in general):
  KT'  : 12 h(f-g) <= 9 h(f) + 9 h(g) + 4 h(f+g)     (exact certificate, torsion-free)
  KT   : 6 h(f-g)  <= 4 h(f) + 4 h(g) + 3 h(f+g)     (Katz-Tao / Ruzsa entropy form)
and the same with f+g <-> f-g roles swapped (apply to (f,-g))."""
import sys, itertools
sys.path.insert(0, '.')
from glue import *
which = sys.argv[1]; kts = sys.argv[2].split(',')
coef = [-1, 0, 1]
forms4 = [w for w in itertools.product(coef, repeat=4) if any(w)]
lp = LP()
C0 = lp.add(Config("C0", 4, [], forms4, sym=[[1, 0, 2, 3], [0, 1, 3, 2]]))
lp.polymatroid(C0); lp.indep_blocks(C0, [{0}, {1}, {2}, {3}])
cfgs = [C0]
if "S" in which:
    C1 = lp.add(Config("C1", 4, [(1, -1, 1, -1)], forms4, sym=[[1, 0, 3, 2]]))
    lp.polymatroid(C1)
    lp.cond_indep(C1, [(1, 0, 0, 0), (0, 0, 1, 0)], [(0, 1, 0, 0), (0, 0, 0, 1)], [(1, 0, 1, 0)])
    lp.law_equal(C0, C1, {0: (1, 0, 0, 0), 2: (0, 0, 1, 0)}, [0, 2])
    lp.law_equal(C0, C1, {1: (1, 0, 0, 0), 3: (0, 0, 1, 0)}, [1, 3]); cfgs.append(C1)
if "D" in which:
    C2 = lp.add(Config("C2", 4, [(1, -1, -1, 1)], forms4, sym=[[1, 0, 3, 2]]))
    lp.polymatroid(C2)
    lp.cond_indep(C2, [(1, 0, 0, 0), (0, 0, 1, 0)], [(0, 1, 0, 0), (0, 0, 0, 1)], [(1, 0, -1, 0)])
    lp.law_equal(C0, C2, {0: (1, 0, 0, 0), 2: (0, 0, 1, 0)}, [0, 2])
    lp.law_equal(C0, C2, {1: (1, 0, 0, 0), 3: (0, 0, 1, 0)}, [1, 3]); cfgs.append(C2)
W = {"KTp": (12, 9, 4), "KT": (6, 4, 3)}
nk = 0
for C in cfgs:
    for i, f in enumerate(C.lines):
        for g in C.lines[i + 1:]:
            for sg in (1, -1):
                gg = tuple(sg * x for x in g)
                p = tuple(x + y for x, y in zip(f, gg)); m = tuple(x - y for x, y in zip(f, gg))
                if C.lineidx(p) is None or C.lineidx(m) is None: continue
                hp = lp.var(C, C.flat_of([p])); hm = lp.var(C, C.flat_of([m]))
                hf = lp.var(C, C.flat_of([f])); hg = lp.var(C, C.flat_of([g]))
                for k in kts:
                    if k not in W: continue
                    wd, wxy, ws = W[k]
                    lp.le([(wd, hm), (-wxy, hf), (-wxy, hg), (-ws, hp)]); nk += 1
print("KT rows", nk, file=sys.stderr)
w = lambda f: lp.var(C0, C0.flat_of([f]))
S0, D0 = w((1, 0, 1, 0)), w((1, 0, -1, 0))
lp.equal([(1, D0)], 1.0)
res = lp.solve([(1, S0)])
print(which, kts, "min s/d =", res.fun, " DoF <=", 2 - res.fun)
