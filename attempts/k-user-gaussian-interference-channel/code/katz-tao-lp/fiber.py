"""Fiber pair (a,b) [difference-injective, from the random-selector reduction] plus
independent copies u~U, v~V (independent of the selector S and of everything).
Links: for every flat W of forms in (a,b,u,v): H(W|S) <= H(W) = h_C0(W) where C0 has
U1,V1,U2,V2 independent (unconditional law of (X',Y',U'',V'')); equality when W is
spanned by forms in (a-b, u, v) (independent of S)."""
import sys, itertools
sys.path.insert(0, '.')
from glue import *
coef = [-1, 0, 1]
mode = sys.argv[1] if len(sys.argv) > 1 else "full"
forms4 = [w for w in itertools.product(coef, repeat=4) if any(w)]
lp = LP()
# C0 coords: 0=U1 1=U2 2=V1 3=V2
C0 = lp.add(Config("C0", 4, [], forms4, sym=[[1, 0, 2, 3], [0, 1, 3, 2]]))
lp.polymatroid(C0); lp.indep_blocks(C0, [{0}, {1}, {2}, {3}])
# F coords: 0=a 1=u 2=b 3=v  (same layout as C0: a<->U1, u<->U2, b<->V1, v<->V2)
F = lp.add(Config("F", 4, [], forms4, sym=[]))
lp.polymatroid(F); lp.indep_blocks(F, [{0, 2}, {1}, {3}])
fa = lambda f: lp.var(F, F.flat_of([f]))
lp.equal([(1, fa((1, 0, -1, 0))), (-1, lp.var(F, F.flat_of([(1, 0, 0, 0), (0, 0, 1, 0)])))])  # DI
nle = neq = 0
for fi, W in enumerate(F.fl):
    if not W: continue
    forms = [F.lines[e] for e in W]
    gi = C0.flat_of(forms)
    # equality if every form of W lies in span(a-b, u, v): i.e. coefficient of a = -coef of b
    basis_ok = all(f[0] + f[2] == 0 for f in forms)
    if basis_ok:
        lp.equal([(1, lp.var(F, fi)), (-1, lp.var(C0, gi))]); neq += 1
    elif mode == "full":
        lp.le([(1, lp.var(F, fi)), (-1, lp.var(C0, gi))]); nle += 1
    else:
        if all(f[1] == 0 and f[3] == 0 for f in forms):
            lp.le([(1, lp.var(F, fi)), (-1, lp.var(C0, gi))]); nle += 1
print("links le", nle, "eq", neq, file=sys.stderr)
w = lambda f: lp.var(C0, C0.flat_of([f]))
S0, D0 = w((1, 0, 1, 0)), w((1, 0, -1, 0))
lp.equal([(1, D0)], 1.0)
res = lp.solve([(1, S0)])
print(mode, "min s/d =", res.fun)
