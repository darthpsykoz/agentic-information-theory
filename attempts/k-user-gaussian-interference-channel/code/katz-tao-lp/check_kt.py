"""Exact (Fraction-only) verifier for a Shannon-type certificate in the Q7 configuration.
Claim: for (a,b) difference-injective in a torsion-free abelian group and the Q7 copies
(c,d,t),  wa*H(a) + wb*H(b) + ws*H(a+b) - wd*H(a-b) >= 0.
Every row is re-validated from scratch (spans compared by exact RREF over Q)."""
import json, sys
from fractions import Fraction as Fr

N = 5
def rref(vecs):
    M = [[Fr(x) for x in v] for v in vecs]; out = []; r = 0
    for c in range(N):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; pv = M[r][c]; M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return tuple(tuple(row) for row in M[:r])
def span(vecs): return rref(vecs) if vecs else ()
def contains(big, small): return len(rref(list(big) + list(small))) == len(big)
def eqspan(x, y): return x == y

a, b, c, d, t = [[int(i == j) for j in range(N)] for i in range(N)]
def add(*fs): return [sum(z) for z in zip(*fs)]
def neg(f): return [-x for x in f]
MAPS = {  # law maps: coordinate -> image form; domain = coordinates listed
 "swap0": ({0: a, 1: c, 2: b, 3: d}, [0, 1, 2, 3]),
 "swap1": ({0: d, 1: b, 2: c, 3: a}, [0, 1, 2, 3]),
 "swap2": ({0: add(a, t), 1: add(b, neg(t)), 2: c, 3: d, 4: neg(t)}, [0, 1, 2, 3, 4]),
}
def apply(mp, dom, f):
    if any(f[i] != 0 for i in range(N) if i not in dom): return None
    w = [0] * N
    for i in dom:
        if f[i]:
            w = [x + f[i] * y for x, y in zip(w, mp[i])]
    return w
CI = [  # I(A;B|C)=0  <=>  h(AC)+h(BC)-h(ABC)-h(C) = 0
 ([b], [c], [a]),
 ([a], [d], [b, c]),
 ([a, b], [add(a, t), add(b, neg(t))], [add(a, b), c, d]),
]
def ci_form(A, B, C):
    return {span(A + C): 1, span(B + C): 1, span(A + B + C): -1, span(C): -1}

def lin(terms):
    out = {}
    for co, forms in terms:
        k = span(forms); out[k] = out.get(k, 0) + Fr(co)
    return {k: v for k, v in out.items() if v != 0}

def validate(row):
    terms = [(co, forms) for co, forms in row["terms"]]
    L = lin(terms)
    if row["kind"] == "nn":
        return "nonneg" if len(L) == 1 and list(L.values())[0] > 0 else None
    if row["kind"] == "ub":       # sum co*h <= 0 must be a valid Shannon row
        pos = [k for k, v in L.items() if v > 0]; negs = [k for k, v in L.items() if v < 0]
        # monotone: h(A) - h(B) <= 0, A subset B
        if len(L) == 2 and sorted(L.values()) == [-1, 1]:
            A = pos[0]; B = negs[0]
            if contains(B, A): return "mono"
        # submodular: -h(A)-h(B)+h(J)+h(M) <= 0 with J = A v B, M <= A ^ B (A,B may coincide in class)
        raw = [(Fr(co), span(f)) for co, f in terms]
        ns = [s for co, s in raw if co < 0 for _ in range(int(-co))]
        ps = [s for co, s in raw if co > 0 for _ in range(int(co))]
        if len(ns) == 2 and len(ps) in (1, 2):
            A, B = ns
            for J in ps:
                rest = [p for p in ps]; rest.remove(J)
                M = rest[0] if rest else ()
                if eqspan(span(list(A) + list(B)), J) and contains(A, M) and contains(B, M):
                    return "submod"
        return None
    else:
        if row["rhs"] != 0:
            if L == {span([add(a, neg(b))]): 1} and row["rhs"] == 1: return "norm"
            return None
        if L == {}: return "trivial"
        if set(L.keys()) == {()}: return "zero"
        if L == {span([add(a, neg(b))]): 1, span([a, b]): -1} or L == {span([add(a, neg(b))]): -1, span([a, b]): 1}:
            return "DI"
        for A, B, C in CI:
            f = ci_form(A, B, C); g = {k: v for k, v in f.items()}
            if lin([(v, list(k)) for k, v in g.items()]) == L or lin([(-v, list(k)) for k, v in g.items()]) == L:
                return "CI"
        if len(L) == 2 and sorted(L.values()) == [-1, 1]:
            X, Y = list(L.keys())
            for name, (mp, dom) in MAPS.items():
                for P, R in ((X, Y), (Y, X)):
                    img = [apply(mp, dom, list(f)) for f in P] if P else []
                    if any(i is None for i in img): continue
                    if span([[Fr(x) for x in i] for i in img]) == R: return "law:" + name
        return None

cert = json.load(open(sys.argv[1]))
wa, wb, ws, wd = [Fr(x) for x in cert["claim"]]
total = {}
kinds = {}
for row in cert["rows"]:
    kd = validate(row)
    assert kd is not None, ("invalid row", row)
    w = Fr(row["w"])
    if row["kind"] in ("ub", "nn"): assert w >= 0
    if kd == "norm": continue
    sg = -1 if row["kind"] == "ub" else 1   # ub rows used as  -g >= 0
    kinds[kd.split(':')[0]] = kinds.get(kd.split(':')[0], 0) + 1
    for co, forms in row["terms"]:
        k = span(forms); total[k] = total.get(k, 0) + sg * w * Fr(co)
# identity:  wa h(a)+wb h(b)+ws h(a+b) - wd h(a-b) = sum_ub w(-g) + sum_eq mu*e + sum_nn w*h  (all terms >= 0 or = 0)
target = {}
for co, f in ((wa, [a]), (wb, [b]), (ws, [add(a, b)]), (-wd, [add(a, neg(b))])):
    k = span(f); target[k] = target.get(k, 0) + co
diff = {k: total.get(k, 0) - target.get(k, 0) for k in set(total) | set(target)}
diff = {k: v for k, v in diff.items() if v != 0 and k != ()}
print("row kinds:", kinds)
assert not diff, ("residual", diff)
print("VERIFIED: %s*H(X) + %s*H(Y) + %s*H(X+Y) >= %s*H(X-Y) on the Q7 configuration" % (wa, wb, ws, wd))
