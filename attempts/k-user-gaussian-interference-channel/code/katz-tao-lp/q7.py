"""Usage: imported by q7dof.py / kt_cert.py with kind "q7" (26 fixed forms in forms_q7_26.json).
Q7-type conditional-copy LP for a difference-injective (dependent) pair (a,b) in a
torsion-free group, then coupled to Tao's inequality for the original independent pair.
coords: a,b,c,d,t."""
import sys, itertools, json
sys.path.insert(0, '.')
from glue import *
import numpy as np

def maps():
    I = np.eye(5, dtype=int)
    s0 = {0: (1,0,0,0,0), 1: (0,0,1,0,0), 2: (0,1,0,0,0), 3: (0,0,0,1,0)}   # (a,b,c,d)~(a,c,b,d)
    s1 = {0: (0,0,0,1,0), 1: (0,1,0,0,0), 2: (0,0,1,0,0), 3: (1,0,0,0,0)}   # (a,b,c,d)~(d,b,c,a)
    s2 = {0: (1,0,0,0,1), 1: (0,1,0,0,-1), 2: (0,0,1,0,0), 3: (0,0,0,1,0), 4: (0,0,0,0,-1)}
    return [(s0, [0,1,2,3]), (s1, [0,1,2,3]), (s2, [0,1,2,3,4])]

def apply(mp, f):
    w = np.zeros(5, int)
    for i, c in enumerate(f):
        if c:
            if i not in mp: return None
            w += c * np.array(mp[i])
    return tuple(int(x) for x in w)

def formset(kind):
    F = set()
    if kind.startswith("supp"):
        k = int(kind[4:])
        for v in itertools.product([-1,0,1], repeat=5):
            if any(v) and sum(1 for x in v if x) <= k: F.add(canon(v))
    elif kind == "all":
        for v in itertools.product([-1,0,1], repeat=5):
            if any(v): F.add(canon(v))
    elif kind.startswith("q7"):
        import os
        F = set(tuple(f) for f in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "forms_q7_26.json"))))
        return sorted(F)
    elif kind.startswith("cert"):
        c = json.load(open(sys.argv[2] if len(sys.argv) > 2 else 'cert.json'))
        for r in c['rows']:
            for k in ['A','B','M','J','U_old','U_new','Joint','Glue']:
                for v in r.get(k, []): F.add(canon(v))
        for e in range(5):
            v = [0]*5; v[e] = 1; F.add(tuple(v))
        for vx in c['vertices']:
            for k in ['x','y','diff']: F.add(canon(vx[k]))
            F.add(canon([p+q for p,q in zip(vx['x'],vx['y'])]))
    # close under the law maps (a few rounds)
    for _ in range(int(kind.split(':')[1]) if ':' in kind else 2):
        new = set(F)
        for mp, dom in maps():
            for f in F:
                g = apply(mp, f)
                if g is not None and any(g): new.add(canon(g))
        F = new
    return sorted(f for f in F if f is not None)

def build(kind, extra_indep=True):
    F = formset(kind)
    lp = LP()
    Q = lp.add(Config("Q", 5, [], F))
    lp.polymatroid(Q)
    a, b, c, d, t = [tuple(int(i == j) for j in range(5)) for i in range(5)]
    def add(*fs): return tuple(sum(np.array(f) for f in fs))
    def neg(f): return tuple(-x for x in f)
    lp.cond_indep(Q, [b], [c], [a])
    lp.cond_indep(Q, [a], [d], [b, c])
    lp.cond_indep(Q, [a, b], [add(a, t), add(b, neg(t))], [add(a, b), c, d])
    for mp, dom in maps():
        lp.law_equal(Q, Q, mp, dom)
    v = lambda forms: lp.var(Q, Q.flat_of(forms))
    lp.equal([(1, v([add(a, neg(b))])), (-1, v([a, b]))])   # difference-injective
    return lp, Q, v, (a, b, c, d, t), add, neg

if __name__ == "__main__":
    kind = sys.argv[1]
    lp, Q, v, (a, b, c, d, t), add, neg = build(kind)
    ha, hb, hs, hd = v([a]), v([b]), v([add(a, b)]), v([add(a, neg(b))])
    lp.equal([(1, hd)], 1.0)
    res = lp.solve([(46, ha), (46, hb), (30, hs)])
    print("katz-tao objective min (46a+46b+30s)/d =", res.fun, " target 67")
