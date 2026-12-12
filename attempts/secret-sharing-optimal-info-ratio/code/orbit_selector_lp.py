"""Symmetry-reduced full Shannon LP for selector access structures.

The LP is convex and invariant under the automorphism group G given below, so its optimum is
attained at a G-invariant polymatroid; we therefore use one variable per G-orbit of subsets
(this is exact, not a relaxation).  Constraints: all elemental Shannon inequalities (mapped to
orbits and deduplicated), H(S)=1, exact reconstruction/privacy equalities, H(p) <= t for every
participant p; minimise t.

Structures (cyclic family): data X_i, Y_i (i in Z_m), one singleton helper per shift s in D,
selecting M_s = {(Y_i, X_{i+s})}.  A coalition is qualified iff it contains h_s and meets every
edge of M_s for some s.  cyclic(k, {0..k-1}) is Williamson's Gamma_k; cyclic(m, {0,1}) is the
"two selectors on an alternating 2m-cycle" structure.

Group used: translations X_i -> X_{i+1}, Y_i -> Y_{i+1} (helpers fixed) and the reflection
X_i <-> Y_{-i} (maps M_s to itself).  Both preserve every selector, hence the access structure.

usage: python3 orbit_selector_lp.py m s1,s2,...  [sum]
"""
import sys, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def build(m, shifts):
    g = len(shifts); N = 2 * m + g; n = N + 1
    X = lambda i: 1 + i % m; Y = lambda i: 1 + m + i % m; Hh = lambda j: 1 + 2 * m + j
    sel = [(1 << Hh(j), [(Y(i), X(i + s)) for i in range(m)]) for j, s in enumerate(shifts)]
    perms = []
    ident = list(range(n))
    tr = ident[:]
    for i in range(m): tr[X(i)] = X(i + 1); tr[Y(i)] = Y(i + 1)
    rf = ident[:]
    for i in range(m): rf[X(i)] = Y(-i); rf[Y(i)] = X(-i)
    # generate group
    G = {tuple(ident)}; frontier = [tuple(ident)]
    while frontier:
        new = []
        for p in frontier:
            for q in (tr, rf):
                c = tuple(q[p[t]] for t in range(n))
                if c not in G: G.add(c); new.append(c)
        frontier = new
    return n, sel, sorted(G)


def qualified_masks(n, sel):
    nv = 1 << n; masks = np.arange(nv)
    q = np.zeros(nv, dtype=bool)
    for hm, E in sel:
        ok = (masks & hm) == hm
        for u, v in E: ok &= ((masks >> u) & 1 | (masks >> v) & 1).astype(bool)
        q |= ok
    return q


def orbit_ids(n, G):
    nv = 1 << n; masks = np.arange(nv, dtype=np.int64)
    best = masks.copy()
    for p in G:
        img = np.zeros(nv, dtype=np.int64)
        for t in range(n): img |= ((masks >> t) & 1) << p[t]
        best = np.minimum(best, img)
    reps, oid = np.unique(best, return_inverse=True)
    global REPS; REPS = reps
    return oid, len(reps)


def solve(m, shifts, objective="max"):
    t0 = time.time()
    n, sel, G = build(m, shifts)
    nv = 1 << n; full = nv - 1
    oid, no = orbit_ids(n, G)
    q = qualified_masks(n, sel)
    rows = []
    masks = np.arange(nv, dtype=np.int64)
    for i in range(n):
        for j in range(i + 1, n):
            K = masks[((masks >> i) & 1) == 0]; K = K[((K >> j) & 1) == 0]
            a = oid[K | (1 << i) | (1 << j)]; b = oid[K]
            c = oid[K | (1 << i)]; d = oid[K | (1 << j)]
            lo = np.minimum(c, d); hi = np.maximum(c, d)
            rows.append(np.stack([a, b, lo, hi], 1))
    E = np.unique(np.vstack(rows), axis=0)
    # drop trivial rows where (a,b) == (lo,hi) as multisets
    nontriv = ~(((E[:, 0] == E[:, 2]) & (E[:, 1] == E[:, 3])) | ((E[:, 0] == E[:, 3]) & (E[:, 1] == E[:, 2])))
    E = E[nontriv]
    tvar = no
    R, C, V = [], [], []; r = 0
    # submodularity: H(Kij) + H(K) - H(Ki) - H(Kj) <= 0
    for (a, b, lo, hi) in E:
        R += [r, r, r, r]; C += [a, b, lo, hi]; V += [1, 1, -1, -1]; r += 1
    # monotonicity H(full) >= H(full - i)
    for i in range(n):
        R += [r, r]; C += [oid[full ^ (1 << i)], oid[full]]; V += [1, -1]; r += 1
    bub = [0.0] * r
    ndata = 2 * m
    if objective == "max":
        for p in range(1, n):
            R += [r, r]; C += [oid[1 << p], tvar]; V += [1, -1]; r += 1; bub.append(0.0)
    elif objective.startswith("data:"):
        # minimise max data share subject to every helper share <= beta
        beta = float(objective[5:])
        for p in range(1, n):
            if p <= ndata:
                R += [r, r]; C += [oid[1 << p], tvar]; V += [1, -1]; r += 1; bub.append(0.0)
            else:
                R += [r]; C += [oid[1 << p]]; V += [1]; r += 1; bub.append(beta)
    A_ub = csr_matrix((V, (R, C)), shape=(r, no + 1)).tocsr()
    A_ub.sum_duplicates()
    ER, EC, EV, be = [], [], [], []; e = 0
    ER += [e]; EC += [oid[0]]; EV += [1]; be.append(0); e += 1
    ER += [e]; EC += [oid[1]]; EV += [1]; be.append(1); e += 1
    seen = set()
    for msk in range(2, nv, 2):
        key = oid[msk]
        if key in seen: continue
        seen.add(key)
        ER += [e, e]; EC += [oid[msk | 1], oid[msk]]; EV += [1, -1]; be.append(0 if q[msk] else 1); e += 1
    A_eq = csr_matrix((EV, (ER, EC)), shape=(e, no + 1))
    c = np.zeros(no + 1)
    if objective == "sum":
        for p in range(1, n): c[oid[1 << p]] += 1
    else: c[tvar] = 1
    res = linprog(c, A_ub=A_ub, b_ub=np.array(bub), A_eq=A_eq, b_eq=np.array(be, float),
                  bounds=[(0, None)] * (no + 1), method="highs")
    if res.x is None: raise SystemExit(res.message)
    singles = {p: res.x[oid[1 << p]] for p in range(1, n)}
    global LAST
    LAST = dict(c=c, A_ub=A_ub, b_ub=np.array(bub), A_eq=A_eq, b_eq=np.array(be, float), res=res, reps=REPS, ndata=2 * m, n=n)
    return res.fun, singles, (n, len(G), no, r, time.time() - t0)


LAST = None


if __name__ == "__main__":
    m = int(sys.argv[1]); shifts = [int(t) for t in sys.argv[2].split(",")]
    obj = sys.argv[3] if len(sys.argv) > 3 else "max"   # "max", "sum", or "data:<beta>"
    val, singles, info = solve(m, shifts, obj)
    n, gs, no, r, dt = info
    print("cyclic m=%d shifts=%s participants=%d |G|=%d orbits=%d rows=%d  %s = %.6f  (%.1fs)"
          % (m, shifts, n - 1, gs, no, r, obj, val, dt))
    print("   singleton entropies at optimum:", [round(float(singles[p]), 4) for p in sorted(singles)])
