"""Orthogonality graphs of non-isotropic projective points and Lovasz theta screening.

G has an edge between distinct points that are NOT orthogonal; K = complement(G)
joins orthogonal points.  The Gram matrix fits G, so Theta(G[W]) <= r over F_q.
"""
import itertools
import numpy as np
import cvxpy as cp


def theta(n, edges, w=None):
    """Weighted Lovasz theta: max sum sqrt(w_i w_j) X_ij, X psd, tr X = 1, X_ij = 0 on edges."""
    if n == 0:
        return 0.0
    if w is None:
        w = np.ones(n)
    s = np.sqrt(np.asarray(w, float))
    X = cp.Variable((n, n), symmetric=True)
    cons = [X >> 0, cp.trace(X) == 1] + [X[i, j] == 0 for i, j in edges]
    p = cp.Problem(cp.Maximize(cp.sum(cp.multiply(np.outer(s, s), X))), cons)
    p.solve(solver='CLARABEL')
    return p.value


def theta_fast(n, edges, w=None):
    """Same SDP as theta(), posed directly to Clarabel (upper-triangle, column-major svec)."""
    import clarabel
    import scipy.sparse as sp
    if n == 0:
        return 0.0
    if w is None:
        w = np.ones(n)
    s = np.sqrt(np.asarray(w, float))
    E = set((min(i, j), max(i, j)) for i, j in edges)
    var = [(i, j) for j in range(n) for i in range(j + 1) if (i, j) not in E]
    idx = {p: k for k, p in enumerate(var)}
    nv = len(var)
    c = np.array([-(s[i] * s[j] * (1 if i == j else 2)) for i, j in var])
    rows, cols, vals = [], [], []
    # zero cone: trace = 1
    for i in range(n):
        rows.append(0); cols.append(idx[(i, i)]); vals.append(1.0)
    b = [1.0]
    # PSD triangle: s = svec(X) = -A x  =>  A = -svec map
    r = 1
    for j in range(n):
        for i in range(j + 1):
            if (i, j) in idx:
                rows.append(r); cols.append(idx[(i, j)]); vals.append(-(1.0 if i == j else np.sqrt(2)))
            b.append(0.0)
            r += 1
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nv))
    P = sp.csc_matrix((nv, nv))
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    solver = clarabel.DefaultSolver(P, c, A, np.array(b), [clarabel.ZeroConeT(1), clarabel.PSDTriangleConeT(n)], settings)
    sol = solver.solve()
    return -sol.obj_val


def F4mul(a, b):
    if a == 0 or b == 0:
        return 0
    log = {1: 0, 2: 1, 3: 2}
    return [1, 2, 3][(log[a] + log[b]) % 3]


def proj_points(q, r):
    pts = []
    for v in itertools.product(range(q), repeat=r):
        if any(v):
            if next(x for x in v if x) == 1:
                pts.append(v)
    return pts


def geom(q, r, form):
    """form: 'sum' (identity), 'minus' (last coeff -1), 'nonsq' (last coeff a nonsquare),
    'herm' (F_4 Hermitian, q must be 4)."""
    pts = proj_points(q, r)
    if form == 'antiflag':  # universal rank-r graph over prime F_q: pairs (u, v), u.v != 0
        dot = lambda a, b: sum(x * y for x, y in zip(a, b)) % q
        V = [(u, v) for u in pts for v in pts if dot(u, v) != 0]
        n = len(V)
        orth = [[i != j and dot(V[i][0], V[j][1]) == 0 and dot(V[j][0], V[i][1]) == 0 for j in range(n)]
                for i in range(n)]
        return V, orth
    if form == 'herm':
        def B(u, v):
            s = 0
            for a, b in zip(u, v):
                s ^= F4mul(a, F4mul(b, b))
            return s
    else:
        coef = [1] * r
        if form == 'minus':
            coef[-1] = -1
        if form == 'nonsq':
            sq = {(x * x) % q for x in range(1, q)}
            coef[-1] = next(c for c in range(2, q) if c not in sq)

        def B(u, v):
            return sum(c * a * b for c, a, b in zip(coef, u, v)) % q
    V = [p for p in pts if B(p, p) != 0]
    n = len(V)
    orth = [[i != j and B(V[i], V[j]) == 0 and B(V[j], V[i]) == 0 for j in range(n)] for i in range(n)]
    return V, orth


def sub_edges(W, rel, want):
    W = list(W)
    return [(a, b) for a in range(len(W)) for b in range(a + 1, len(W)) if rel[W[a]][W[b]] == want]


if __name__ == '__main__':
    for (q, r, form) in [(2, 3, 'sum'), (2, 4, 'sum'), (2, 5, 'sum'), (3, 3, 'sum'), (3, 3, 'nonsq'),
                         (3, 4, 'sum'), (3, 4, 'minus'), (4, 3, 'herm'), (5, 3, 'sum'), (5, 3, 'nonsq'),
                         (7, 3, 'sum'), (2, 6, 'sum'), (4, 4, 'herm')]:
        V, orth = geom(q, r, form)
        n = len(V)
        tG = theta(n, sub_edges(range(n), orth, False))
        tK = theta(n, sub_edges(range(n), orth, True))
        print(q, r, form, 'n=', n, 'theta(G)=%.4f theta(K)=%.4f' % (tG, tK), 'r*thetaK=%.3f' % (r * tK), flush=True)
