"""Screen small partners X against a rank-r orthogonality graph G (all non-isotropic points).

An independent set of the strong product G x X is a family of sets S_x (x in V(X)) of points
such that S_x u S_y is a pairwise-orthogonal family of distinct points whenever x = y or x ~ y.
If alpha(G x X) > r * theta(X) then (G[img], X) is strictly supermultiplicative, where img is
the set of points used (Theta(G[img]) <= r by the Gram matrix), on |img| + |X| vertices.

MILP (HiGHS): maximise sum y[g,x] with
  * for each maximal clique C of X and each point g:   sum_{x in C} y[g,x] <= 1
  * for each maximal clique C of X and non-orthogonal pair g,g':  sum_{x in C} (y[g,x]+y[g',x]) <= 1
    (a non-orthogonal pair cannot both appear inside one X-clique)
  * rank cut: for each maximal clique C of X: sum_{x in C, g} y[g,x] <= r.
Usage: python3 partner_screen.py q r form time_limit
"""
import sys
import itertools
import numpy as np
import networkx as nx
import scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
from geo import geom, theta_fast


def alpha_GX(V, orth, r, X, time_limit=60):
    N = len(V)
    nodes = list(X.nodes())
    pos = {x: i for i, x in enumerate(nodes)}
    n = len(nodes)
    var = lambda g, x: g * n + pos[x]
    rows, cols = [], []
    k = 0
    cliques = [C for C in nx.find_cliques(X)]
    nonorth = [(g, h) for g in range(N) for h in range(g + 1, N) if not orth[g][h]]
    for C in cliques:
        for g in range(N):
            for x in C:
                rows.append(k); cols.append(var(g, x))
            k += 1
        for g, h in nonorth:
            for x in C:
                rows.append(k); cols.append(var(g, x))
                rows.append(k); cols.append(var(h, x))
            k += 1
    ub = [1.0] * k
    for C in cliques:
        for g in range(N):
            for x in C:
                rows.append(k); cols.append(var(g, x))
        k += 1
        ub.append(float(r))
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(k, N * n))
    res = milp(c=-np.ones(N * n), constraints=LinearConstraint(A, -np.inf, np.array(ub)),
               integrality=np.ones(N * n), bounds=Bounds(0, 1), options={'time_limit': time_limit})
    if res.x is None:
        return 0, [], res.status, None
    words = [(g, nodes[i]) for g in range(N) for i in range(n) if res.x[g * n + i] > 0.5]
    for (g, x), (h, y) in itertools.combinations(words, 2):  # independent-set check
        assert not ((g == h or not orth[g][h]) and (x == y or X.has_edge(x, y)))
    bound = -res.mip_dual_bound if getattr(res, 'mip_dual_bound', None) is not None else None
    return len(words), words, res.status, bound


def partners():
    out = []
    out.append(('Petersen', nx.petersen_graph()))
    for n in range(5, 13):
        seen = []
        half = list(range(1, n // 2 + 1))
        for mask in range(1, 2 ** len(half)):
            S = [half[i] for i in range(len(half)) if mask >> i & 1]
            X = nx.circulant_graph(n, S)
            if not nx.is_connected(X) or not nx.is_connected(nx.complement(X)):
                continue
            if any(nx.is_isomorphic(X, Y) for Y in seen):
                continue
            seen.append(X)
            out.append(('C%d%s' % (n, S), X))
    return out


if __name__ == '__main__':
    q, r, form, tl = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], float(sys.argv[4])
    V, orth = geom(q, r, form)
    for name, X in partners():
        n = X.number_of_nodes()
        th = theta_fast(n, list(X.edges()))
        om = max(len(C) for C in nx.find_cliques(X))
        need = int(np.floor(r * th + 1e-6)) + 1
        if need > r * n / om + 1e-9:  # alpha(G x X) <= alpha(G) * chi_bar_f(X) = r n / omega (vertex-transitive)
            continue
        a, words, st, bd = alpha_GX(V, orth, r, X, tl)
        img = sorted(set(g for g, _ in words))
        flag = 'HIT' if a >= need else ''
        print(name, 'n=%d r*theta=%.4f need=%d alpha>=%d status=%s dualbound=%s |img|=%d %s'
              % (n, r * th, need, a, st, bd, len(img), flag), flush=True)
