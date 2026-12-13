"""Exact alpha(G[W] x K[W']) (strong product) by MILP with edge + triangle-free clique cuts (HiGHS)."""
import itertools
import numpy as np
import networkx as nx
from scipy.optimize import milp, LinearConstraint, Bounds
import scipy.sparse as sp


def strong_product_alpha(nG, adjG, nH, adjH, time_limit=120):
    """adjG(i,j), adjH(a,b): adjacency predicates for distinct vertices.  Returns (alpha, solution)."""
    verts = [(g, h) for g in range(nG) for h in range(nH)]
    P = nx.Graph()
    P.add_nodes_from(range(len(verts)))
    for x, y in itertools.combinations(range(len(verts)), 2):
        (g, h), (g2, h2) = verts[x], verts[y]
        cg = g == g2 or adjG(g, g2)
        ch = h == h2 or adjH(h, h2)
        if cg and ch:
            P.add_edge(x, y)
    # clique constraints from maximal cliques (enumerate; product of small graphs is fine)
    rows, cols = [], []
    k = 0
    for C in nx.find_cliques(P):
        if len(C) >= 2:
            for v in C:
                rows.append(k)
                cols.append(v)
            k += 1
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(k, len(verts)))
    res = milp(c=-np.ones(len(verts)), constraints=LinearConstraint(A, -np.inf, 1),
               integrality=np.ones(len(verts)), bounds=Bounds(0, 1),
               options={'time_limit': time_limit})
    sol = [verts[i] for i in range(len(verts)) if res.x is not None and res.x[i] > 0.5]
    # independent check
    for (g, h), (g2, h2) in itertools.combinations(sol, 2):
        assert not ((g == g2 or adjG(g, g2)) and (h == h2 or adjH(h, h2)))
    return len(sol), sol, res.status, -res.mip_dual_bound if hasattr(res, 'mip_dual_bound') and res.mip_dual_bound is not None else None
