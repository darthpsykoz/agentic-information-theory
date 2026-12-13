"""Lower bounds Theta(G)^2 >= k*sqrt5 + m from induced subgraphs kC5 + (edgeless m) of the strong square G x G.

Exact search: enumerate all induced 5-cycles of G x G (49 vertices for n = 7); for k = 0, 1, 2 choose k vertex-disjoint
induced 5-cycles with no edges between them, then m = alpha of G x G restricted to the vertices adjacent to none of
them (exact maximum clique of the complement).  Theta(kC5 + mK1) = k sqrt5 + m (theta is additive and equals the
lower bound), and Theta(G)^2 = Theta(G x G) >= Theta of any induced subgraph.
Run: python3 c5_packing_square.py [graph6 ...]
"""
import networkx as nx, itertools, math, sys
from networkx.algorithms.clique import max_weight_clique

OPEN = ["Fh_gg", "FhEK_", "FlO[O", "FlgGg", "FhcYG", "FhUk_", "FhCKG", "FzM]W"]

def strong(G, H):
    P = nx.strong_product(G, H); return P

def alpha_on(P, S):
    if not S: return 0, []
    H = nx.complement(P.subgraph(S)); c, w = max_weight_clique(H, weight=None); return w, c

def induced_c5s(P):
    out = set()
    nodes = list(P.nodes())
    adj = {v: set(P[v]) for v in nodes}
    for a in nodes:
        for b in adj[a]:
            for c in adj[b]:
                if c == a or c in adj[a]: continue
                for d in adj[c]:
                    if d in (a, b) or d in adj[a] or d in adj[b]: continue
                    for e in adj[d] & adj[a]:
                        if e in (b, c) or e in adj[b] or e in adj[c]: continue
                        out.add(frozenset((a, b, c, d, e)))
    return list(out)

def best(G):
    P = strong(G, G); V = set(P.nodes()); adj = {v: set(P[v]) | {v} for v in V}
    a2, I = alpha_on(P, list(V))
    res = {0: (a2, None)}
    cyc = induced_c5s(P)
    b1 = (-1, None)
    for C in cyc:
        free = V - set().union(*(adj[v] for v in C))
        m, I = alpha_on(P, list(free))
        if m > b1[0]: b1 = (m, (sorted(C), sorted(I)))
    res[1] = b1
    # k = 2: pairs of disjoint, mutually non-adjacent cycles (prune by bound)
    b2 = (-1, None)
    closed = {C: set().union(*(adj[v] for v in C)) for C in cyc}
    for i, C in enumerate(cyc):
        for D in cyc[i + 1:]:
            if D & closed[C]: continue
            free = V - closed[C] - closed[D]
            if len(free) <= b2[0]: continue
            m, I = alpha_on(P, list(free))
            if m > b2[0]: b2 = (m, (sorted(C), sorted(D), sorted(I)))
    res[2] = b2
    return len(cyc), res

if __name__ == "__main__":
    for g6 in (sys.argv[1:] or OPEN):
        G = nx.from_graph6_bytes(g6.encode())
        ncyc, res = best(G)
        vals = {k: (k * math.sqrt(5) + res[k][0]) for k in res if res[k][0] >= 0}
        k = max(vals, key=vals.get)
        print("%s  #inducedC5(GxG)=%d  alpha2=%d  best m for k=1: %d, k=2: %d  ->  Theta >= sqrt(%d*sqrt5+%d) = %.5f"
              % (g6, ncyc, res[0][0], res[1][0], res[2][0], k, res[k][0], math.sqrt(vals[k])))
        if k > 0: print("    witness:", res[k][1])
