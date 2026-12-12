"""SDP-free exact census of Shannon capacity on all graphs with at most 7 vertices.

Every value is a number a + b*sqrt(5) (a, b nonnegative integers), represented exactly as the pair (a, b).
Only the following exact rules are used (no semidefinite programming, no floating point decisions):

  R1  alpha(G) <= Theta(G) <= cc(G)       cc = clique cover number = chromatic number of the complement.
  R2  join:   Theta(G1 v G2) = max(Theta(G1), Theta(G2))                     (Shannon 1956).
  R3  union:  Theta(A + B) = Theta(A) + alpha(B)  when cc(B) = alpha(B)       (B is cohomomorphically equivalent
      to the edgeless graph on alpha(B) vertices; additivity against an edgeless graph, crown attempt Claim 3).
  R4  crown:  Theta(G) = |C| + Theta(G - C - N(C))                            (2026-12-08 crown attempt, Lean-checked).
  R5  co-core: if the complement of G is not a core, Theta(G) = Theta(G - v) for a vertex v outside the image of a
      non-surjective endomorphism of the complement (cohomomorphic equivalence with an induced subgraph).
  R6  sandwich: L(G) <= Theta(G) <= U(G) with
        L: alpha(G); Theta(H) for induced subgraphs H (recursively exact); and Theta(H) for a reference graph H with a
           cohomomorphism H -> G (homomorphism complement(H) -> complement(G));
        U: cc(G); and Theta(H) for any reference graph H with a cohomomorphism G -> H, i.e. a graph homomorphism
           complement(G) -> complement(H), where H ranges over C5 + (edgeless r) (Theta = sqrt5 + r, Lovasz 1979 + R3).
  R7  Haemers: Theta(G) <= minrank over GF(2) (structured search for a fitting matrix of rank alpha).
      R7 is only used when the target value is the integer alpha.

Theta(C5) = sqrt5 is Lovasz's theorem (Lean: InfoTheory.Known, `Theta(C5) = sqrt 5`).
Graphs on which these rules do not meet are reported as OPEN, together with their best exact bounds.
Run: python3 exact7_census.py   (networkx atlas, 1252 nonempty graphs).
"""
from itertools import combinations, product
import networkx as nx
import math, sys

def val(x):
    return x[0] + x[1] * math.sqrt(5)

def vlt(x, y):  # exact comparison of a+b*sqrt5 numbers (a,b integers)
    da, db = y[0] - x[0], y[1] - x[1]   # y - x = da + db sqrt5 > 0 ?
    if db == 0: return da > 0
    if da >= 0 and db >= 0: return True
    if da <= 0 and db <= 0: return False
    if da > 0: return da * da > 5 * db * db
    return 5 * db * db > da * da

def vmax(x, y): return y if vlt(x, y) else x

def indep_sets(G):
    nodes = list(G.nodes())
    out = [frozenset()]
    for r in range(1, len(nodes) + 1):
        for J in combinations(nodes, r):
            if all(not G.has_edge(a, b) for a, b in combinations(J, 2)): out.append(frozenset(J))
    return out

def alpha(G): return max(len(J) for J in indep_sets(G))

def chrom(H):
    """exact chromatic number by trying k colours with backtracking"""
    nodes = sorted(H.nodes(), key=lambda v: -H.degree(v)); n = len(nodes)
    if n == 0: return 0
    for k in range(1, n + 1):
        col = {}
        def bt(i):
            if i == n: return True
            v = nodes[i]
            for c in range(k):
                if all(col.get(u) != c for u in H[v]):
                    col[v] = c
                    if bt(i + 1): return True
                    del col[v]
            return False
        if bt(0): return k
    return n

def cc(G): return chrom(nx.complement(G))

def hom_exists(A, B):
    """graph homomorphism A -> B (backtracking)"""
    an = sorted(A.nodes(), key=lambda v: -A.degree(v)); bn = list(B.nodes()); f = {}
    def bt(i):
        if i == len(an): return True
        v = an[i]
        for w in bn:
            if all(f[u] in B[w] for u in A[v] if u in f):
                f[v] = w
                if bt(i + 1): return True
                del f[v]
        return False
    return bt(0)

def noncore_vertex(G):
    """vertex v such that complement(G) retracts into complement(G - v): exists hom compl(G) -> compl(G - v)."""
    Gc = nx.complement(G)
    for v in G.nodes():
        if hom_exists(Gc, Gc.subgraph([u for u in Gc if u != v])): return v
    return None

def find_crown(G):
    best = None
    for J in indep_sets(G):
        if not J: continue
        N = set().union(*(set(G[v]) for v in J)) - J
        s = len(N) - len(J)
        if s <= 0 and (best is None or (s, len(J)) < (best[0], len(best[1]))): best = (s, J, N)
    if best is None: return None
    _, C, H = best
    B = nx.Graph(); B.add_nodes_from(("h", h) for h in H); B.add_nodes_from(("c", c) for c in C)
    B.add_edges_from((("h", h), ("c", c)) for h in H for c in C if G.has_edge(h, c))
    M = nx.bipartite.maximum_matching(B, top_nodes=[("h", h) for h in H])
    assert all(("h", h) in M for h in H)
    return C, H

def minrank2_eq_alpha(G, a):
    """Is there a fitting matrix over GF(2) of rank alpha?  M = L R^T on a max independent set I (see attempt)."""
    for I in [J for J in indep_sets(G) if len(J) == a][:1]:
        I = sorted(I); O = [v for v in G if v not in I]
        slots = [(v, k) for v in O for k, i in enumerate(I) if G.has_edge(v, i)]
        for x in product((0, 1), repeat=len(slots)):
            L = {v: [0] * a for v in O}
            for (v, k), b in zip(slots, x): L[v][k] = b
            if any(not any(L[v]) for v in O): continue
            for y in product((0, 1), repeat=len(slots)):
                R = {v: [0] * a for v in O}
                for (v, k), b in zip(slots, y): R[v][k] = b
                ok = True
                for v in O:
                    for w in O:
                        s = sum(L[v][k] * R[w][k] for k in range(a)) & 1
                        if (v == w and s == 0) or (v != w and not G.has_edge(v, w) and s):
                            ok = False; break
                    if not ok: break
                if ok: return True
    return False

C5 = nx.cycle_graph(5)
REFS = []
for r in range(0, 3):
    H = nx.disjoint_union(C5, nx.empty_graph(r)); REFS.append((H, (r, 1)))

memo = {}
def key(G):
    h = nx.weisfeiler_lehman_graph_hash(G) + "|%d|%d" % (G.number_of_nodes(), G.number_of_edges())
    for H, v in memo.get(h, []):
        if nx.is_isomorphic(G, H): return h, v
    return h, None

def theta_exact(G):
    """returns (lo, hi, rule) with lo, hi exact a+b sqrt5 pairs; lo == hi means determined."""
    G = nx.convert_node_labels_to_integers(G); n = G.number_of_nodes()
    if n == 0: return ((0, 0), (0, 0), "empty")
    h, v = key(G)
    if v is not None: return v
    res = _theta(G)
    memo.setdefault(h, []).append((G, res)); return res

def sub(G, S): return nx.convert_node_labels_to_integers(G.subgraph(S).copy())

def _theta(G):
    n = G.number_of_nodes(); a = alpha(G); c = cc(G)
    if a == c: return ((a, 0), (a, 0), "alpha=cc")
    comps = list(nx.connected_components(G))
    if len(comps) > 1:
        vals = [(theta_exact(sub(G, S)), S) for S in comps]
        exact_int = [x for x in vals if x[0][2] == "alpha=cc"]
        rest = [x for x in vals if x[0][2] != "alpha=cc"]
        if len(rest) == 1 and rest[0][0][0] == rest[0][0][1]:
            m = sum(x[0][0][0] for x in exact_int)
            t = rest[0][0][0]; return ((t[0] + m, t[1]), (t[0] + m, t[1]), "union+edgeless")
    cc_ = list(nx.connected_components(nx.complement(G)))
    if len(cc_) > 1:
        vals = [theta_exact(sub(G, S)) for S in cc_]
        if all(x[0] == x[1] for x in vals):
            m = vals[0][0]
            for x in vals[1:]: m = vmax(m, x[0])
            return (m, m, "join")
    cr = find_crown(G)
    if cr is not None:
        C, H = cr; rest = [v for v in G if v not in C and v not in H]
        t = theta_exact(sub(G, rest)) if rest else ((0, 0), (0, 0), "empty")
        k = len(C)
        return ((t[0][0] + k, t[0][1]), (t[1][0] + k, t[1][1]), "crown")
    v = noncore_vertex(G)
    if v is not None:
        t = theta_exact(sub(G, [u for u in G if u != v])); return (t[0], t[1], "co-core")
    # sandwich
    lo = (a, 0)
    for u in G.nodes():
        t = theta_exact(sub(G, [w for w in G if w != u]))
        lo = vmax(lo, t[0])
    hi = (c, 0); Gc = nx.complement(G)
    for H, tv in REFS:
        if vlt(tv, hi) and hom_exists(Gc, nx.complement(H)): hi = tv
        if vlt(lo, tv) and hom_exists(nx.complement(H), Gc): lo = tv
    if lo == hi: return (lo, hi, "sandwich")
    if lo == (a, 0) and minrank2_eq_alpha(G, a): return (lo, lo, "haemers-gf2")
    return (lo, hi, "OPEN")

def crosscheck_with_theta():
    """Consistency check only (not part of the proof): every exact value should equal the numerical Lovasz theta
    of the 2026-12-06 census (Theta = theta on all settled graphs there); also prints irrational values."""
    from collections import Counter
    from small_graph_census import theta
    dist = Counter(); worst = 0.0
    for G in nx.graph_atlas_g()[1:]:
        lo, hi, rule = theta_exact(G)
        if lo != hi: continue
        t = theta(G); worst = max(worst, abs(t - val(lo)))
        dist[(G.number_of_nodes(), lo)] += 1
    print("crosscheck: max |exact value - numerical theta| over settled graphs: %.2e" % worst)
    print("irrational values (n, (a,b) = a+b*sqrt5): count")
    for k in sorted(dist):
        if k[1][1]: print("  ", k, dist[k])


if __name__ == "__main__":
    from collections import Counter
    rules = Counter(); openl = []
    for G in nx.graph_atlas_g()[1:]:
        lo, hi, rule = theta_exact(G)
        rules[(G.number_of_nodes(), rule)] += 1
        if lo != hi:
            openl.append((nx.to_graph6_bytes(G, header=False).decode().strip(), lo, hi, alpha(G)))
    print("rule counts (n, rule):")
    for k in sorted(rules): print("  ", k, rules[k])
    print("graphs:", sum(rules.values()), "open:", len(openl))
    for g6, lo, hi, a in openl:
        print("  OPEN %s alpha=%d  %.6f <= Theta <= %.6f   lo=%s hi=%s" % (g6, a, val(lo), val(hi), lo, hi))
    if "--crosscheck" in sys.argv:
        crosscheck_with_theta()
