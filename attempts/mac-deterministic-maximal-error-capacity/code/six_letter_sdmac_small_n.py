r"""Exact small-length zero-error frontiers for two controller-revealed deterministic MACs with the SAME
average-error region conv U_Q {R1 <= Q(0) + Q(1) log2 3, R2 <= h(Q(0))}:

  * 'P4'    : the Ahlswede--Cai six-letter regular sd-MAC {012|345}, {01|23|45} with duplicate inputs merged.
              Inputs A,B,C,D = 0,1,2,3.  State 0 reveals b = [0,0,1,1];  state 1 reveals c = [0,1,1,2].
  * 'prism' : X = F2 x F3 (6 letters (alpha,gamma)); state 0 reveals alpha, state 1 reveals gamma.
              Coset/linear constructions give cl C_max = C_avg here (codex-open-network 2026-12-02, Claim 1).

For every state set A (subset of {0,1}^n, one representative per coordinate-permutation orbit), the largest
user-1 code C that is zero-error against every s in A is a maximum independent set of the graph joining x ~ x'
iff some s in A has phi_{s_t}(x_t) = phi_{s_t}(x'_t) for all t.  The Pareto frontier of (|A|, |C|) is printed,
together with the rate point (log|C|/n, log|A|/n), the P4 single-letter coset region G' (Claim 2 of
2026-12-12-claude-opus-5-5-six-letter-sdmac.md; printed also on prism rows for comparison only) and the
average-error boundary R_a, evaluated at R2 = log|A|/n.

Any frontier point is a rate point of cl C_max (finite zero-error codes; Claim 1 of
2026-12-08-claude-opus-5-5-finite-codes-and-corner.md, Lean-checked for arbitrary DM-MACs).

Usage: python3 six_letter_sdmac_small_n.py <nmax_P4> <nmax_prism>     (the log was produced with 3 2)
"""
import itertools, math, sys, time
import networkx as nx

L2 = math.log2
CH = {'P4': ([0, 0, 1, 1], [0, 1, 1, 2]), 'prism': ([0, 0, 0, 1, 1, 1], [0, 1, 2, 0, 1, 2])}


def h(p):
    return 0.0 if p <= 0 or p >= 1 else -p * L2(p) - (1 - p) * L2(1 - p)


def frontier(name, n):
    phi = CH[name]
    k = len(phi[0])
    V = list(itertools.product(range(k), repeat=n))
    S = list(itertools.product((0, 1), repeat=n))
    Sidx = {s: i for i, s in enumerate(S)}
    conf = {}
    for i, j in itertools.combinations(range(len(V)), 2):
        x, y = V[i], V[j]
        ss = [si for si, s in enumerate(S) if all(phi[s[t]][x[t]] == phi[s[t]][y[t]] for t in range(n))]
        if ss:
            conf[(i, j)] = ss
    best, seen = {}, set()
    perms = list(itertools.permutations(range(n)))
    for mask in range(1, 1 << len(S)):
        A = [si for si in range(len(S)) if mask >> si & 1]
        key = min(tuple(sorted(Sidx[tuple(S[si][p[t]] for t in range(n))] for si in A)) for p in perms)
        if key in seen:
            continue
        seen.add(key)
        Aset = set(A)
        G = nx.Graph()
        G.add_nodes_from(range(len(V)))
        G.add_edges_from(e for e, ss in conf.items() if any(si in Aset for si in ss))
        m = len(nx.max_weight_clique(nx.complement(G), weight=None)[0])
        a = len(A)
        if best.get(a, 0) < m:
            best[a] = m
    return sorted((a, m) for a, m in best.items()
                  if not any(a2 >= a and m2 >= m and (a2, m2) != (a, m) for a2, m2 in best.items()))


def _curve(N=4000):
    return [(h(q / N / 2), (1 - q / N / 2) * L2(3)) for q in range(N + 1)]


def Gprime_R1(r2):
    """Upper concave envelope (R1 as a function of R2) of {(R2,R1)=(1,1)} and {(h(q),(1-q)log3): q<=1/2}."""
    pts = sorted(set([(1.0, 1.0)] + _curve()))
    best = 0.0
    for p in pts:
        if abs(p[0] - r2) < 1e-15:
            best = max(best, p[1])
    for p in pts:
        if p[0] > r2:
            continue
        for q in pts:
            if q[0] <= r2 or q[0] == p[0]:
                continue
            lam = (r2 - p[0]) / (q[0] - p[0])
            best = max(best, p[1] + lam * (q[1] - p[1]))
    return best


def Ra_R1(r2, N=4000):
    """R_a boundary: max over q in [0,1/2] with h(q) >= r2 of q + (1-q) log2 3 (this curve is concave in R2)."""
    return max(q / N / 2 + (1 - q / N / 2) * L2(3) for q in range(N + 1) if h(q / N / 2) >= r2 - 1e-12)


if __name__ == '__main__':
    nP, nQ = int(sys.argv[1]), int(sys.argv[2])
    for name, nmax in (('P4', nP), ('prism', nQ)):
        for n in range(1, nmax + 1):
            t = time.time()
            F = frontier(name, n)
            print(f"{name} n={n} ({time.time() - t:.1f}s): frontier (|A|,|C|) = {F}")
            for a, m in F:
                r2, r1 = L2(a) / n, L2(m) / n
                g = Gprime_R1(r2)
                print(f"   R2={r2:.4f} R1={r1:.4f}   G'(R2)={g:.4f}  Ra(R2)={Ra_R1(r2):.4f}  outside G': {r1 > g + 1e-9}")
