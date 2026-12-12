"""Heuristic search for large independent sets in the strong cube G x G x G (343 vertices for n = 7).

Iterated local search in the style of Andrade-Resende-Werneck: perturb by forcing a random non-solution vertex in,
then apply (1,2)-swaps (remove one solution vertex, insert two free vertices) until none applies.
Any set found is re-verified exactly as an independent set of the strong cube; it only proves LOWER bounds.
Run: python3 cube_ils.py <graph6> <target> <seconds> <seed>   or   python3 cube_ils.py --batch 45 2
"""
import networkx as nx, itertools, random, sys, time

def strong_power_adj(G, k):
    n = G.number_of_nodes(); V = list(itertools.product(range(n), repeat=k)); idx = {v: i for i, v in enumerate(V)}
    close = [[i == j or G.has_edge(i, j) for j in range(n)] for i in range(n)]
    N = len(V); adj = [0] * N
    for a in range(N):
        va = V[a]; m = 0
        for b in range(N):
            if a != b and all(close[x][y] for x, y in zip(va, V[b])): m |= 1 << b
        adj[a] = m
    return V, adj

def verify(V, G, S):
    for a, b in itertools.combinations(S, 2):
        if all(x == y or G.has_edge(x, y) for x, y in zip(V[a], V[b])): return False
    return True

def ils(adj, N, target, seconds, seed):
    rng = random.Random(seed)
    sol = set(); tight = [0] * N   # tight[v] = number of solution neighbours
    def add(v):
        sol.add(v); m = adj[v]
        while m:
            b = m & -m; tight[b.bit_length() - 1] += 1; m ^= b
    def rem(v):
        sol.discard(v); m = adj[v]
        while m:
            b = m & -m; tight[b.bit_length() - 1] -= 1; m ^= b
    order = list(range(N)); rng.shuffle(order)
    for v in order:
        if tight[v] == 0 and v not in sol: add(v)
    best = set(sol); t0 = time.time()
    def local():
        improved = True
        while improved:
            improved = False
            free = [v for v in range(N) if v not in sol and tight[v] == 0]
            if free: add(rng.choice(free)); improved = True; continue
            for x in rng.sample(sorted(sol), len(sol)):
                cand = [v for v in range(N) if v not in sol and tight[v] == 1 and (adj[v] >> x) & 1]
                rng.shuffle(cand)
                found = None
                for i in range(len(cand)):
                    for j in range(i + 1, len(cand)):
                        if not (adj[cand[i]] >> cand[j]) & 1: found = (cand[i], cand[j]); break
                    if found: break
                if found:
                    rem(x); add(found[0]); add(found[1]); improved = True; break
    while time.time() - t0 < seconds and len(best) < target:
        local()
        if len(sol) > len(best): best = set(sol)
        # perturb: force in a random non-solution vertex
        v = rng.choice([u for u in range(N) if u not in sol])
        m = adj[v]
        for u in list(sol):
            if (m >> u) & 1: rem(u)
        add(v)
        if rng.random() < 0.02 and len(sol) < len(best) - 2:  # restart from best occasionally
            for u in list(sol): rem(u)
            for u in best: add(u)
    return best

BATCH = [("FhcYG", 28), ("FzM]W", 9), ("FhEK_", 32), ("FlO[O", 32), ("FhUk_", 32), ("FlgGg", 33), ("Fh_gg", 33)]

def run(g6, target, secs, seed, k=3):
    G = nx.from_graph6_bytes(g6.encode()); V, adj = strong_power_adj(G, k)
    S = ils(adj, len(V), target, secs, seed)
    ok = verify(V, G, sorted(S))
    print(g6, "independent set in strong power k=%d of size" % k, len(S), "verified" if ok else "INVALID",
          "-> Theta >= %d^(1/%d) = %.5f" % (len(S), k, len(S) ** (1 / k)))
    if len(S) >= target: print("  words:", sorted(V[i] for i in S))
    sys.stdout.flush()

if __name__ == "__main__":
    if sys.argv[1] == "--batch":   # python3 cube_ils.py --batch <seconds> <seed>
        for g6, t in BATCH: run(g6, t, float(sys.argv[2]), int(sys.argv[3]))
    else:
        run(sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]),
            int(sys.argv[5]) if len(sys.argv) > 5 else 3)   # optional 5th argument: power k
