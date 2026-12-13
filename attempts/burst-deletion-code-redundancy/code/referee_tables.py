"""Referee: independent re-check of Table 1 / Claim 7 artifacts of the perfect-burst attempt.
 (1) every code stored in exact_tables_results.jsonl is valid (exact-b or <=b) checked from the
     deletion side; 'perfect' codes have deletion balls partitioning {0,1}^{n-b} (disjoint AND covering);
 (2) every stored colouring coloring_b*_n*.txt: each colour class is a perfect exact-b code
     (checked from the deletion side, not via insertion balls), and there are 2^{b-1}(n-b+2) classes;
 (3) independent exact optimum for small instances via networkx max_weight_clique on the
     complement of the confusion graph (different algorithm and code from the attempt's HiGHS / mis.c).
Usage: python3 referee_tables.py CODE_DIR MAXN_EXACT"""
import sys, json, glob, os, re
def dels(v, n, s):
    out = set()
    for p in range(n - s + 1):          # delete bits p..p+s-1 (MSB = position 0)
        hi = v >> (n - p); lo = v & ((1 << (n - p - s)) - 1)
        out.add((hi << (n - p - s)) | lo)
    return out
def check_code(C, n, b, mode):
    for s in (range(1, b + 1) if mode == 'atmost' else [b]):
        seen = {}
        for v in C:
            for y in dels(v, n, s):
                if seen.setdefault(y, v) != v: return False
        if mode == 'perfect' and len(seen) != 2 ** (n - b): return False
    return True
def exact_opt(n, b, mode):
    import networkx as nx
    G = nx.Graph(); G.add_nodes_from(range(2 ** n))
    conf = set()
    for s in (range(1, b + 1) if mode == 'atmost' else [b]):
        owners = {}
        for v in range(2 ** n):
            for y in dels(v, n, s): owners.setdefault(y, []).append(v)
        for lst in owners.values():
            for i in range(len(lst)):
                for j in range(i + 1, len(lst)): conf.add((lst[i], lst[j]))
    H = nx.complement(nx.Graph(list(conf)) if conf else nx.empty_graph(2 ** n))
    H.add_nodes_from(range(2 ** n))
    clique, w = nx.max_weight_clique(H, weight=None)
    assert check_code(clique, n, b, mode)
    return w
if __name__ == "__main__":
    D = sys.argv[1]; MAXN = int(sys.argv[2])
    bad = 0
    for l in open(os.path.join(D, 'exact_tables_results.jsonl')):
        r = json.loads(l)
        if r['code']:
            ok = check_code(r['code'], r['n'], r['b'], r['mode']) and len(set(r['code'])) == r['size']
            if not ok: bad += 1; print("INVALID", r['b'], r['n'], r['mode'])
    print("stored codes checked; invalid:", bad, flush=True)
    for f in sorted(glob.glob(os.path.join(D, 'coloring_b*_n*.txt'))):
        b, n = map(int, re.findall(r'b(\d+)_n(\d+)', f)[0]); col = list(map(int, open(f).read().split()))
        classes = {}
        for v, c in enumerate(col): classes.setdefault(c, []).append(v)
        ok = len(classes) == 2 ** (b - 1) * (n - b + 2) and all(check_code(C, n, b, 'perfect') for C in classes.values())
        print(os.path.basename(f), "classes", len(classes), "all perfect:", ok, flush=True)
    for b in (2, 3, 4):
        for n in range(b + 1, MAXN + 1):
            for mode in ('exact', 'atmost'):
                print("indep-opt b=%d n=%d %s: %d" % (b, n, mode, exact_opt(n, b, mode)), flush=True)
