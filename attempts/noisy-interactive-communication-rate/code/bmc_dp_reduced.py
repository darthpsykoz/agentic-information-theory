"""Exact zero-error DP for the uniform random tree on the noiseless BMC, with state reductions.

Usage:  python3 bmc_dp_reduced.py T

Model (see bmc_tree.py): a deterministic zero-error variable-length protocol; knowledge
state = set S of input pairs consistent with the common output string; one round with
listen-sets (A, B) splits S into S1 = S & (A x B) (output 1) and S0 = S - S1.
g(S) = sum over pairs in S of (pair weight) * (remaining rounds); E[rounds] = g(root)/|root|.

Reductions (each exact; justified in the attempt file):
  (R1) block decomposition: if the bipartite row/column graph of S is disconnected,
       g(S) = sum of g over the components;
  (R2) row merging: rows with identical (column, tau) pattern are merged into one row
       whose weight is the sum (likewise columns);
  (R3) tau relabelling: only the equality pattern of tau values matters.
Weights are integers; all arithmetic is exact.
"""
import sys
from functools import lru_cache
from bmc_tree import build

sys.setrecursionlimit(100000)


def normalize(entries, rw, cw):
    """entries: dict (r,c)->tau over row ids / col ids with weights rw, cw.
    Returns list of canonical components (rw tuple, cw tuple, matrix tuple)."""
    rows = sorted({r for r, _ in entries}); cols = sorted({c for _, c in entries})
    # (R2) merge identical rows / columns until stable
    changed = True
    while changed:
        changed = False
        sig = {}
        for r in rows:
            s = tuple(sorted((c, t) for (rr, c), t in entries.items() if rr == r))
            sig.setdefault(s, []).append(r)
        if any(len(v) > 1 for v in sig.values()):
            changed = True
            newe = {}; newrw = {}
            for k, (s, rs) in enumerate(sig.items()):
                newrw[k] = sum(rw[r] for r in rs)
                for c, t in s: newe[(k, c)] = t
            entries, rw = newe, newrw; rows = sorted(rw)
        sig = {}
        for c in cols:
            s = tuple(sorted((r, t) for (r, cc), t in entries.items() if cc == c))
            sig.setdefault(s, []).append(c)
        if any(len(v) > 1 for v in sig.values()):
            changed = True
            newe = {}; newcw = {}
            for k, (s, cs) in enumerate(sig.items()):
                newcw[k] = sum(cw[c] for c in cs)
                for r, t in s: newe[(r, k)] = t
            entries, cw = newe, newcw; cols = sorted(cw)
    # (R1) connected components
    adjr = {r: [] for r in rows}; adjc = {c: [] for c in cols}
    for r, c in entries: adjr[r].append(c); adjc[c].append(r)
    seenr = set(); comps = []
    for r0 in rows:
        if r0 in seenr: continue
        cr = {r0}; cc = set(); stack = [('r', r0)]; seenr.add(r0)
        while stack:
            kind, v = stack.pop()
            if kind == 'r':
                for c in adjr[v]:
                    if c not in cc: cc.add(c); stack.append(('c', c))
            else:
                for r in adjc[v]:
                    if r not in seenr: seenr.add(r); cr.add(r); stack.append(('r', r))
        comps.append(canon({k: v for k, v in entries.items() if k[0] in cr}, rw, cw))
    return comps


def canon(entries, rw, cw):
    """Cheap deterministic (not necessarily unique) canonical form of one component."""
    rows = sorted({r for r, _ in entries}); cols = sorted({c for _, c in entries})
    # order rows/cols by invariant signatures (two passes of refinement)
    rkey = {r: (rw[r], sum(1 for (rr, _) in entries if rr == r)) for r in rows}
    ckey = {c: (cw[c], sum(1 for (_, cc) in entries if cc == c)) for c in cols}
    for _ in range(2):
        rkey2 = {r: (rkey[r], tuple(sorted(ckey[c] for (rr, c) in entries if rr == r))) for r in rows}
        ckey2 = {c: (ckey[c], tuple(sorted(rkey[r] for (r, cc) in entries if cc == c))) for c in cols}
        rkey, ckey = rkey2, ckey2
    rows.sort(key=lambda r: rkey[r]); cols.sort(key=lambda c: ckey[c])
    rmap = {r: i for i, r in enumerate(rows)}; cmap = {c: j for j, c in enumerate(cols)}
    lab = {}; mat = []
    for r in rows:
        line = []
        for c in cols:
            t = entries.get((r, c))
            if t is None: line.append(-1)
            else:
                if t not in lab: lab[t] = len(lab)
                line.append(lab[t])
        mat.append(tuple(line))
    return (tuple(rw[r] for r in rows), tuple(cw[c] for c in cols), tuple(mat))


def terminal(comp):
    rw, cw, mat = comp
    for line in mat:
        v = {t for t in line if t >= 0}
        if len(v) > 1: return False
    for j in range(len(cw)):
        v = {mat[i][j] for i in range(len(rw)) if mat[i][j] >= 0}
        if len(v) > 1: return False
    return True


def weight(comp):
    rw, cw, mat = comp
    return sum(rw[i] * cw[j] for i in range(len(rw)) for j in range(len(cw)) if mat[i][j] >= 0)


def sub(comp, keep):
    """Sub-state of comp restricted to pairs (i,j) with keep(i,j)."""
    rw, cw, mat = comp
    e = {(i, j): mat[i][j] for i in range(len(rw)) for j in range(len(cw))
         if mat[i][j] >= 0 and keep(i, j)}
    return normalize(e, dict(enumerate(rw)), dict(enumerate(cw)))


calls = [0]


@lru_cache(maxsize=None)
def g(comp):
    if terminal(comp): return 0
    calls[0] += 1
    rw, cw, mat = comp
    W = weight(comp)
    nr, nc = len(rw), len(cw)
    pairs = [(i, j) for i in range(nr) for j in range(nc) if mat[i][j] >= 0]
    best = None; seen = set()
    for ma in range(1, 1 << nr):
        for mb in range(1, 1 << nc):
            S1 = frozenset(p for p in pairs if ma >> p[0] & 1 and mb >> p[1] & 1)
            if not S1 or len(S1) == len(pairs) or S1 in seen: continue
            seen.add(S1)
            c1 = sub(comp, lambda i, j: (i, j) in S1)
            c0 = sub(comp, lambda i, j: (i, j) not in S1)
            lb = W + sum(weight(c) for c in c1 + c0 if not terminal(c))
            if best is not None and lb >= best: continue
            v = W + sum(g(c) for c in c1) + sum(g(c) for c in c0)
            if best is None or v < best: best = v
    return best


if __name__ == '__main__':
    T = int(sys.argv[1])
    Xs, Ys, P, TAU = build(T)
    e = {p: TAU[p] for p in P}
    comps = normalize(e, {i: 1 for i in range(len(Xs))}, {j: 1 for j in range(len(Ys))})
    G = sum(g(c) for c in comps)
    from fractions import Fraction
    print(f"T={T} pairs={len(P)} g={G} E[rounds]={Fraction(G, len(P))} = {G/len(P):.6f} "
          f"memo={g.cache_info().currsize} expanded={calls[0]}")
