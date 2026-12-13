"""Exact search for (4g, r=4, h=3, a=1) MR-LRCs as families of complete quadrilaterals.

After local elimination (codex attempt 2026-12-12-codex-new-r1-g.md, 'Local elimination'),
a group of size 4 is a complete quadrilateral in PG(2,q): 4 face lines, no three
concurrent, and its 6 vertices (pairwise intersections).  The family is MR iff
  (a) no face line of group i contains a vertex of group j != i, and
  (b) no line contains vertices of three distinct groups.
(Vertices of distinct groups are then automatically distinct, by (a).)

PGL(3,q) is transitive on ordered 4-tuples of lines in general position, so the
first group is fixed to the dual frame x=0, y=0, z=0, x+y+z=0.

Usage: python quad_search.py q gmax   (depth-first search over groups, lines in
increasing index order within a group and groups in increasing order of their
smallest line, which only removes relabellings of the same family).
"""
import itertools
import sys

from pg2 import GF, pg2


def main(q, gmax):
    F = GF(q)
    pts, pidx, lines, lop = pg2(F)
    z, o = F.zero, F.one
    # line with dual coordinates (a,b,c) is lines[pidx[normalized (a,b,c)]]
    frame = [pidx[(o, z, z)], pidx[(z, o, z)], pidx[(z, z, o)], pidx[(o, o, o)]]

    def meet(L, M):
        s = lines[L] & lines[M]
        return next(iter(s))

    def quad(Ls):
        V = [meet(a, b) for a, b in itertools.combinations(Ls, 2)]
        if len(set(V)) != 6:
            return None  # three lines concurrent
        return V

    G1 = (tuple(frame), quad(frame))
    assert G1[1] is not None
    nL = len(lines)
    def line_of(i, j):
        return next(iter(lop[i] & lop[j]))

    def compatible(groups, Ls, V):
        Vs = set(V)
        for (Ls2, V2) in groups:
            if any(v in lines[L] for L in Ls2 for v in V):
                return False
            if any(v in lines[L] for L in Ls for v in V2):
                return False
        # (b): no line through vertices of three distinct groups
        for a in range(len(groups)):
            for b in range(a + 1, len(groups)):
                Va, Vb = groups[a][1], groups[b][1]
                for u in Va:
                    for w in Vb:
                        if lines[line_of(u, w)] & Vs:
                            return False
        return True

    # candidate face lines for later groups: lines avoiding G1's vertices
    best = [1, [G1]]

    def candidates(groups):
        bad = set()
        for (Ls2, V2) in groups:
            for v in V2:
                bad |= lop[v]
        return [L for L in range(nL) if L not in bad]

    sys.setrecursionlimit(10000)
    count = [0]

    def dfs(groups, minL):
        if len(groups) > best[0]:
            best[0], best[1] = len(groups), list(groups)
            print(f"q={q}: found {len(groups)} groups", flush=True)
        if len(groups) >= gmax:
            return True
        cand = [L for L in candidates(groups) if L > minL]
        for L0 in cand:
            rest = [L for L in cand if L > L0]
            for trip in itertools.combinations(rest, 3):
                Ls = (L0,) + trip
                V = quad(Ls)
                if V is None:
                    continue
                count[0] += 1
                if compatible(groups, Ls, V):
                    if dfs(groups + [(Ls, V)], L0):
                        return True
        return False

    dfs([G1], -1)
    print(f"RESULT q={q} max groups found (capped at {gmax}) = {best[0]}; quads tested {count[0]}")
    return best


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
