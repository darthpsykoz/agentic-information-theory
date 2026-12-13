"""Apply the Duursma-Mak criterion (nu_p = 2, p = 2) to every subfield k_W of the Ma-Xing-Xing
field k (W = F_2-subspace of V = <1,x,x^2,x^3,y>, dim W = 2..5), with exact place counts
(degree <= DMAX) and the option of moving s1 rational places from T into S.

Usage: python3 explore.py DMAX      (DMAX = 16 used in the attempt file; ~1 minute)
"""
import sys
from fractions import Fraction
from itertools import product
from places import places_of_degree, frob_vectors_infinity
from conductors import exps, local_basis_P3, local_basis_P7

DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12


def dot(u, v):
    return sum(a & b for a, b in zip(u, v)) & 1


def span(basis):
    out = set()
    for co in product((0, 1), repeat=len(basis)):
        v = [0] * 5
        for c, b in zip(co, basis):
            if c:
                v = [a ^ bb for a, bb in zip(v, b)]
        out.add(tuple(v))
    return frozenset(out)


def all_subspaces():
    vecs = [v for v in product((0, 1), repeat=5) if any(v)]
    level = {frozenset([(0,) * 5])}
    for r in range(1, 6):
        nxt = set()
        for S in level:
            for v in vecs:
                if v not in S:
                    nxt.add(frozenset(S | {tuple(a ^ b for a, b in zip(v, s)) for s in S}))
        level = nxt
        for S in sorted(level, key=sorted):
            yield r, S


def optimize(Gk, a1, supply, s1max=2):
    """Max over S of t/(g-1+sum f(1-2^-f)) s.t. DM (1.1) with nu=2:
       (N+1-t)^2 - 2 sum f(f+1) - 4N >= 0, t = a1 - s1 (s1 rational places moved into S)."""
    best = None
    for s1 in range(0, s1max + 1):
        t = a1 - s1
        sup = dict(supply)
        sup[1] = s1
        items = []
        for f in sorted(sup):
            items += [f] * min(sup[f], (t + 160) // f)
        front = {0: {0: (Fraction(0), ())}}
        for f in items:
            new = {}
            for N, fr in front.items():
                for B, (bo, cs) in fr.items():
                    for (N2, B2, bo2, cs2) in ((N, B, bo, cs),
                                               (N + f, B + 2 * f * (f + 1), bo + Fraction(f, 2 ** f), cs + (f,))):
                        if N2 > t + 160:
                            continue
                        d = new.setdefault(N2, {})
                        if B2 not in d or d[B2][0] < bo2:
                            d[B2] = (bo2, cs2)
            front = {}
            for N, d in new.items():
                keep, bb = {}, None
                for B in sorted(d):
                    if bb is None or d[B][0] > bb:
                        keep[B] = d[B]
                        bb = d[B][0]
                front[N] = keep
        for N, fr in front.items():
            D = N + 1 - t
            if D < 2:
                continue
            for B, (bo, cs) in fr.items():
                if cs.count(1) != s1:
                    continue
                if D * D - B - 4 * N >= 0:
                    val = Fraction(t) / (Gk - 1 + N - bo)
                    if best is None or val > best[0]:
                        prof = {}
                        for f in cs:
                            prof[f] = prof.get(f, 0) + 1
                        best = (val, t, prof)
    return best


if __name__ == "__main__":
    assert frob_vectors_infinity() == [[0] * 5, [0] * 5]
    e3, e7 = exps(*local_basis_P3()), exps(*local_basis_P7())
    U0 = [h for h, e in e3.items() if e == 0]
    frobP3 = {(0, 0, 0, 1, 1): 1, (1, 1, 0, 0, 1): 1, (1, 1, 0, 1, 0): 0}  # computed in attempt file
    plist = []  # (degree, vector, weight)
    for d in range(1, DMAX + 1):
        st, vecs = places_of_degree(d)
        for v, w in vecs.items():
            plist.append((d, v, w))
    results = []
    for r, W in all_subspaces():
        Wn = [h for h in W if any(h)]
        Gk = (2 ** r * 2 + sum(3 * e3[h] + 7 * e7[h] for h in Wn)) // 2 + 1
        a = {}
        for d, v, w in plist:
            if all(dot(v, h) == 0 for h in Wn):
                a[d] = a.get(d, 0) + w * 2 ** r
            else:
                a[2 * d] = a.get(2 * d, 0) + w * 2 ** (r - 1)
        a[1] = a.get(1, 0) + 2 * 2 ** r  # two rational places at infinity split completely
        a[7] = a.get(7, 0) + 1          # P7 totally ramified
        WU = [h for h in Wn if h in U0]
        j = {0: 0, 1: 1, 3: 2}[len(WU)]
        if j == 0 or all(frobP3[h] == 0 for h in WU):
            a[3] = a.get(3, 0) + 2 ** j
        else:
            a[6] = a.get(6, 0) + 2 ** (j - 1)
        a = {d: int(x) for d, x in a.items() if d <= DMAX and x}
        a1 = a.pop(1)
        best = optimize(Gk, a1, a)
        results.append((best[0] if best else 0, r, sorted(map(tuple, Wn)), Gk, a1, a, best))
    results.sort(key=lambda x: -x[0])
    for row in results[:8]:
        val, r, Wn, Gk, a1, a, best = row
        print(f"dimW={r} g={Gk} a1={a1} bound={float(val):.7f} t={best[1]} S={best[2]}")
        print("    a_d:", a)
