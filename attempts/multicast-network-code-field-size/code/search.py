"""Exhaustive search over small rate-3 point circuits.

Model (exact for scalar linear multicast with h=3, see attempt file, Lemma 1):
points 0,1,2 are the source basis e1,e2,e3; point i>=3 has a parent set P_i of
2 or 3 earlier points, and over F_q it is assigned any projective point in
span(v_{P_i}).  A sink is a triple of points that must be non-collinear.

For a circuit and a list of fields, `min_sinks` returns the least number of
generically-independent triples that no assignment over any of the listed
fields satisfies (i.e. a minimum hitting set of the 'bad sets').
"""
import itertools
import random
import sys
from gf import Plane

PRIME = 1000003


def generic_triples(circ, trials=3, seed=1):
    """Triples of points that are independent for a random assignment over F_PRIME
    (a nonzero determinant at one point certifies generic independence)."""
    rng = random.Random(seed)
    n = 3 + len(circ)
    good = set()
    for _ in range(trials):
        V = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        for P in circ:
            cs = [rng.randrange(1, PRIME) for _ in P]
            V.append(tuple(sum(c * V[p][j] for c, p in zip(cs, P)) % PRIME for j in range(3)))
        for t in itertools.combinations(range(n), 3):
            a, b, c = (V[i] for i in t)
            d = (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
                 + a[2] * (b[0] * c[1] - b[1] * c[0])) % PRIME
            if d:
                good.add(t)
    return sorted(good)


def bad_masks(circ, plane, cands):
    """Set of minimal bad masks (bit i set iff candidate i collinear) over all
    F_q assignments of the circuit."""
    n = 3 + len(circ)
    col = plane.col
    by_last = [[] for _ in range(n)]
    for i, t in enumerate(cands):
        by_last[max(t)].append((i, t))
    masks = set()
    assign = list(plane.e) + [None] * len(circ)

    def rec(k, mask):
        if k == n:
            masks.add(mask)
            return
        sp = plane.span([assign[p] for p in circ[k - 3]])
        for v in sp:
            assign[k] = v
            m = mask
            for i, (a, b, c) in by_last[k]:
                if col[assign[a]][assign[b]][assign[c]]:
                    m |= 1 << i
            rec(k + 1, m)
        assign[k] = None

    # source triple is fixed and independent
    rec(3, 0)
    # keep minimal masks
    ms = sorted(masks, key=lambda x: bin(x).count("1"))
    mins = []
    for m in ms:
        if not any((m & mm) == mm for mm in mins):
            mins.append(m)
    return mins


def min_hitting(mins, ncand, limit):
    """Smallest set of candidate indices hitting every mask (size <= limit), or None."""
    if any(m == 0 for m in mins):
        return None  # an assignment satisfies every generic triple
    best = [None]

    def rec(chosen, remaining, depth):
        if not remaining:
            if best[0] is None or len(chosen) < len(best[0]):
                best[0] = list(chosen)
            return
        if best[0] is not None and len(chosen) + 1 >= len(best[0]):
            return
        if len(chosen) >= limit:
            return
        # branch on the smallest unhit mask
        m = min(remaining, key=lambda x: bin(x).count("1"))
        i = 0
        while m:
            if m & 1:
                rec(chosen + [i], [r for r in remaining if not (r >> i) & 1], depth + 1)
            m >>= 1
            i += 1

    rec([], mins, 0)
    return best[0]


def circuits(k, start=3):
    """All circuits with k coding points (parent sets of size 2 or 3)."""
    def opts(i):
        return list(itertools.combinations(range(i), 2)) + list(itertools.combinations(range(i), 3))
    for choice in itertools.product(*[opts(3 + j) for j in range(k)]):
        yield list(choice)


def canonical(circ):
    """True iff circ is lexicographically minimal under permutations of the
    three source labels (a cheap symmetry reduction)."""
    best = None
    for perm in itertools.permutations(range(3)):
        img = [tuple(sorted(perm[p] if p < 3 else p for p in P)) for P in circ]
        if best is None or img < best:
            best = img
    return best == [tuple(P) for P in circ]


def nondegenerate(circ, seed=7):
    """Reject 3-parent sets whose span is generically only a line."""
    rng = random.Random(seed)
    V = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for P in circ:
        if len(P) == 3:
            a, b, c = (V[p] for p in P)
            d = (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
                 + a[2] * (b[0] * c[1] - b[1] * c[0])) % PRIME
            if d == 0:
                return False
        cs = [rng.randrange(1, PRIME) for _ in P]
        V.append(tuple(sum(c * V[p][j] for c, p in zip(cs, P)) % PRIME for j in range(3)))
    return True


def run(k, qs, limit, pruned):
    planes = [Plane(q) for q in qs]
    best = None
    cnt = 0
    for circ in circuits(k):
        if pruned and (not canonical(circ) or not nondegenerate(circ)):
            continue
        cnt += 1
        cands = [t for t in generic_triples(circ) if t != (0, 1, 2)]
        mins = []
        for P in planes:
            mins += bad_masks(circ, P, cands)
        lim = limit if best is None else len(best[1]) - 1
        hs = min_hitting(mins, len(cands), lim)
        if hs is not None and (best is None or len(hs) < len(best[1])):
            best = (circ, [cands[i] for i in hs])
            print("found", len(hs), circ, best[1], flush=True)
    print("circuits", cnt, "best", best, flush=True)


if __name__ == "__main__":
    # usage: search.py k q1,q2,... limit [pruned]
    run(int(sys.argv[1]), [int(x) for x in sys.argv[2].split(",")], int(sys.argv[3]),
        len(sys.argv) > 4 and sys.argv[4] == "pruned")
