# Independent end-to-end check of the lifted-ternary-line 5-server PIR code of
# attempts/pir-code-redundancy-constant/2026-12-12-codex-new-r1-e.md (Claim 1).
#
# For each (d, m) and each kept subset of triples, build the systematic code
# (data bits x_U, vertex parities p_w, global parity g), build the five
# recovery sets of every data bit with the explicit colour rule of that file,
# and check (i) each recovery set XORs to exactly the target data bit, as a
# linear form over all data bits, and (ii) the five sets are pairwise disjoint.
# Usage: python verify_lifted_lines.py
import itertools
import random


def build(d, m):
    pts = list(itertools.product(range(3), repeat=d))
    V = [(v, a) for v in pts for a in range(m)]
    blocks = []
    for t in itertools.combinations(V, 3):
        vs = [v for v, a in t]
        if len(set(vs)) != 3:
            continue
        if any(sum(c) % 3 for c in zip(*vs)):
            continue
        if sum(a for v, a in t) % m:
            continue
        blocks.append(frozenset(t))
    return pts, V, blocks


def sub(u, v):
    return tuple((x - y) % 3 for x, y in zip(u, v))


def neg(u):
    return tuple((-x) % 3 for x in u)


def coset_key(w, D):
    # canonical representative of w + span(D) in F_3^d
    reps = [tuple((x + k * y) % 3 for x, y in zip(w, D)) for k in range(3)]
    return min(reps)


def colour_class(T, V, m):
    """Vertex set C from the colour rule: one of each pair of opposite colours."""
    Tl = sorted(T)
    (v0, a0), (v1, a1) = Tl[0], Tl[1]
    b = v0
    D = sub(v1, v0)
    line = {tuple((x + k * y) % 3 for x, y in zip(b, D)) for k in range(3)}
    above = {v: a for v, a in T}
    C = set()
    for (v, a) in V:
        if (v, a) in T:
            continue
        if v not in line:
            c = coset_key(sub(v, b), D)
            cn = coset_key(neg(sub(v, b)), D)
            if c < cn:
                C.add((v, a))
        else:
            dlt = (a - above[v]) % m
            assert dlt != 0
            if dlt < (-dlt) % m:
                C.add((v, a))
    return C


def check(d, m, keep):
    pts, V, blocks = build(d, m)
    q = 3 ** d
    assert len(blocks) == q * (q - 1) * m * m // 6
    B = blocks if keep is None else keep(blocks)
    idx = {U: i for i, U in enumerate(B)}
    inc = {w: [U for U in B if w in U] for w in V}
    # columns: ('x',U), ('p',w), ('g',); linear form = set of data indices
    def form(col):
        if col[0] == 'x':
            return 1 << idx[col[1]]
        if col[0] == 'p':
            f = 0
            for U in inc[col[1]]:
                f ^= 1 << idx[U]
            return f
        f = 0
        for U in B:
            f ^= 1 << idx[U]
        return f
    for T in B:
        recs = [[('x', T)]]
        for w in T:
            recs.append([('p', w)] + [('x', U) for U in inc[w] if U != T])
        C = colour_class(T, V, m)
        r5 = [('g',)] + [('p', w) for w in C]
        r5 += [('x', U) for U in B if not (U & T) and len(U & C) % 2 == 0]
        recs.append(r5)
        for R in recs:
            f = 0
            for col in R:
                f ^= form(col)
            assert f == 1 << idx[T], (d, m, sorted(T))
        seen = set()
        for R in recs:
            for col in R:
                assert col not in seen, (d, m, sorted(T), col)
                seen.add(col)
    return len(B), q * m + 1


if __name__ == '__main__':
    rng = random.Random(20261212)
    for d, m in [(1, 1), (1, 3), (1, 5), (2, 1), (2, 3), (3, 1), (2, 5)]:
        s, r = check(d, m, None)
        print(f"d={d} m={m}: full design s={s}, redundancy {r}: OK")
        for trial in range(3):
            def keep(bl):
                k = rng.randint(1, len(bl))
                return rng.sample(bl, k)
            s, r = check(d, m, keep)
            print(f"   random sub-design s={s}: OK")
