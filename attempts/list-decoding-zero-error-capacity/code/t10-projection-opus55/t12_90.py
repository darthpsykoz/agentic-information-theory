# Hypothetical 90-word trifferent code of length 12 (= floor(3*60/2)).  Every 1-shortening
# is then a 60-word length-11 code, every 2-shortening C_{not i:j, not k:l} a 40-word
# length-10 code.  We check whether the forced 3-coordinate projections (Latin-square
# pattern) and the forced projections of the 60-word shortenings are consistent on 4
# coordinates.  Exhaustive over the 12^4 choices of Latin squares.
import itertools

def latin_sets():
    out = []
    for perm_rows in itertools.product(itertools.permutations(range(3)), repeat=3):
        F = {(j, l, perm_rows[j][l]) for j in range(3) for l in range(3)}
        ok = all(len({(j, p) for (j, l, p) in F if l == l0}) == 3 and
                 len({p for (j, l, p) in F if l == l0}) == 3 for l0 in range(3))
        if ok:
            out.append(frozenset(F))
    return sorted(set(out), key=sorted)

LAT = latin_sets()
assert len(LAT) == 12

def n40(E, a, b):
    return 4 if (a == E[0]) == (b == E[1]) else 5

def proj60(sab, sae, sbe):
    """3-coordinate projection of a 60-word length-11 code on coordinates (a,b,e) whose
    pair matrices are 7J - P_sigma (sigma given as dict x->y).  Returns dict or None."""
    N60 = lambda s: [[6 if s[x] == y else 7 for y in range(3)] for x in range(3)]
    Nab, Nae, Nbe = N60(sab), N60(sae), N60(sbe)
    M = {}
    for x in range(3):
        E = (sab[x], sae[x])
        for y in range(3):
            for z in range(3):
                M[x, y, z] = Nbe[y][z] - n40(E, y, z)
    # verify full consistency (as in t11_60.py)
    inv = lambda s: {v: k for k, v in s.items()}
    for x in range(3):
        for y in range(3):
            if sum(M[x, y, z] for z in range(3)) != Nab[x][y]: return None
        for z in range(3):
            if sum(M[x, y, z] for y in range(3)) != Nae[x][z]: return None
    for y in range(3):
        E = (inv(sab)[y], sbe[y])
        for x in range(3):
            for z in range(3):
                if M[x, y, z] != Nae[x][z] - n40(E, x, z): return None
    for z in range(3):
        E = (inv(sae)[z], inv(sbe)[z])
        for x in range(3):
            for y in range(3):
                if M[x, y, z] != Nab[x][y] - n40(E, x, y): return None
    if min(M.values()) < 0: return None
    return M

coords = (0, 1, 2, 3)
triples = list(itertools.combinations(coords, 3))
consistent = 0
for choice in itertools.product(range(12), repeat=4):
    F = {T: LAT[c] for T, c in zip(triples, choice)}
    M90 = {T: {w: 3 + (w in F[T]) for w in itertools.product(range(3), repeat=3)} for T in triples}
    Q = {}
    ok = True
    for c in coords:
        others = tuple(x for x in coords if x != c)
        a, b, e = others
        for j in range(3):
            # sigma of the 60-code C_{not c:j} at pair (u,v): cells (x,y) with (j,x,y) in F of triple (c,u,v)
            def sig(u, v):
                T = tuple(sorted((c, u, v)))
                s = {}
                for w in F[T]:
                    d = dict(zip(T, w))
                    if d[c] == j:
                        s[d[u]] = d[v]
                return s
            P = proj60(sig(a, b), sig(a, e), sig(b, e))
            if P is None:
                ok = False; break
            for xyz in itertools.product(range(3), repeat=3):
                full = [None] * 4
                full[c] = j
                for coord, val in zip(others, xyz): full[coord] = val
                v = M90[others][xyz] - P[xyz]
                key = tuple(full)
                if key in Q and Q[key] != v:
                    ok = False; break
                Q[key] = v
            if not ok: break
        if not ok: break
    if ok:
        # Q must have the 3-coordinate marginals M90
        for c in coords:
            others = tuple(x for x in coords if x != c)
            for xyz in itertools.product(range(3), repeat=3):
                tot = 0
                for j in range(3):
                    full = [None] * 4; full[c] = j
                    for coord, val in zip(others, xyz): full[coord] = val
                    tot += Q[tuple(full)]
                if tot != M90[others][xyz]: ok = False
    if ok and min(Q.values()) >= 0:
        consistent += 1
        if consistent <= 3:
            print('consistent choice', choice)
print('consistent Latin-square choices:', consistent, 'of', 12**4)
