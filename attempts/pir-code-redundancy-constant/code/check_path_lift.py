"""Check the path lift, including unused group pairs. Python 3, no packages."""
from itertools import combinations, product
from random import Random


def paths(L):
    # Pair consecutive cyclic shifts, cutting one edge per cycle.
    last = set()
    result = []
    for h in range(L // 2):
        edges = {(i, (i + shift) % L) for shift in (2*h, 2*h+1) for i in range(L)}
        cut = (h, 3*h % L)
        last.add(cut)
        result.append(edges - {cut})
    assert len({y for x, y in last}) == len(last)
    result.append(last)
    assert set.union(*result) == set(product(range(L), repeat=2))
    assert sum(map(len, result)) == L**2
    return result


def solve(rows):
    """Solve packed binary linear equations with right side one."""
    basis = {}
    for v in rows:
        bit = 1
        while v:
            k = v.bit_length()-1
            if k not in basis:
                basis[k] = (v, bit)
                break
            w, b = basis[k]
            v ^= w
            bit ^= b
        if not v and bit:
            return None
    out = 0
    for k, (v, bit) in sorted(basis.items()):
        if ((v & out).bit_count() & 1) ^ bit:
            out |= 1 << k
    return out


def orientations(m, h):
    # Fix c_t, then for each a solve for M_a with M_a c_a = 0.
    rng = Random(20261213)
    V = range(2**m)
    for _ in range(1000):
        c = [rng.getrandbits(h) for t in V]
        M = []
        for a in V:
            # Parametrize vectors orthogonal to c[a] using a pivot.
            p = c[a] & -c[a]
            cols = [x ^ c[a] if x & p else x for x in c]
            rows = [sum(cols[t] << (h*j) for j in range(m) if (a^t) >> j & 1)
                    for t in V if t != a]
            z = solve(rows)
            if z is None:
                break
            M.append([sum((((z >> (h*j)) & x).bit_count() & 1) << j
                          for j in range(m)) for x in cols])
        else:
            R = {(t, x, y): 1 ^ ((x & M[x^y][t]).bit_count() & 1)
                 for t, x, y in product(V, repeat=3)}
            for (t, x, y), value in R.items():
                if x ^ y == t:
                    assert value == 1
                else:
                    assert value ^ R[t, y^t, x^t] == 1
            return R
    raise AssertionError("orientation search failed")


def mask_match(c, d, X, Y):
    # First differing bit on the first side, tested on the second side.
    p = (c ^ X) & -(c ^ X)
    return int(bool((d ^ Y) & p))


def check(groups, L, m, h, sample=None):
    R = orientations(m, h)
    path_list = paths(L)
    words = list(product(range(L), repeat=groups))
    V = range(2**m)

    def omit(x, b):
        return sum(z * L**j for j, z in enumerate(x[:b]+x[b+1:]))

    def direction(a, b):
        p = (a ^ b) & -(a ^ b)
        return (b, a, p) if a & p else (a, b, p)

    # Store each block of edges as consecutive bits in a Python integer.
    # A block fixes groups and words. Only the two inner labels vary.
    blocks = []
    stars = {(a, x, u): 0 for a in range(groups) for x in words for u in V}
    targets = []
    stride = len(V)*(len(V)-1)
    inner = [(u, v) for u in V for v in V if u != v]
    shift_masks = {t: sum(1 << k for k, (u, v) in enumerate(inner) if u^v == t)
                   for t in V}
    red_masks = {t: sum(R[t, u, v] << k for k, (u, v) in enumerate(inner))
                 for t in V}
    for a0, b0 in combinations(range(groups), 2):
        a, b, p = direction(a0, b0)
        for x, y in product(words, repeat=2):
            off = len(blocks)*stride
            blocks.append((a, x, b, y, off))
            for k, (u, v) in enumerate(inner):
                stars[a, x, u] |= 1 << (off+k)
                stars[b, y, v] |= 1 << (off+k)
                targets.append((a, x, u, b, y, v, off+k, p))
    total = len(targets)
    if sample:
        targets = Random(85).sample(targets, sample)

    for a, i, u, b, j, v, index, p in targets:
        t = u ^ v
        X, Y = omit(i, b), omit(j, a)
        path = next(E for E in path_list if (i[b], j[a]) in E)
        I = {x for x in words if omit(x, b) == X and (x[b], j[a]) in path}
        J = {y for y in words if omit(y, a) == Y and (i[b], y[a]) in path}
        assert len(I) <= 2 and len(J) <= 2
        ell = next(iter(J - {j}), None)
        blue = red = 0
        for A, x, B, y, off in blocks:
            if (A, B) == (a, b):
                C, D = omit(x, b), omit(y, a)
                if C ^ D == X ^ Y and (x[b], y[a]) in path:
                    blue |= shift_masks[t] << off
                if (C, D) == (X, Y):
                    red ^= red_masks[t] << off
            if (A ^ B) & p:
                swap = bool(A & p)
                if swap:
                    A, x, B, y = B, y, A, x
                for k, (z, w) in enumerate(inner):
                    if swap:
                        z, w = w, z
                    C, D = omit(x, b)*len(V)+z, omit(y, a)*len(V)+w
                    U, W = X*len(V)+u, Y*len(V)+v
                    H = ((y in J and w == v and x[B] != i[b]) ^
                         (x in I and z == u and ell is not None and y[A] == ell[a]))
                    H ^= (mask_match(C, D, U, W) and x[b] != i[b])
                    H ^= (mask_match(D, C, W, U) and ell is not None and y[a] == ell[a])
                    H ^= (A != a and B == b and x[b] != i[b])
                    H ^= (A == a and B != b and ell is not None and y[a] == ell[a])
                    if H:
                        red ^= 1 << (off+k)
        # Infer forced star reads directly from parity coefficients on the
        # two target stars. Also set the free reads for omitted equal-label edges.
        target = 1 << index
        left, right = stars[a, i, u], stars[b, j, v]
        assert left & right == target
        occupied = left | right
        used = set()
        for is_red, form in enumerate((blue, red)):
            assert form & target
            residual = form ^ target
            for key, star in stars.items():
                if key in ((a, i, u), (b, j, v)):
                    continue
                A, x, z = key
                free = False
                if is_red and A == a and z == v:
                    free = (omit(x, b) == X and R[t, z, v]) ^ (x[b] != i[b])
                if is_red and A == b and z == u:
                    free = (omit(x, a) == Y and R[t, u, z]) ^ (ell is not None and x[a] == ell[a])
                if free or star & residual & (left | right):
                    assert key not in used
                    used.add(key)
                    residual ^= star
            assert not residual & occupied, (index, (residual & occupied).bit_length()-1)
            occupied |= residual
    print(groups, L, m, h, len(targets), "of", total, "targets passed", flush=True)


if __name__ == "__main__":
    orientations(6, 18)
    check(2, 4, 2, 4)
    check(3, 2, 2, 4)
    check(3, 4, 2, 4, 80)
    check(2, 2, 3, 6)
    check(4, 2, 2, 4, 128)
