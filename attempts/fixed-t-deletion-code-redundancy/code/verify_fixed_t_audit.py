"""Finite regression tests for the affine deletion audit. Python 3, no dependencies."""
from itertools import combinations, product
from collections import defaultdict


def affine_spaces(n):
    """All spaces from reduced row echelon generators, with zero pivot translate."""
    for k in range(n + 1):
        for piv in combinations(range(n), k):
            free = [i for i in range(n) if i not in piv]
            places = [(i, f) for i, p in enumerate(piv) for f in free if p < f]
            for mask in range(1 << len(places)):
                rows = [1 << p for p in piv]
                for j, (i, f) in enumerate(places):
                    if mask >> j & 1:
                        rows[i] |= 1 << f
                space = [0]
                for row in rows:
                    space += [x ^ row for x in space]
                for a in product(range(2), repeat=n-k):
                    off = sum(v << f for f, v in zip(free, a))
                    yield k, [off ^ x for x in space]


def balls(x, t):
    layer = {x}
    for _ in range(t):
        layer = {w[:i] + w[i+1:] for w in layer for i in range(len(w))}
    return layer


def check_spaces():
    total = valid = local = 0
    for n in range(1, 7):
        words = [format(i, f"0{n}b") for i in range(1 << n)]
        masks = [[sum(1 << int(y or "0", 2) for y in balls(x, t))
                  for x in words] for t in range(1, n+1)]
        for k, code in affine_spaces(n):
            total += 1
            for t, table in enumerate(masks, 1):
                used = 0
                for x in code:
                    if used & table[x]:
                        break
                    used |= table[x]
                else:
                    valid += 1
                    s, r = 2*t-1, n-k
                    assert 4*s*(n+s+1) <= (r+3*s)**2
                    for width in range(1, n+1):
                        for j in range(n-width+1):
                            mask = ((1 << width)-1) << j
                            c = width - (len({x & mask for x in code}).bit_length()-1)
                            R = width - k + (len({x & ~mask for x in code}).bit_length()-1)
                            if c < s:
                                assert width <= c + R
                                local += 1
                                if c == 0:
                                    assert n >= 2*width + t-1
                    continue
                break  # a collision persists under additional deletions
    assert total == 29210
    print("cosets, valid (coset,t), tested intervals:", total, valid, local)


def check_alignments():
    total = 0
    for n in range(1, 14):
        for z in product(range(2), repeat=n):
            d = [a ^ b for a, b in zip(z, z[1:])]
            starts = [i for i, v in enumerate(d) if v and (not i or not d[i-1])]
            ends = [i for i, v in enumerate(d) if v and (i+1 == len(d) or not d[i+1])]
            I = [i for i in range(n) if i and i-1 not in starts]
            J = [j for j in range(n-1) if j not in ends]
            assert len(I) == len(J) == n-1-len(starts)
            assert all(i > j and z[i] == z[j] for i, j in zip(I, J))
            total += 1
    print("strict self-alignments:", total)


def marker_poly(t):
    p = 1
    for i in range(t//2 + 1, t+1):
        p ^= p << i
    return p


def check_markers():
    # For a positive shift h, y[i]=x[i+h] on the overlap.
    # Verify the group-XOR contradiction exactly in the polynomial ring.
    for t in range(1, 50):
        p = marker_poly(t)
        length = p.bit_length()
        assert length == 1 + sum(range(t//2 + 1, t+1))
        for h in range(1, t+1):
            r, q = p, 0
            while r.bit_length() > h:
                term = 1 << (r.bit_length()-1-h)
                q ^= term
                r ^= ((1 << h) + 1) * term
            assert not r
            # The two compression masks lie in opposite overlap windows.
            assert q.bit_length() == length-h and q ^ (q << h) == p
            assert (q << h) & ((1 << h) - 1) == 0
    pairs = 0
    for t, m in ((1, 4), (2, 4), (3, 3)):
        p = marker_poly(t)
        width = p.bit_length()
        family = [format(i, f"0{width}b")[::-1] for i in range(1 << width)
                  if bin(i & p).count("1") % 2]
        # Set a common tuple of possibly distinct markers for each pair.
        for marks in product(family, repeat=m-1):
            owners = defaultdict(list)
            for x in product("01", repeat=m):
                w = x[0] + "".join(u+a for u, a in zip(marks, x[1:]))
                for out in balls(w, t):
                    for y in owners[out]:
                        assert sum(a != b for a, b in zip(x, y)) <= 2*t-1
                        pairs += 1
                    owners[out].append(x)
    print("pairs per common output with identical markers:", pairs)


def check_hierarchy():
    # Enumerate deletion paths by gaps before each x-bit, independently
    # of strings. Test clean-parent propagation for an uneven ternary tree.
    count = 0
    for t, m in [(1, 23), (2, 7)]:
        L = marker_poly(t).bit_length()
        n = 1 + m*(L+1)
        nodes = [(1+i*(L+1), 1+i*(L+1)+L, 1) for i in range(m)]
        levels = []
        while len(nodes) > 2:
            parents = []
            i = 0
            while i < len(nodes):
                arity = 3 if len(nodes)-i >= 3 else 1
                chunk = nodes[i:i+arity]
                parents.append((chunk[0][0], chunk[-1][1], sum(c[2] for c in chunk)))
                i += arity
            levels.append(parents)
            nodes = parents
        for deleted_x in combinations(range(n), t):
            for deleted_y in combinations(range(n), t):
                out_y = [j for j in range(n) if j not in deleted_y]
                shift = [None] * n
                it = iter(out_y)
                for i in range(n):
                    if i not in deleted_x:
                        shift[i] = next(it) - i
                for level in levels:
                    dirty = 0
                    for lo, hi, size in level:
                        assert size % 2
                        offsets = set(shift[lo:hi])
                        if None in offsets or len(offsets) > 1:
                            dirty += 1
                        else:
                            assert abs(offsets.pop()) <= t
                    assert dirty <= 2*t
                count += 1
    print("two-sided deletion patterns:", count)


def check_unrestricted():
    count = 0
    for n in range(2, 11):
        counts = defaultdict(int)
        for x in product("01", repeat=n):
            for y in balls("".join(x), 2):
                counts[y] += 1
        assert len(counts) == 1 << (n-2)
        assert set(counts.values()) == {1+n+n*(n-1)//2}
        count += len(counts)
    print("two-deletion output degrees:", count)


if __name__ == "__main__":
    check_spaces()
    check_alignments()
    check_markers()
    check_hierarchy()
    check_unrestricted()
