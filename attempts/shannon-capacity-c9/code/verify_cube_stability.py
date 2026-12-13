"""Exact checks for the 79- and 80-word classifications and the product bound."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb

RESIDUES = range(9)
VERTICES = tuple(product(RESIDUES, repeat=3))
TARGET = 79
DELETE_LIMIT = 17


def confusable(x, y):
    return all((a - b) % 9 in (0, 1, 8) for a, b in zip(x, y))


def vertex_bit(v):
    return 1 << (81 * v[0] + 9 * v[1] + v[2])


def syndrome(v):
    return (v[0] + 2 * v[1] + 4 * v[2]) % 9


def maximal_projections():
    """List the 18-word independent sets in the square."""
    rows = [r for r in combinations(RESIDUES, 2) if (r[1] - r[0]) % 9 not in (0, 1, 8)]

    def extend(chosen):
        if len(chosen) == 9:
            yield tuple((i, j) for i, row in enumerate(chosen) for j in row)
            return
        neighbors = chosen[-1:] + (chosen[:1] if len(chosen) == 8 else [])
        for row in rows:
            if all((x - y) % 9 not in (0, 1, 8)
                   for neighbor in neighbors for x in row for y in neighbor):
                yield from extend(chosen + [row])

    return list(extend([]))


def verify_cube():
    projections = maximal_projections()
    assert len(projections) == 36
    planes = [
        sum(vertex_bit(v) for v in VERTICES if (v[0] + a * v[1] + b * v[2]) % 9 == t)
        for a, b, t in product((2, 4, 5, 7), (2, 4, 5, 7), RESIDUES)
        if a != b and a + b != 9
    ]
    closed = {
        vertex_bit(v): sum(vertex_bit(w) for w in VERTICES if confusable(v, w))
        for v in VERTICES
    }
    assert len(set(planes)) == 72
    for plane in planes:
        assert plane.bit_count() == 81
        assert all(plane & neighborhood == point
                   for point, neighborhood in closed.items() if plane & point)
    assert all((a & b).bit_count() <= 27 for a, b in combinations(planes, 2))

    slices = {}
    lifts = {}
    for axis, start in product(range(3), RESIDUES):
        levels = (start, (start + 1) % 9)
        slices[axis, start] = sum(vertex_bit(v) for v in VERTICES if v[axis] in levels)
        lifts[axis, start] = [
            tuple(sum(vertex_bit(u[:axis] + (level,) + u[axis:]) for level in levels)
                  for u in projection)
            for projection in projections
        ]

    def impose_full_slices(todo, allowed, required, forced):
        if not todo:
            yield allowed, forced
            return
        key = todo[0]
        for groups in lifts[key]:
            possible = allowed & (~slices[key] | sum(groups))
            obligations = required + groups
            chosen = forced
            while possible.bit_count() >= TARGET and not (chosen & ~possible):
                for group in obligations:
                    available = possible & group
                    if not available:
                        break
                    if available != group and not (chosen & available):
                        chosen |= available
                        possible &= ~(closed[available] ^ available)
                        break
                else:
                    yield from impose_full_slices(todo[1:], possible, obligations, chosen)
                    break
                if not available:
                    break

    outcomes = Counter()

    def check_outsiders(allowed, plane, chosen=0):
        maximum = allowed.bit_count() + chosen.bit_count()
        if maximum < TARGET:
            return
        outside = allowed & ~plane
        if not outside:
            count = chosen.bit_count()
            assert count <= 2
            assert not count or maximum < 80
            outcomes[allowed.bit_count(), count] += 1
            return
        point = outside & -outside
        check_outsiders(allowed ^ point, plane, chosen)
        check_outsiders(allowed & ~closed[point], plane, chosen | point)

    canonical_triples = [
        triple for triple in combinations(RESIDUES, 3)
        if all(triple <= tuple(sorted((s * x + k) % 9 for x in triple))
               for s in (-1, 1) for k in RESIDUES)
    ]
    full_slice_assignments = 0
    for triples in combinations_with_replacement(canonical_triples, 3):
        todo = [(axis, triples[axis][j]) for j in range(3) for axis in range(3)]
        for allowed, forced in impose_full_slices(todo, (1 << 729) - 1, (), 0):
            plane = next(b for b in planes if not (forced & ~b))
            check_outsiders(allowed, plane)
            full_slice_assignments += 1

    print("Full-slice assignments:", full_slice_assignments)
    print("Surviving leaves (allowed in plane, chosen outside):", sorted(outcomes.items()))


def verify_neighborhoods():
    plane = [v for v in VERTICES if not syndrome(v)]
    outside = [v for v in VERTICES if syndrome(v)]
    neighbors = {
        v: sum(1 << i for i, u in enumerate(plane) if confusable(v, u))
        for v in outside
    }
    degrees = Counter(mask.bit_count() for mask in neighbors.values())
    assert degrees == {3: 486, 4: 162}
    pair_count = 0
    for x, y in combinations(outside, 2):
        if not confusable(x, y):
            assert (neighbors[x] & neighbors[y]).bit_count() <= 2
            union = (neighbors[x] | neighbors[y]).bit_count()
            assert union >= 4
            pair_count += union == 4
    print("79-word codes:", 72 * (comb(81, 2) + degrees[3] + pair_count))
    print("80-word codes:", 72 * 81)
    assert pair_count == 243

    def rectangle(x, y):
        return sum(neighbors[y] << (81 * i) for i in range(81) if neighbors[x] >> i & 1)

    def compatible(u, v):
        return not (confusable(u[0], v[0]) and confusable(u[1], v[1]))

    def maximum_count(blockers, candidates):
        best = 0
        for i, (word, mask) in enumerate(candidates):
            new_blockers = blockers | mask
            remaining = [
                (later, later_mask) for later, later_mask in candidates[i + 1:]
                if (new_blockers | later_mask).bit_count() <= DELETE_LIMIT
                and compatible(word, later)
            ]
            best = max(best, 1 + maximum_count(new_blockers, remaining))
        return best

    best = 0
    for r, s in product(range(1, 9), repeat=2):
        a, b = (r, 0, 0), (s, 0, 0)
        anchor = rectangle(a, b)
        candidates = []
        for x in outside:
            overlap_x = (neighbors[x] & neighbors[a]).bit_count()
            if not overlap_x:
                continue
            for y in outside:
                overlap_y = (neighbors[y] & neighbors[b]).bit_count()
                union = (anchor.bit_count()
                         + neighbors[x].bit_count() * neighbors[y].bit_count()
                         - overlap_x * overlap_y)
                if union <= DELETE_LIMIT and compatible((a, b), (x, y)):
                    candidates.append(((x, y), rectangle(x, y)))
        best = max(best, 1 + maximum_count(anchor, candidates))
    assert best == 4
    print("Maximum two-block outsiders with at most 17 blockers:", best)


if __name__ == "__main__":
    verify_cube()
    verify_neighborhoods()
