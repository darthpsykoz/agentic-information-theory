"""Verify the Paley induced-subgraph certificates using exact set arithmetic."""

from fractions import Fraction
from itertools import combinations


def translated_triangles(order, triangle):
    return [
        tuple((vertex + shift) % order for vertex in triangle)
        for shift in range(order)
    ]


# Each tuple is the set of vertices receiving one common ground-set label.
COVER_21_4 = [
    (1, 2, 10), (1, 5, 9), (1, 5, 14), (2, 6, 15), (2, 11, 15),
    (4, 5, 13), (4, 6, 8), (4, 12, 13), (5, 6, 7), (6, 10, 14),
    (7, 8, 9), (7, 15, 16), (8, 9, 10), (8, 12, 16), (9, 11, 13),
    (10, 11, 12), (12, 14, 16), (13, 14, 15), (1, 16), (2, 4), (7, 11),
]

COVER_29_5 = [
    (0, 1, 9), (0, 2, 15), (0, 4, 8), (0, 13, 15), (0, 15, 16),
    (1, 2, 10), (1, 3, 16), (1, 5, 9), (1, 14, 16), (2, 3, 11),
    (2, 6, 10), (3, 4, 5), (3, 7, 11), (3, 12, 16), (4, 6, 8),
    (4, 12, 13), (5, 6, 7), (5, 7, 9), (5, 13, 14), (6, 10, 14),
    (6, 14, 15), (7, 8, 16), (7, 11, 15), (8, 9, 10), (9, 11, 13),
    (10, 11, 12), (12, 13, 14), (2, 4), (8, 12),
]


def verify(order, excluded, cover, ground_size, rank, expected_ratio):
    vertices = set(range(order)) - excluded
    residues = {value * value % order for value in range(1, order)}
    pairs = set(combinations(sorted(vertices), 2))
    edges = {pair for pair in pairs if (pair[1] - pair[0]) % order in residues}
    assert len(cover) == ground_size
    assert all(set(clique) <= vertices and len(clique) == len(set(clique))
               for clique in cover)
    assert {edge for clique in cover for edge in combinations(sorted(clique), 2)} == edges

    sets = {
        vertex: frozenset(index for index, clique in enumerate(cover) if vertex in clique)
        for vertex in vertices
    }
    assert all(len(labels) == rank for labels in sets.values())
    assert len(set(sets.values())) == len(vertices)
    assert {pair for pair in pairs if sets[pair[0]].isdisjoint(sets[pair[1]])} == pairs - edges

    for adjacency in (edges, pairs - edges):
        assert any(set(combinations(group, 2)) <= adjacency
                   for group in combinations(sorted(vertices), 3))
        assert all(set(combinations(group, 2)) - adjacency
                   for group in combinations(sorted(vertices), 4))

    ratio = Fraction(len(vertices), 9)
    assert ratio == expected_ratio
    assert ratio > Fraction(3 * rank - 1, 2 * rank)
    print(f"KG({ground_size},{rank}): {len(vertices)} vertices, "
          f"alpha = omega = 3, 2^Delta >= {ratio}")


if __name__ == "__main__":
    verify(13, set(), translated_triangles(13, (0, 1, 4)), 13, 3, Fraction(13, 9))
    verify(17, {0, 3}, COVER_21_4, 21, 4, Fraction(5, 3))
    verify(17, set(), COVER_29_5, 29, 5, Fraction(17, 9))
