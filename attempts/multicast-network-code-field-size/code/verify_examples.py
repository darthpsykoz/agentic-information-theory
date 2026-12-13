"""Brute-force check of the three example networks of the attempt file.

Each network is given in the point model (points 0,1,2 = e1,e2,e3; point i>=3
lies in the span of its parents; a sink is a triple that must be independent).
For each field size q we enumerate every assignment of projective points and
report whether some assignment satisfies all sinks.  We also print a generic
(random) solution over F_1000003 certifying min-cut >= 3 for every sink.
"""
from gf import Plane
from search import bad_masks, generic_triples

EXAMPLES = {
    "N3": ([(0, 1), (0, 2), (3, 4)],
           [(1, 2, 5), (1, 3, 5), (2, 4, 5)]),
    "N5": ([(0, 1), (0, 2), (1, 4), (2, 3)],
           [(0, 5, 6), (2, 5, 6), (1, 5, 6), (3, 4, 5), (3, 4, 6)]),
    "N6": ([(0, 1), (2, 3), (0, 4), (3, 5)],
           [(1, 2, 6), (1, 2, 5), (1, 4, 6), (0, 2, 6), (2, 4, 6), (1, 5, 6)]),
}

if __name__ == "__main__":
    for name, (circ, sinks) in EXAMPLES.items():
        gen = set(generic_triples(circ))
        assert all(tuple(sorted(s)) in gen for s in sinks), name  # generically solvable
        res = {}
        for q in (2, 3, 4, 5, 7, 8):
            P = Plane(q)
            mins = bad_masks(circ, P, [tuple(sorted(s)) for s in sinks])
            res[q] = 0 in mins  # some assignment violates no sink
        print(name, "sinks =", len(sinks), "solvable over F_q:", res)
