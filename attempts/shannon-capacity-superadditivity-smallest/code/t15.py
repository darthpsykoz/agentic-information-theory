"""The 15 points of T(K_{3,3}) (gemini-b1 vectors) inside the 30-point F_3^4 'minus' geometry."""
import itertools
from geo import geom, theta_fast, sub_edges

V, orth = geom(3, 4, 'minus')
vecs = [(0, 0, 0, 1), (1, 1, 1, 1), (1, 1, 1, 2), (0, 1, 2, 0), (2, 0, 1, 0), (1, 2, 0, 0), (1, 0, 0, 0),
        (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 2), (1, 0, 1, 2), (1, 1, 0, 2), (0, 1, 1, 1), (1, 0, 1, 1),
        (1, 1, 0, 1)]


def norm(v):
    f = next(x for x in v if x)
    inv = 1 if f == 1 else 2
    return tuple((inv * x) % 3 for x in v)


S15 = [V.index(norm(v)) for v in vecs]
if __name__ == '__main__':
    print(S15)
    for k in (15, 14, 13, 12):
        vals = []
        for W in itertools.combinations(S15, k):
            tg = theta_fast(k, sub_edges(W, orth, False))
            tk = theta_fast(k, sub_edges(W, orth, True))
            vals.append((tg, tk, W))
        vals.sort(reverse=True)
        print(k, 'max theta(G[W]) %.5f' % vals[0][0], 'min 4theta(K[W]) %.4f' % (4 * min(v[1] for v in vals)),
              flush=True)
