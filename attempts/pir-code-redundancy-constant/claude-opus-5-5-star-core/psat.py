# Problem (P): points x_e in F_2^h for the edges e of K_n, and for each vertex y
# two linear forms lam_y, mu_y on F_2^h with disjoint supports such that
#     (lam_y . x_e) * (mu_y . x_e) = [y in e]   for every vertex y and edge e.
# Prints the least h for which (P) is satisfiable (CaDiCaL via python-sat).
# Usage: python psat.py N_MIN N_MAX
import sys
import itertools
from pysat.solvers import Cadical153
from pysat.formula import IDPool


def solve(n, h):
    pool = IDPool()
    cl = []
    V = range(n)
    E = list(itertools.combinations(V, 2))
    X = {(e, j): pool.id(('x', e, j)) for e in E for j in range(h)}
    A = {(y, j): pool.id(('a', y, j)) for y in V for j in range(h)}
    B = {(y, j): pool.id(('b', y, j)) for y in V for j in range(h)}
    for y in V:
        for j in range(h):
            cl.append([-A[y, j], -B[y, j]])

    def xor_chain(terms):
        prev = None
        for (p, q) in terms:
            t = pool.id(('and', p, q))
            cl.extend([[-t, p], [-t, q], [t, -p, -q]])
            if prev is None:
                prev = t
                continue
            z = pool.id(('xor', prev, t))
            cl.extend([[-z, prev, t], [-z, -prev, -t], [z, -prev, t], [z, prev, -t]])
            prev = z
        return prev

    for y in V:
        for e in E:
            la = xor_chain([(A[y, j], X[e, j]) for j in range(h)])
            mb = xor_chain([(B[y, j], X[e, j]) for j in range(h)])
            if y in e:
                cl.append([la])
                cl.append([mb])
            else:
                cl.append([-la, -mb])
    s = Cadical153(bootstrap_with=cl)
    r = s.solve()
    model = s.get_model() if r else None
    s.delete()
    if not r:
        return None
    ms = set(l for l in model if l > 0)
    pts = {e: [int(X[e, j] in ms) for j in range(h)] for e in E}
    lam = {y: [int(A[y, j] in ms) for j in range(h)] for y in V}
    mu = {y: [int(B[y, j] in ms) for j in range(h)] for y in V}
    return pts, lam, mu


def check(n, sol):
    pts, lam, mu = sol
    for y in range(n):
        assert not any(a and b for a, b in zip(lam[y], mu[y]))
        for e, x in pts.items():
            l = sum(a * b for a, b in zip(lam[y], x)) % 2
            m = sum(a * b for a, b in zip(mu[y], x)) % 2
            assert l * m == (1 if y in e else 0)
    return True


if __name__ == '__main__':
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        h = 1
        while True:
            sol = solve(n, h)
            if sol is not None:
                check(n, sol)
                print(f"n={n}: min h = {h}", flush=True)
                print("  lam:", [''.join(map(str, sol[1][y])) for y in range(n)])
                print("  mu: ", [''.join(map(str, sol[2][y])) for y in range(n)])
                break
            h += 1
