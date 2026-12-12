"""Shannon LP lower bound on the max share ratio of selector access structures.

Participants are bits 1..N of a mask (bit 0 = secret).  A selector is (helper_mask, edges);
a coalition A is qualified iff for some selector, helper_mask is a subset of A and A meets
every edge (u, v) of that selector.  Full Shannon LP (all elemental inequalities), exact
reconstruction/privacy equalities for every coalition, H(S) = 1.
"""
import itertools, sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def qualified(m, selectors):
    return any((m & hm) == hm and all((m >> u & 1) or (m >> v & 1) for u, v in E)
               for hm, E in selectors)


def shannon_sigma(N, selectors, objective="max"):
    n = N + 1; full = (1 << n) - 1; nv = 1 << n
    R, C, V, b = [], [], [], []; r = 0

    def add(d):
        nonlocal r
        for kk, vv in d.items():
            if vv: R.append(r); C.append(kk); V.append(vv)
        b.append(0); r += 1
    for i in range(n): add({full ^ (1 << i): 1, full: -1})
    for i, j in itertools.combinations(range(n), 2):
        rest = [t for t in range(n) if t not in (i, j)]
        for rr in range(len(rest) + 1):
            for K in itertools.combinations(rest, rr):
                Km = sum(1 << t for t in K)
                add({Km | 1 << i: -1, Km | 1 << j: -1, Km | 1 << i | 1 << j: 1, Km: 1})
    if objective == "max":
        for p in range(1, n): add({1 << p: 1, nv: -1})
    A_ub = csr_matrix((V, (R, C)), shape=(r, nv + 1))
    ER, EC, EV, be = [], [], [], []; e = 0

    def eq(d, rhs):
        nonlocal e
        for kk, vv in d.items(): ER.append(e); EC.append(kk); EV.append(vv)
        be.append(rhs); e += 1
    eq({0: 1}, 0); eq({1: 1}, 1)
    for m in range(2, nv, 2): eq({m | 1: 1, m: -1}, 0 if qualified(m, selectors) else 1)
    A_eq = csr_matrix((EV, (ER, EC)), shape=(e, nv + 1))
    c = np.zeros(nv + 1)
    if objective == "max": c[nv] = 1
    else:
        for p in range(1, n): c[1 << p] = 1
    res = linprog(c, A_ub=A_ub, b_ub=np.array(b, float), A_eq=A_eq, b_eq=np.array(be, float),
                  bounds=[(0, None)] * (nv + 1), method="highs")
    return res.fun, res.x


def cycle2(m):
    """Two selectors whose matchings form one alternating 2m-cycle X0 Y0 X1 Y1 ... .
    Data X_i = bit 1+i, Y_i = bit 1+m+i, helpers a = bit 2m+1, b = bit 2m+2."""
    X = lambda i: 1 + i % m; Y = lambda i: 1 + m + i % m
    Ea = [(Y(i), X(i)) for i in range(m)]
    Eb = [(Y(i), X(i + 1)) for i in range(m)]
    return 2 * m + 2, [(1 << (2 * m + 1), Ea), (1 << (2 * m + 2), Eb)]


def cyclic(m, shifts):
    """Data X_i, Y_i (i in Z_m); one singleton helper per shift s, selecting
    M_s = {(Y_i, X_{i+s})}.  cyclic(k, range(k)) is Williamson's Gamma_k;
    cyclic(m, [0, 1]) is cycle2(m)."""
    X = lambda i: 1 + i % m; Y = lambda i: 1 + m + i % m
    sel = [(1 << (2 * m + 1 + j), [(Y(i), X(i + s)) for i in range(m)]) for j, s in enumerate(shifts)]
    return 2 * m + len(shifts), sel


if __name__ == "__main__" and len(sys.argv) > 2 and sys.argv[1] == "cyclic":
    # usage: selector_lp.py cyclic m s1,s2,... [total]
    import time
    m = int(sys.argv[2]); shifts = [int(t) for t in sys.argv[3].split(",")]
    N, sel = cyclic(m, shifts)
    t = time.time(); v, _ = shannon_sigma(N, sel)
    print("cyclic m=%d shifts=%s n=%d: Shannon sigma >= %.6f  (%.1fs)" % (m, shifts, N, v, time.time() - t), flush=True)
    if len(sys.argv) > 4:
        vt, _ = shannon_sigma(N, sel, "sum"); print("   min total = %.6f" % vt, flush=True)
elif __name__ == "__main__":
    for m in map(int, sys.argv[1:]):
        N, sel = cycle2(m)
        v, _ = shannon_sigma(N, sel)
        vt, _ = shannon_sigma(N, sel, "sum")
        print("2-selector on 2m-cycle m=%d: Shannon sigma >= %.6f ; min total = %.6f" % (m, v, vt), flush=True)
