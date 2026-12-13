"""Wang (IEEE T-IT 2012, arXiv:1010.2436v1) Proposition 3 packet-evolution (PE) inner bound, transcribed
as an LP: variables x_S (S subset of [K]), w_{k;S->T} (T subset S subset [K]\\k), and a scale t.
Constraints (8) sum x_S <= 1, (9), (10), (11) and, for a cardinality-compatible ordering, (12).
With order=None, constraint (12) is dropped: this ORDERING-FREE RELAXATION contains Lambda_l for every
one of the prod_k C(K,k)! orderings, hence contains Wang's Corollary-1 inner bound conv(U_l Lambda_l).

We compute t_PE(R) = max{t : t*R in region}.  Usage:
  python3 ebc4_wang_pe_lp.py k3check      # K=3: lex/all-orderings PE LP reaches the outer bound
  python3 ebc4_wang_pe_lp.py rstar        # K=4 at gemini's critical vertex R*: lex == relaxed < 1
  python3 ebc4_wang_pe_lp.py random N     # K=4 random directions (Wang's experiment): no gap
  python3 ebc4_wang_pe_lp.py vsearch SEED N   # max PE deficiency over all positive outer vertices
  python3 ebc4_wang_pe_lp.py ersearch     # exclusive-reception (heavy-erasure) limit, local optimum
"""
import sys, itertools, time
import numpy as np
from scipy.optimize import linprog
from ebc4_common import subsets, law_indep, law_er, pcup, fp, outer_coef, rstar_exact, outer_vertices, fs
from fractions import Fraction as F


def build_rows(pr, K, R, order=None):
    """Rows (dict var->coef, rhs) meaning sum coef*var <= rhs, all vars >= 0."""
    U = fs(range(K))
    SS = subsets(U)
    var = {}
    for S in SS:
        var[('x', S)] = len(var)
    for k in range(K):
        for S in subsets(U - {k}):
            for T in subsets(S):
                var[('w', k, S, T)] = len(var)
    var['t'] = len(var)
    one = 1 + 0 * next(iter(pr.values()))
    rows = [({var[('x', S)]: one for S in SS}, one)]                       # (8)
    for T in SS:                                                            # (9)
        for k in T:
            d = {var[('x', T)]: -one}
            for S in subsets(U - {k}):
                if (T - {k}) <= S:
                    j = var[('w', k, S, T - {k})]
                    d[j] = d.get(j, 0) + one
            rows.append((d, 0 * one))
    for k in range(K):                                                      # (10)
        rows.append(({var[('w', k, fs(), fs())]: -pcup(pr, U), var['t']: R[k]}, 0 * one))
    lt = (lambda X, Y: order[X] < order[Y]) if order is not None else None
    for k in range(K):
        Uk = U - {k}
        for S in subsets(Uk):
            if not S:
                continue
            po = pcup(pr, U - S)
            d = {}                                                          # (11)
            for T1 in subsets(S):
                j = var[('w', k, S, T1)]
                d[j] = d.get(j, 0) - po
            for S1 in subsets(Uk):
                if S <= S1:
                    continue
                for T1 in subsets(S1):
                    if T1 <= S:
                        c = fp(pr, S - T1, U - S)
                        if c:
                            j = var[('w', k, S1, T1)]
                            d[j] = d.get(j, 0) + c
            rows.append((d, 0 * one))
            if order is None:
                continue
            for T in subsets(S):                                            # (12)
                if T == S:
                    continue
                d = {}
                for T1 in subsets(S):
                    if T1 == T or lt(T1 | {k}, T | {k}):
                        j = var[('w', k, S, T1)]
                        d[j] = d.get(j, 0) + po
                for S1 in subsets(Uk):
                    if lt(S1, S) and T <= S1:
                        j = var[('w', k, S1, T)]
                        d[j] = d.get(j, 0) - fp(pr, S - T, U - S)
                for S1 in subsets(Uk):
                    if S <= S1:
                        continue
                    for T1 in subsets(S1):
                        if T1 <= S and lt(T1 | {k}, T | {k}):
                            j = var[('w', k, S1, T1)]
                            d[j] = d.get(j, 0) - fp(pr, S - T1, U - S)
                rows.append((d, 0 * one))
    return var, rows


def to_dense(var, rows):
    n = len(var)
    A = np.zeros((len(rows), n))
    b = np.zeros(len(rows))
    for i, (d, r) in enumerate(rows):
        for j, c in d.items():
            A[i, j] = float(c)
        b[i] = float(r)
    return A, b


def t_pe(pr, K, R, order=None):
    prf = {k: float(v) for k, v in pr.items()}
    var, rows = build_rows(prf, K, [float(r) for r in R], order)
    A, b = to_dense(var, rows)
    c = np.zeros(len(var))
    c[var['t']] = -1
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * len(var), method='highs')
    assert res.status == 0, res.message
    return -res.fun


def lex_order(K):
    """Wang's Section VI-D ordering: by cardinality, then binary number with receiver 0 as MSB."""
    key = lambda S: (len(S), sum(1 << (K - 1 - i) for i in S))
    return {S: r for r, S in enumerate(sorted(subsets(range(K)), key=key))}


def all_orders(K):
    SS = subsets(range(K))
    layers = [[S for S in SS if len(S) == m] for m in range(K + 1)]
    for perms in itertools.product(*[itertools.permutations(L) for L in layers]):
        seq = [S for L in perms for S in L]
        yield {S: i for i, S in enumerate(seq)}


def outer_t(pr, K, v):
    return 1 / max(sum(float(a) * b for a, b in zip(outer_coef(pr, K, p), v)) for p in itertools.permutations(range(K)))


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'k3check':
        rng = np.random.default_rng(1)
        for _ in range(10):
            eps = list(rng.random(3)); pr = law_indep(eps); v = rng.random(3)
            R = v * outer_t(pr, 3, v)
            best = max(t_pe(pr, 3, R, o) for o in all_orders(3))
            print('K=3 eps', np.round(eps, 3), 'best ordering t =', round(best, 12), ' relaxed t =', round(t_pe(pr, 3, R), 12))
    elif mode == 'rstar':
        for eps in [(F(1, 5), F(2, 5), F(3, 5), F(4, 5)), (F(17, 20), F(9, 10), F(93, 100), F(97, 100)),
                    (F(1, 4), F(9, 10), F(97, 100), F(98, 100)), (F(23, 25), F(197, 200), F(989, 1000), F(991, 1000))]:
            pr = law_indep(eps); R, mx = rstar_exact(pr)
            print([str(e) for e in eps], 'R* =', [round(float(r), 6) for r in R], 'max perm functional =', mx,
                  ' t_PE(lex) =', t_pe(pr, 4, R, lex_order(4)), ' t_PE(relaxed) =', t_pe(pr, 4, R))
    elif mode == 'random':
        N = int(sys.argv[2]); rng = np.random.default_rng(5); mx = 0; mn = 2
        for _ in range(N):
            eps = list(rng.random(4)); pr = law_indep(eps); v = rng.random(4); R = v * outer_t(pr, 4, v)
            mx = max(mx, t_pe(pr, 4, R)); mn = min(mn, t_pe(pr, 4, R, lex_order(4)))
        print('random directions: max relaxed t =', mx, ' min lex t =', mn)
    elif mode == 'vsearch':
        rng = np.random.default_rng(int(sys.argv[2])); N = int(sys.argv[3]); best = (0, None, None); t0 = time.time()
        for it in range(N):
            m = it % 3
            if m == 0: eps = np.sort(rng.random(4))
            elif m == 1: eps = np.sort(1 - 10 ** (-rng.uniform(0.3, 3, 4)))
            else: eps = np.sort(1 - 10 ** (-rng.uniform(0, 2.5, 4)))
            pr = law_indep(list(eps))
            for v in outer_vertices(pr):
                d = 1 - t_pe(pr, 4, v)
                if d > best[0]: best = (d, eps, v)
        print('max PE deficiency over positive outer vertices:', best, 'secs', round(time.time() - t0))
    elif mode == 'ersearch':
        from scipy.optimize import minimize
        def worst(q):
            q = np.abs(q); q = q / q.sum(); pr = law_er(list(q))
            return max(1 - t_pe(pr, 4, v) for v in outer_vertices(pr))
        q0 = np.array([16, 3, 2, 2]) / 23
        print('ER q=(16,3,2,2)/23 worst-vertex deficiency', worst(q0))
        r = minimize(lambda x: -worst(x), q0, method='Nelder-Mead', options={'maxiter': 250, 'xatol': 1e-5, 'fatol': 1e-9})
        q = np.abs(r.x); q /= q.sum(); print('local optimum q =', q, ' deficiency =', -r.fun)
