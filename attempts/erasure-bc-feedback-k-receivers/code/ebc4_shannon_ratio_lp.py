"""Stage-wise Shannon + erasure-ratio LP outer bound (any reception law, K=4).
Ground set: M_0..M_3 and Y_k^{(s)} (output of receiver k during stage s), s=0..L-1, all entropies
conditioned on the whole erasure sequence and normalized by n.  Constraints (all valid for every
feedback code, with the stage lengths fixed to n/L):
  * h is a polymatroid (elemental Shannon inequalities);
  * h(M_A) = t * sum_{k in A} R_k  (independent uniform messages);
  * h(everything) = h(M_[4])  (outputs are functions of messages given erasures);
  * Fano: h(M_k, Y_k^{all}) = h(Y_k^{all});
  * per stage s, with Delta_s(A,S) = h(Y_S^{<=s}, M_A) - h(Y_S^{<s}, M_A)
        = p(S) * sum_{slots in stage s} H(X_t | Y_S^{t-1}, M_A, E^{t-1}) :
      Delta_s(A,S) <= p(S)/L,   Delta_s(A',S')/p(S') <= Delta_s(A,S)/p(S)  (A<=A', S<=S').
Maximize t.  L=1 is gemini's Claim-5 LP (without Ingleton).  By the direct-sum lemma (Claim 4 of the
attempt) the value does not depend on L.
Usage: python3 ebc4_shannon_ratio_lp.py rstar L      |   python3 ebc4_shannon_ratio_lp.py corr SEED N
"""
import sys, itertools, time
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from ebc4_common import pcup, subsets, law_indep, rstar_exact, outer_vertices, fs
from fractions import Fraction as F


def build(pr, K, R, L):
    N = K + K * L; full = (1 << N) - 1
    it = 1 << N; nvar = it + 1
    rows, cols, vals, b = [], [], [], []
    er, ec, ev, beq = [], [], [], []
    cnt = [0, 0]
    def ub(co, rhs):
        for c_, v in co: rows.append(cnt[0]); cols.append(c_); vals.append(v)
        b.append(rhs); cnt[0] += 1
    def eq(co, rhs):
        for c_, v in co: er.append(cnt[1]); ec.append(c_); ev.append(v)
        beq.append(rhs); cnt[1] += 1
    eq([(0, 1)], 0)
    for i in range(N):
        ub([(full ^ (1 << i), 1), (full, -1)], 0)
    for i in range(N):
        for j in range(i + 1, N):
            rest = [k for k in range(N) if k != i and k != j]
            for m in range(1 << (N - 2)):
                Km = 0
                for bi, k in enumerate(rest):
                    if m >> bi & 1: Km |= 1 << k
                ub([(Km | 1 << i | 1 << j, 1), (Km, 1), (Km | 1 << i, -1), (Km | 1 << j, -1)], 0)
    Mm = lambda A: sum(1 << k for k in A)
    Ym = lambda S, s0, s1: sum(1 << (K + K * s + k) for k in S for s in range(s0, s1))
    for A in subsets(range(K)):
        if A: eq([(Mm(A), 1), (it, -sum(R[k] for k in A))], 0)
    eq([(full, 1), (Mm(range(K)), -1)], 0)
    for k in range(K):
        y = Ym([k], 0, L); eq([(y | 1 << k, 1), (y, -1)], 0)
    SSne = [S for S in subsets(range(K)) if S]
    delta = lambda A, S, s: [(Mm(A) | Ym(S, 0, s + 1), 1), (Mm(A) | Ym(S, 0, s), -1)]
    for s in range(L):
        for A in subsets(range(K)):
            for S in SSne:
                pS = pcup(pr, S)
                ub(delta(A, S, s), pS / L)
                for k in range(K):
                    if k not in S:
                        p2 = pcup(pr, S | {k})
                        ub([(v, c / p2) for v, c in delta(A, S | {k}, s)] + [(v, -c / pS) for v, c in delta(A, S, s)], 0)
                    if k not in A:
                        ub(delta(A | {k}, S, s) + [(v, -c) for v, c in delta(A, S, s)], 0)
    Aub = sp.csr_matrix((vals, (rows, cols)), shape=(cnt[0], nvar))
    Aeq = sp.csr_matrix((ev, (er, ec)), shape=(cnt[1], nvar))
    c = np.zeros(nvar); c[it] = -1
    return c, Aub, np.array(b, float), Aeq, np.array(beq, float)


def t_shannon(pr, R, L=1):
    prf = {k: float(v) for k, v in pr.items()}
    c, Aub, b, Aeq, beq = build(prf, 4, [float(r) for r in R], L)
    res = linprog(c, A_ub=Aub, b_ub=b, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * len(c), method='highs')
    assert res.status == 0, res.message
    return -res.fun


if __name__ == '__main__':
    if sys.argv[1] == 'rstar':
        L = int(sys.argv[2])
        for eps in [(F(1, 5), F(2, 5), F(3, 5), F(4, 5)), (F(23, 25), F(197, 200), F(989, 1000), F(991, 1000))]:
            pr = law_indep(eps); R, mx = rstar_exact(pr); t0 = time.time()
            print([str(e) for e in eps], 'L =', L, ' t_Shannon+ratio(R*) =', t_shannon(pr, R, L), ' secs', round(time.time() - t0, 1))
    elif sys.argv[1] == 'corr':
        SETS = [fs(S) for r in range(1, 5) for S in itertools.combinations(range(4), r)]
        rng = np.random.default_rng(int(sys.argv[2])); worst = (2, None); nv = 0
        for _ in range(int(sys.argv[3])):
            k = rng.integers(2, 8); idx = rng.choice(len(SETS), size=k, replace=False); w = rng.dirichlet(np.ones(k))
            pr = {S: 0.0 for S in subsets(range(4))}
            for i, j in enumerate(idx): pr[SETS[j]] = w[i]
            if any(pcup(pr, [i]) < 1e-6 for i in range(4)): continue
            for v in outer_vertices(pr):
                nv += 1; t = t_shannon(pr, v)
                if t < worst[0]: worst = (t, {tuple(sorted(S)): round(x, 4) for S, x in pr.items() if x > 0})
        print('vertices tested', nv, ' min LP value', worst)
