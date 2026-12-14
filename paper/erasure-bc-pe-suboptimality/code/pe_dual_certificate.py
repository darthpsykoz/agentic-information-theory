#!/usr/bin/env python3
"""
LABELS: receiver i in this script (0-based) is receiver i+1 in the paper.
Exact-rational verification of the closed-form dual certificate for the ordering-free
relaxation of Wang's packet-evolution (PE) inner bound, and of every number printed in the paper.

Wang, IEEE Trans. Inf. Theory 58(2):931-956, 2012, Proposition 3, constraints (6)-(11)
(the ordering-dependent constraint (12) is dropped).  Receivers are 0..K-1.  A reception law
`pr` maps frozenset(R) -> Pr[the set of receivers that receive the slot is R].

For multipliers lambda=1 on (8), mu_{T,k} on (9), alpha_k on (10), nu_{k,S} on (11), the
weighted sum of (8)-(11), each written as  (linear form) <= rhs, reads
        sum_k alpha_k R_k + sum_v c_v v <= 1      (v ranges over all x and w variables),
and we check c_v >= 0 for every variable and every multiplier >= 0, in exact arithmetic.  Since
all variables are nonnegative this proves sum_k alpha_k R_k <= 1 on the relaxed PE region.

Only the Python standard library is used (fractions).  Run:  python3 pe_dual_certificate.py
"""
import itertools
import random
from fractions import Fraction as F
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING, getcontext

getcontext().prec = 60
fs = frozenset


def subsets(U):
    U = sorted(U)
    return [fs(c) for r in range(len(U) + 1) for c in itertools.combinations(U, r)]


def law_indep(eps):
    K = len(eps)
    out = {}
    for S in subsets(range(K)):
        v = F(1)
        for i in range(K):
            v *= (1 - eps[i]) if i in S else eps[i]
        out[S] = v
    return out


def law_exclusive(q):
    K = len(q)
    out = {S: F(0) for S in subsets(range(K))}
    for i in range(K):
        out[fs([i])] = F(q[i])
    return out


class Law:
    def __init__(self, pr):
        self.pr = {S: F(v) for S, v in pr.items() if v != 0}
        assert sum(self.pr.values()) == 1 and all(v > 0 for v in self.pr.values())
        self._p, self._f = {}, {}

    def p(self, S):          # Wang's p_cup(S): some receiver in S receives
        S = fs(S)
        if S not in self._p:
            self._p[S] = sum((v for R, v in self.pr.items() if R & S), F(0))
        return self._p[S]

    def f(self, A, B):       # Wang's f_p(A \bar B): all of A receive, none of B receives
        key = (fs(A), fs(B))
        if key not in self._f:
            self._f[key] = sum((v for R, v in self.pr.items() if key[0] <= R and not (R & key[1])), F(0))
        return self._f[key]

    def exact(self, S):      # Pr[R = S]
        return self.pr.get(fs(S), F(0))


# ---------------------------------------------------------------------------------------------
# Wang's Proposition 3 without (12):  rows as (dict var -> coeff, rhs), meaning  sum <= rhs.
# R enters (10) as a symbolic column 'R_k'.
# ---------------------------------------------------------------------------------------------
def wang_relaxed_rows(L, K):
    U = fs(range(K))
    rows = {}
    rows[('8',)] = ({('x', T): F(1) for T in subsets(U)}, F(1))                      # (8)
    for T in subsets(U):                                                              # (9)
        for k in T:
            d = {('x', T): F(-1)}
            for S in subsets(U - {k}):
                if (T - {k}) <= S:
                    d[('w', k, S, T - {k})] = d.get(('w', k, S, T - {k}), 0) + 1
            rows[('9', T, k)] = (d, F(0))
    for k in range(K):                                                                # (10)
        rows[('10', k)] = ({('R', k): F(1), ('w', k, fs(), fs()): -L.p(U)}, F(0))
    for k in range(K):                                                                # (11)
        Uk = U - {k}
        for S in subsets(Uk):
            if not S:
                continue
            d = {}
            for T1 in subsets(S):
                d[('w', k, S, T1)] = d.get(('w', k, S, T1), 0) - L.p(U - S)
            for S1 in subsets(Uk):
                if S <= S1:
                    continue
                for T1 in subsets(S1):
                    if T1 <= S:
                        c = L.f(S - T1, U - S)
                        if c:
                            d[('w', k, S1, T1)] = d.get(('w', k, S1, T1), 0) + c
            rows[('11', k, S)] = (d, F(0))
    return rows


def all_vars(K):
    U = fs(range(K))
    V = [('x', T) for T in subsets(U)]
    for k in range(K):
        for S in subsets(U - {k}):
            for T in subsets(S):
                V.append(('w', k, S, T))
    return V


# ---------------------------------------------------------------------------------------------
# Closed-form dual (receivers 0,1,2,3 form the core C; requires p({2}) > 0 and p({3}) > 0).
# ---------------------------------------------------------------------------------------------
def closed_form_dual(L, K):
    assert K >= 4
    U = fs(range(K)); C = fs(range(4))
    p = lambda *S: L.p(S)
    assert p(2) > 0 and p(3) > 0
    D = p(1, 2) + p(1, 3)
    al = p(1, 2) / D
    y1, y2, y3 = 1 / D, al / p(2), (1 - al) / p(3)
    y0 = {1: p(1, 2, 3) / (D * p(0, 2, 3)), 2: (1 - al) / p(0, 1, 3), 3: al / p(0, 1, 2)}

    def nu4(k, Sc):
        assert Sc and k not in Sc and Sc <= C
        if k == 2: return y2
        if k == 3: return y3
        if k == 1: return F(0) if fs([2, 3]) <= Sc else y1
        return y0[next(iter(Sc))] if len(Sc) == 1 else F(0)

    def mu4(Tc, k):
        assert k in Tc and Tc <= C
        if len(Tc) == 1: return F(1)
        if k == 2: return al
        if k == 3: return 1 - al
        if k == 1:
            if fs([2, 3]) <= Tc: return F(0)
            if 2 in Tc: return 1 - al
            if 3 in Tc: return al
            return 1 - p(1, 2, 3) / D                     # Tc = {0,1}
        if len(Tc) >= 3: return F(0)                       # k == 0
        other = next(iter(Tc - {0}))
        return {1: p(1, 2, 3) / D, 2: 1 - al, 3: al}[other]

    pC = p(*C)
    prC = {}
    for R, v in L.pr.items():
        prC[R & C] = prC.get(R & C, F(0)) + v
    alpha4 = {k: (1 + sum(prC.get(Sc, F(0)) * nu4(k, Sc) for Sc in subsets(C - {k}) if Sc)) / pC
              for k in C}
    alpha = {k: (alpha4[k] if k in C else 1 / p(*U)) for k in range(K)}

    def nu(k, S):
        if k not in C: return F(0)
        Sc = S & C
        return nu4(k, Sc) if Sc else alpha4[k]

    def mu(T, k):
        Tc = T & C
        if k not in C:
            return F(1) if len(T) == 1 else F(0)
        if Tc == fs([k]): return F(1)
        return mu4(Tc, k)

    mult = {('8',): F(1)}
    for T in subsets(U):
        for k in T:
            mult[('9', T, k)] = mu(T, k)
    for k in range(K):
        mult[('10', k)] = alpha[k]
        for S in subsets(U - {k}):
            if S:
                mult[('11', k, S)] = nu(k, S)
    return mult, alpha


def check_certificate(L, K, verbose=False):
    rows = wang_relaxed_rows(L, K)
    mult, alpha = closed_form_dual(L, K)
    assert set(mult) == set(rows)
    assert all(m >= 0 for m in mult.values()), "negative multiplier"
    tot, rhs = {}, F(0)
    for key, (d, r) in rows.items():
        m = mult[key]
        if m == 0:
            continue
        rhs += m * r
        for v, c in d.items():
            tot[v] = tot.get(v, F(0)) + m * c
    assert rhs == 1
    for k in range(K):
        assert tot.get(('R', k), 0) == alpha[k]
    for v in all_vars(K):
        assert tot.get(v, F(0)) >= 0, f"dual infeasible at column {v}: {tot.get(v)}"
    return [alpha[k] for k in range(K)]


# ---------------------------------------------------------------------------------------------
# Outer bound, critical vertex, deficiencies
# ---------------------------------------------------------------------------------------------
def a_perm(L, K, pi):
    c = [F(0)] * K
    acc = []
    for k in pi:
        acc.append(k)
        c[k] = 1 / L.p(acc)
    return c


CRIT = [(1, 0, 2, 3), (2, 0, 1, 3), (2, 1, 0, 3), (3, 1, 0, 2)]


def solve(M, b):
    n = len(M)
    A = [[F(v) for v in row] + [F(b[i])] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        inv = 1 / A[c][c]
        A[c] = [v * inv for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fct = A[r][c]
                A[r] = [u - fct * w for u, w in zip(A[r], A[c])]
    return [A[i][n] for i in range(n)]


def rstar(L):
    R = solve([a_perm(L, 4, pi) for pi in CRIT], [1] * 4)
    vals = [sum(c * r for c, r in zip(a_perm(L, 4, pi), R)) for pi in itertools.permutations(range(4))]
    assert max(vals) == 1 and sum(1 for v in vals if v == 1) >= 4 and all(r > 0 for r in R)
    return R


def dec(q, digits, mode):
    d = Decimal(q.numerator) / Decimal(q.denominator)
    return d.quantize(Decimal(1).scaleb(-digits), rounding=mode)


def deficiency_row(name, L, K=4, R=None):
    alpha = check_certificate(L, K)
    if R is None:
        R = rstar(L)
    val = sum(a * r for a, r in zip(alpha, R))
    assert val > 1
    t_ub = 1 / val                      # t_relax(R) <= t_ub
    defic = 1 - t_ub                    # deficiency >= defic
    pct = defic * 100
    print(f"  {name:48s} alpha.R* = {float(val):.10f}   t <= {dec(t_ub, 7, ROUND_CEILING)}"
          f"   deficiency >= {dec(pct, 4, ROUND_FLOOR)} %")
    return R, alpha, defic


def rand_law(K, rng, density):
    pr = {}
    for S in subsets(range(K)):
        if rng.random() < density or len(S) == 1:
            pr[S] = F(rng.randint(1, 30))
    tot = sum(pr.values())
    return {S: v / tot for S, v in pr.items()}


def main():
    rng = random.Random(20261214)
    print("[A] Closed-form dual certificate: exact column-by-column dual feasibility")
    n = 0
    for K in (4, 5):
        for _ in range(40 if K == 4 else 6):
            eps = [F(rng.randint(1, 99), 100) for _ in range(K)]
            check_certificate(Law(law_indep(eps)), K); n += 1
            check_certificate(Law(rand_law(K, rng, rng.choice([0.2, 0.5, 1.0]))), K); n += 1
    check_certificate(Law(law_indep([F(1, 5), F(2, 5), F(3, 5), F(4, 5), F(9, 10), F(1, 2)])), 6); n += 1
    check_certificate(Law(rand_law(6, rng, 0.3)), 6); n += 1
    check_certificate(Law(law_exclusive([F(16, 23), F(3, 23), F(2, 23), F(2, 23)])), 4); n += 1
    # negative control: perturbing one multiplier must break feasibility
    L0 = Law(law_indep([F(1, 5), F(2, 5), F(3, 5), F(4, 5)]))
    rows0 = wang_relaxed_rows(L0, 4); mult0, _ = closed_form_dual(L0, 4)
    mult0[('11', 1, fs([2]))] *= F(1, 2)
    tot0 = {}
    for key, (d0, r0) in rows0.items():
        for v0, c0 in d0.items():
            tot0[v0] = tot0.get(v0, F(0)) + mult0[key] * c0
    assert any(tot0.get(v0, F(0)) < 0 for v0 in all_vars(4)), "negative control failed"
    print(f"  PASSED on {n} reception laws (K = 4, 5, 6; independent, random correlated, exclusive)")

    print("[B] Critical vertex R* on the outer boundary and certified PE deficiencies (Table II)")
    rows = [
        ("indep (1/5, 2/5, 3/5, 4/5)", [F(1, 5), F(2, 5), F(3, 5), F(4, 5)]),
        ("indep (1/5, 2/5, 2/5, 2/5)", [F(1, 5), F(2, 5), F(2, 5), F(2, 5)]),
        ("indep (17/20, 9/10, 93/100, 97/100)", [F(17, 20), F(9, 10), F(93, 100), F(97, 100)]),
        ("indep (1/4, 9/10, 97/100, 98/100)", [F(1, 4), F(9, 10), F(97, 100), F(98, 100)]),
        ("indep (4/5, 99/100, 499/500, 499/500)", [F(4, 5), F(99, 100), F(499, 500), F(499, 500)]),
        ("indep (23/25, 197/200, 989/1000, 991/1000)", [F(23, 25), F(197, 200), F(989, 1000), F(991, 1000)]),
        ("indep (0.99993049, 0.99998668, 0.99999141, 0.99999142)",
         [F(99993049, 10 ** 8), F(99998668, 10 ** 8), F(99999141, 10 ** 8), F(99999142, 10 ** 8)]),
    ]
    out = {}
    for name, eps in rows:
        out[name] = deficiency_row(name, Law(law_indep(eps)))
    L_ex = Law(law_exclusive([F(16, 23), F(3, 23), F(2, 23), F(2, 23)]))
    deficiency_row("exclusive reception q = (16,3,2,2)/23", L_ex)
    # closed-form deficiency formula agrees with the certificate
    for name, eps in rows:
        R, alpha, d = out[name]
        e0, e1, e2, e3 = eps
        L = Law(law_indep(eps)); p = lambda *S: L.p(S)
        g = e0 * (1 - e1) * e2 ** 2 * e3 * (1 - e3) * (e1 - e0) * R[0] / (
            p(0, 1, 2, 3) * (p(1, 2) + p(1, 3)) * p(0, 2) * p(0, 2, 3))
        assert 1 - 1 / (1 + g) == d
    print("  closed-form gap formula of Theorem 2 reproduces every certified value exactly")

    print("[C] K = 5: eps = (1/5, 2/5, 3/5, 4/5, 9/10)")
    eps5 = [F(1, 5), F(2, 5), F(3, 5), F(4, 5), F(9, 10)]
    L5 = Law(law_indep(eps5))
    R4 = rstar(Law(law_indep(eps5[:4])))
    R5 = R4 + [F(0)]
    vals = [sum(c * r for c, r in zip(a_perm(L5, 5, pi), R5)) for pi in itertools.permutations(range(5))]
    assert max(vals) == 1
    alpha5 = check_certificate(L5, 5)
    # strictly positive point in the outer bound: (1-d) (R*,0) + d * (c,...,c)
    cmax = min(1 / sum(a_perm(L5, 5, pi)) for pi in itertools.permutations(range(5)))
    d = F(1, 10 ** 4)
    Rp = [(1 - d) * r + d * cmax for r in R5]
    assert max(sum(c * r for c, r in zip(a_perm(L5, 5, pi), Rp)) for pi in itertools.permutations(range(5))) <= 1
    v = sum(a * r for a, r in zip(alpha5, Rp))
    assert v > 1 and all(r > 0 for r in Rp)
    print(f"  (R*,0) in outer bound; strictly positive point at mixing weight 1/10^4 has alpha.R = "
          f"{float(v):.8f} > 1, deficiency >= {dec((1 - 1 / v) * 100, 4, ROUND_FLOOR)} %")
    print("ALL EXACT CHECKS PASSED")


if __name__ == "__main__":
    main()
