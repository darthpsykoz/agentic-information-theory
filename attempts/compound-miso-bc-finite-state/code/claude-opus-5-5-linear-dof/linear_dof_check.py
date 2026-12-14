#!/usr/bin/env python3
"""Checks for the linear-DoF theorem of the two-user, two-antenna compound MISO BC.

Model (field F, T symbol extensions): transmit space F^T (x) F^2, receiver with
row h in F^{1x2} applies H_h = I_T (x) h.  User-1 subspace V1, user-2 subspace V2.

(A) Exact verification over Q (integer channel rows) that the explicit scheme
    V1 = span{w_k (x) n(b_k)}, V2 = span{u_j (x) n(a_j)},  T = J1 + J2 - 1
    is decodable at every state (H injective on own subspace, own and other
    images intersect trivially), i.e. linear sum DoF (J1+J2)/(J1+J2-1).
(B) Exhaustive check over small prime fields of the Kronecker independence
    lemma:  if H_a is injective on V then  sum_k dim(V cap ker H_{b_k}) <= dim V
    for pairwise non-parallel b_k, none parallel to a.
(C) Exhaustive check over F_3, T = 2 that every decodable pair (V1, V2) obeys
    J2 dim V2 + (J2-1) dim V1 <= J2 T and J1 dim V1 + (J1-1) dim V2 <= J1 T.
Usage: python3 linear_dof_check.py
"""
import itertools, random
from fractions import Fraction

# ---------------------------------------------------------------- exact rank
def rank_mod(rows, p=None):
    """Rank of a list of rows; exact over Q (Fractions) if p is None, else over F_p."""
    M = [list(r) for r in rows]
    if not M:
        return 0
    if p is None:
        M = [[Fraction(x) for x in r] for r in M]
    else:
        M = [[x % p for x in r] for r in M]
    rk, ncol = 0, len(M[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = (1 / M[rk][c]) if p is None else pow(M[rk][c], p - 2, p)
        M[rk] = [(x * inv) if p is None else (x * inv) % p for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]
                M[i] = [(x - f * y) if p is None else (x - f * y) % p for x, y in zip(M[i], M[rk])]
        rk += 1
        if rk == len(M):
            break
    return rk

def kron_vec(w, n):          # w in F^T, n in F^2 -> F^{2T}, index (t, c) -> 2t + c
    return [w[t] * n[c] for t in range(len(w)) for c in range(2)]

def apply_H(h, v):           # (I_T (x) h) v
    T = len(v) // 2
    return [h[0] * v[2 * t] + h[1] * v[2 * t + 1] for t in range(T)]

def null(h):                 # n with h.n = 0
    return (h[1], -h[0])

def decodable(H_rows_by_state, own, other, p=None):
    """own, other: lists of vectors.  Check H injective on span(own) and
    H span(own) cap H span(other) = 0  (equivalently rank conditions)."""
    for h in H_rows_by_state:
        Ho = [apply_H(h, v) for v in own]
        Hx = [apply_H(h, v) for v in other]
        r_own = rank_mod(Ho, p)
        if r_own != rank_mod(own, p) or r_own != len(own):
            return False
        if rank_mod(Ho + Hx, p) != r_own + rank_mod(Hx, p):
            return False
    return True

# ---------------------------------------------------------------- (A)
def check_explicit_scheme(J1, J2, seed=0):
    rnd = random.Random(seed)
    # integer channel rows with pairwise distinct directions (slopes)
    slopes = rnd.sample(range(-20, 21), J1 + J2)
    A = [(1, s) for s in slopes[:J1]]
    B = [(1, s) for s in slopes[J1:]]
    T = J1 + J2 - 1
    for _ in range(20):
        W = [[rnd.randint(-9, 9) for _ in range(T)] for _ in range(J2)]
        U = [[rnd.randint(-9, 9) for _ in range(T)] for _ in range(J1)]
        V1 = [kron_vec(W[k], null(B[k])) for k in range(J2)]
        V2 = [kron_vec(U[j], null(A[j])) for j in range(J1)]
        if decodable(A, V1, V2) and decodable(B, V2, V1):
            return A, B, T, len(V1), len(V2)
    return None

# ---------------------------------------------------------------- subspace enumeration over F_p
def all_subspaces(dim, p):
    """Enumerate all subspaces of F_p^dim via reduced row echelon forms."""
    subs = []
    for k in range(dim + 1):
        for pivots in itertools.combinations(range(dim), k):
            free = [(i, c) for i in range(k) for c in range(pivots[i] + 1, dim) if c not in pivots]
            for vals in itertools.product(range(p), repeat=len(free)):
                M = [[0] * dim for _ in range(k)]
                for i in range(k):
                    M[i][pivots[i]] = 1
                for (i, c), v in zip(free, vals):
                    M[i][c] = v
                subs.append(M)
    return subs

def dim_cap_kernel(V, h, p):
    """dim(V cap ker H_h) = dim V - rank(H_h V)."""
    return len(V) - rank_mod([apply_H(h, v) for v in V], p) if V else 0

def check_lemma(p, T):
    dirs = [(1, s) for s in range(p)] + [(0, 1)]          # all projective points
    subs = all_subspaces(2 * T, p)
    worst = None
    count = 0
    for a in dirs:
        bs = [d for d in dirs if d != a]
        for V in subs:
            if not V or rank_mod([apply_H(a, v) for v in V], p) != len(V):
                continue                                   # need H_a injective on V
            tot = sum(dim_cap_kernel(V, b, p) for b in bs)  # all other directions at once
            count += 1
            slack = len(V) - tot
            if worst is None or slack < worst:
                worst = slack
    return len(subs), count, worst

def check_pairs_F3_T2():
    p, T = 3, 2
    dirs = [(1, 0), (1, 1), (1, 2), (0, 1)]
    subs = [V for V in all_subspaces(2 * T, p) if V]
    viol = 0
    best = {}
    for J1 in (1, 2, 3):
        for A in itertools.combinations(dirs, J1):
            rest = [d for d in dirs if d not in A]
            for J2 in range(1, len(rest) + 1):
                for B in itertools.combinations(rest, J2):
                    for V1 in subs:
                        if not all(rank_mod([apply_H(a, v) for v in V1], p) == len(V1) for a in A):
                            continue
                        for V2 in subs:
                            if rank_mod(V1 + V2, p) != len(V1) + len(V2):
                                continue
                            if decodable(A, V1, V2, p) and decodable(B, V2, V1, p):
                                d1, d2 = len(V1), len(V2)
                                if J2 * d2 + (J2 - 1) * d1 > J2 * T or J1 * d1 + (J1 - 1) * d2 > J1 * T:
                                    viol += 1
                                key = (J1, J2)
                                best[key] = max(best.get(key, 0), d1 + d2)
    return viol, best

if __name__ == '__main__':
    print('(A) explicit Kronecker scheme over Q, exact rational rank:')
    for J1, J2 in [(1, 2), (1, 3), (1, 5), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (5, 7)]:
        r = check_explicit_scheme(J1, J2)
        assert r is not None, (J1, J2)
        A, B, T, s1, s2 = r
        print(f'  J1={J1} J2={J2}: T={T}, streams ({s1},{s2}), sum DoF {Fraction(s1 + s2, T)}'
              f' = (J1+J2)/(J1+J2-1) = {Fraction(J1 + J2, J1 + J2 - 1)}  [A slopes {[a[1] for a in A]}, B slopes {[b[1] for b in B]}]')
    print('(B) Kronecker independence lemma, exhaustive:')
    for p, T in [(3, 2), (5, 2), (3, 3)]:
        n, c, w = check_lemma(p, T)
        print(f'  F_{p}, T={T}: {n} subspaces, {c} (a,V) pairs with H_a injective; min slack dim V - sum_k dim(V cap ker H_bk) = {w} (>= 0 required)')
    print('(C) F_3, T=2 exhaustive decodable pairs:')
    viol, best = check_pairs_F3_T2()
    print('  violations of linear outer bound:', viol)
    for k in sorted(best):
        J1, J2 = k
        print(f'  (J1,J2)={k}: max d1+d2 streams = {best[k]} over T=2 ; bound (J1+J2)/(J1+J2-1)*T = {Fraction(2 * (J1 + J2), J1 + J2 - 1)}')
