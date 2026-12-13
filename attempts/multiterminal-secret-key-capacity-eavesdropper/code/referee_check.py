"""Referee check (independent re-implementation, GF(2) bitmask linear algebra, exact Fractions).

Checks for 2026-12-12-claude-opus-5-5-binary-three-terminal-linear.md:
 (A) Theorem 1: for random binary 3-terminal FLS (common kernel 0) with random linear W,
     linear achievable rate  d - max_{T<=F2^2} b(T)/dim T  (computed from B directly)
     == min over ALL linear J (every subspace of rowspace(W)) of CN(X|J)
     (computed from ranks only: H(X_C|J) = rk[A_C;R] - rk R), and == d - max_P beta_P
     (beta from the closed formula s_P + sum h_C).
 (B) Proposition 3: binary K4 PIN with matching-XOR Eve: d, b(T) for all 15 T, partition ratios.
 (C) Exhaustive over all 2824 nonzero wiretapper row spaces of binary K4: count of instances
     with linear rate < partition bound.
Usage: python3 -I referee_check.py [ntrials]
"""
import sys, random, itertools
from fractions import Fraction

# ---------- GF(2) linear algebra on int bitmasks ----------
def reduce_basis(vecs):
    """return list of independent vectors (echelon by leading bit) spanning vecs"""
    basis = {}  # lead bit -> vector
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return list(basis.values())

def rank(vecs):
    return len(reduce_basis(vecs))

def kernel(rows, n):
    """kernel of linear map x -> (r.x)_r on F2^n; rows are int bitmasks of length n"""
    # echelon basis, then full RREF
    R = sorted(reduce_basis(rows), key=lambda x: -x.bit_length())
    for i in range(len(R)):
        h = R[i].bit_length() - 1
        for j in range(len(R)):
            if j != i and (R[j] >> h) & 1:
                R[j] ^= R[i]
    pivots = {R[i].bit_length() - 1: R[i] for i in range(len(R))}
    free = [c for c in range(n) if c not in pivots]
    ker = []
    for f in free:
        x = 1 << f
        for h, r in pivots.items():
            if (r >> f) & 1:
                x |= 1 << h
        ker.append(x)
    return ker

def dot(a, b):
    return bin(a & b).count("1") & 1

def apply(rows, x):
    """matrix (list of row bitmasks) times vector x -> bitmask of outputs"""
    out = 0
    for k, r in enumerate(rows):
        if dot(r, x):
            out |= 1 << k
    return out

def intersect_dim(U, V):
    return rank(U) + rank(V) - rank(U + V)

def all_subspaces(n):
    """all nonzero subspaces of F2^n as lists of basis bitmasks (canonical by span set)"""
    seen = set(); out = []
    vecs = list(range(1, 1 << n))
    # BFS by adding vectors
    frontier = [()]
    spans = {}
    def span(b):
        s = {0}
        for v in b:
            s |= {x ^ v for x in s}
        return frozenset(s)
    level = [frozenset({0})]
    allsp = set()
    while level:
        nxt = set()
        for S in level:
            for v in vecs:
                if v not in S:
                    T = frozenset(S | {x ^ v for x in S})
                    if T not in allsp:
                        allsp.add(T); nxt.add(T)
        level = list(nxt)
    for S in allsp:
        out.append(reduce_basis(sorted(S)))
    return out

def setparts(s):
    if not s:
        yield []
        return
    f = s[0]
    for P in setparts(s[1:]):
        for i in range(len(P)):
            yield P[:i] + [[f] + P[i]] + P[i + 1:]
        yield [[f]] + P

# ---------- FLS quantities ----------
def fls_quantities(A, W, N):
    """A: list of m lists of row bitmasks (length N); W: list of row bitmasks.
    Returns d, dict T(tuple basis)->b(T) over all nonzero T<=F2^{m-1}, B basis."""
    m = len(A)
    Nk = [kernel(Ai, N) for Ai in A]
    D = kernel(W, N)
    d = len(D)
    # variables: coefficients c_i over basis of N_i; constraint W x_i = W x_m for i<m
    dims = [len(b) for b in Nk]
    tot = sum(dims)
    off = [0]
    for x in dims:
        off.append(off[-1] + x)
    def xs_of(c):
        xs = []
        for i in range(m):
            x = 0
            for k in range(dims[i]):
                if (c >> (off[i] + k)) & 1:
                    x ^= Nk[i][k]
            xs.append(x)
        return xs
    # build constraint rows over tot coefficient bits: for each i<m and each W-row r: r.(x_i - x_m)=0
    cons = []
    for i in range(m - 1):
        for r in W:
            row = 0
            for k in range(dims[i]):
                if dot(r, Nk[i][k]):
                    row |= 1 << (off[i] + k)
            for k in range(dims[m - 1]):
                if dot(r, Nk[m - 1][k]):
                    row |= 1 << (off[m - 1] + k)
            cons.append(row)
    Q = kernel(cons, tot) if tot else []
    # y = (x_i + x_m)_{i<m} as bitmask of length (m-1)N, block i at bits [iN,(i+1)N)
    Y = []
    for c in Q:
        xs = xs_of(c)
        y = 0
        for i in range(m - 1):
            y |= (xs[i] ^ xs[m - 1]) << (i * N)
        Y.append(y)
    Y = reduce_basis(Y)
    def b_of(T):
        TD = []
        for t in T:
            for v in D:
                y = 0
                for i in range(m - 1):
                    if (t >> i) & 1:
                        y |= v << (i * N)
                TD.append(y)
        return intersect_dim(Y, TD)
    bvals = {}
    for T in all_subspaces(m - 1):
        bvals[tuple(sorted(T))] = (b_of(T), len(T))
    return d, bvals, Nk, D

def partition_T(P, m):
    vecs = []
    for blk in P:
        t = 0
        for i in blk:
            t |= 1 << i
        last = (t >> (m - 1)) & 1
        # (t_i - t_m)_{i<m}
        v = 0
        for i in range(m - 1):
            if ((t >> i) & 1) ^ last:
                v |= 1 << i
        vecs.append(v)
    return reduce_basis(vecs)

def same_space(U, V):
    return rank(U) == rank(V) == rank(U + V)

def cn_given(A, R, N, parts):
    """CN(X|J) for J = R U, entropies via ranks (U uniform on F2^N)."""
    rR = rank(R)
    allrows = [r for Ai in A for r in Ai]
    HXM = rank(allrows + R) - rR
    best = None
    for P in parts:
        s = -HXM
        for C in P:
            s += rank([r for i in C for r in A[i]] + R) - rR
        val = Fraction(s, len(P) - 1)
        if best is None or val < best:
            best = val
    return best

def beta_formula(A, W, N, P, D):
    """closed-form beta_P = (s_P + sum h_C)/(|P|-1)"""
    WN = []
    hsum = 0
    for C in P:
        NC = kernel([r for i in C for r in A[i]], N)
        hsum += intersect_dim(NC, D)
        WN.append(reduce_basis([apply(W, x) for x in NC]))
    # intersection of images in F2^{len W}
    S = WN[0]
    for V in WN[1:]:
        # compute intersection basis: kernel approach via dims only needed
        S = intersection_basis(S, V, len(W))
    return Fraction(len(reduce_basis(S)) + hsum, len(P) - 1)

def intersection_basis(U, V, n):
    U = reduce_basis(U); V = reduce_basis(V)
    # solve a.U = b.V : kernel of [U;V] stacked as map from coeffs
    k = len(U) + len(V)
    # columns: build rows over coefficient bits for each coordinate bit
    rows = []
    for bit in range(n):
        row = 0
        for j, u in enumerate(U):
            if (u >> bit) & 1:
                row |= 1 << j
        for j, v in enumerate(V):
            if (v >> bit) & 1:
                row |= 1 << (len(U) + j)
        rows.append(row)
    ker = kernel(rows, k)
    out = []
    for c in ker:
        x = 0
        for j, u in enumerate(U):
            if (c >> j) & 1:
                x ^= u
        out.append(x)
    return reduce_basis(out)

def subspaces_of_span(Wrows):
    """all subspaces (incl. zero) of span(Wrows) as lists of rows in F2^N"""
    Wb = reduce_basis(Wrows)
    r = len(Wb)
    out = [[]]
    if r == 0:
        return out
    for S in all_subspaces(r):
        rows = []
        for c in S:
            x = 0
            for j in range(r):
                if (c >> j) & 1:
                    x ^= Wb[j]
            rows.append(x)
        out.append(rows)
    return out

# ---------- (A) Theorem 1 random test ----------
def test_theorem1(ntrials, seed=2026):
    rnd = random.Random(seed)
    parts = [P for P in setparts([0, 1, 2]) if len(P) >= 2]
    checked = 0; bad = 0; nonzero = 0; strict_vs_noeve = 0
    while checked < ntrials:
        N = rnd.randint(2, 6)
        A = [[rnd.getrandbits(N) for _ in range(rnd.randint(1, N))] for _ in range(3)]
        if rank([r for Ai in A for r in Ai]) < N:
            continue
        W = [rnd.getrandbits(N) for _ in range(rnd.randint(0, N))]
        d, bvals, Nk, D = fls_quantities(A, W, N)
        lin = d - max(Fraction(b, k) for (b, k) in bvals.values())
        # partition bound via closed formula
        part = d - max(beta_formula(A, W, N, P, D) for P in parts) if W else None
        # min over all linear J = f(Z)
        ub = min(cn_given(A, R, N, parts) for R in subspaces_of_span(W))
        ok = (lin == ub) and (part is None or part == lin)
        checked += 1
        if lin > 0:
            nonzero += 1
        if lin < cn_given(A, [], N, parts):
            strict_vs_noeve += 1
        if not ok:
            bad += 1
            print("MISMATCH", N, A, W, lin, part, ub)
    print(f"(A) Theorem 1: {checked} random binary 3-terminal FLS; mismatches={bad}; "
          f"positive capacity in {nonzero}; Eve strictly reduces capacity in {strict_vs_noeve}")

# ---------- (B),(C) K4 ----------
E4 = list(itertools.combinations(range(4), 2))
def k4_source():
    N = 6
    A = []
    for i in range(4):
        A.append([1 << k for k, e in enumerate(E4) if i in e])
    return A, N

def ev(*es):
    return sum(1 << E4.index(e) for e in es)

def test_k4():
    A, N = k4_source()
    W = [ev((0, 1), (2, 3)), ev((0, 2), (1, 3)), ev((0, 3), (1, 2))]
    d, bvals, Nk, D = fls_quantities(A, W, N)
    parts = [P for P in setparts([0, 1, 2, 3]) if len(P) >= 2]
    ratios = sorted(((Fraction(b, k), T) for T, (b, k) in bvals.items()), reverse=True)
    best = ratios[0][0]
    argmax = [T for r, T in ratios if r == best]
    Tparts = {tuple(sorted(partition_T(P, 4))): P for P in parts}
    # map canonical: compare spans
    def is_partition(T):
        return any(same_space(list(T), list(Tp)) for Tp in Tparts)
    pr = max(Fraction(bvals[next(k for k in bvals if same_space(list(k), list(Tp)))][0], len(Tp))
             for Tp in Tparts)
    even = [0b011, 0b101]  # (t_i - t_3)_{i<3} of even-weight t in F2^4: t=(1,1,0,0)->(1,1,0); t=(1,0,1,0)->(1,0,1)
    print(f"(B) K4 matching-XOR: d={d}; #T={len(bvals)}; max b/dimT={best} at {len(argmax)} T; "
          f"argmax is partition? {[is_partition(T) for T in argmax]}; argmax == even-weight plane? "
          f"{[same_space(list(T), even) for T in argmax]}; best partition ratio={pr}; "
          f"linear rate={d-best}; partition bound={d-pr}")
    ub = min(cn_given(A, R, N, parts) for R in subspaces_of_span(W))
    print(f"    min over linear J=f(Z) of CN(X|J) = {ub}; CN(X) (no Eve) = {cn_given(A, [], N, parts)}")

def test_k4_exhaustive():
    A, N = k4_source()
    parts = [P for P in setparts([0, 1, 2, 3]) if len(P) >= 2]
    Tparts = [partition_T(P, 4) for P in parts]
    gaps = []; count = 0
    for Wsp in all_subspaces(6):
        count += 1
        d, bvals, Nk, D = fls_quantities(A, Wsp, N)
        lin = d - max(Fraction(b, k) for (b, k) in bvals.values())
        pr = max(Fraction(b, k) for T, (b, k) in bvals.items()
                 if any(same_space(list(T), Tp) for Tp in Tparts))
        if d - pr != lin:
            gaps.append((Wsp, lin, d - pr))
    print(f"(C) K4 exhaustive: {count} nonzero wiretapper row spaces; gaps={len(gaps)}; "
          f"(lin, partbound) values={sorted(set((g[1], g[2]) for g in gaps))}; "
          f"dims of W={sorted(set(len(g[0]) for g in gaps))}")

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    test_theorem1(n)
    test_k4()
    test_k4_exhaustive()
