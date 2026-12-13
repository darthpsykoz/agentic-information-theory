"""Independent cross-checks of Lemmas 1-3, Theorem 1 and the certified table (written separately
from certify_bounds.py and verify_embedding_lemma.py). Requires sympy, mpmath, numpy.
Run:  python3 independent_checks.py            (about 1-3 minutes)

(A) sympy: the Hansel-averaged weight (ordered (k-4)-tuples) equals (k-3)! d_a d_b e_{k-1}
    on the simplex, k = 4..8.
(B) sympy: exact cost identity of Step 2,
        (1/2) sum_{a,b} f_a f_b D_ab = (k-2)!/(2(k-1)) * sum_a f_a d_a^2 / E,
    with D_ab = g_ab + (v_a - v_b)^2/2, v_a^2 = (k-3)!(k-2)/(k-1) d_a^2/E, on the simplex, k = 4..7.
(C) sympy: the AM-GM identity of Step 3, n = 3..8, re-derived in polynomial form
        2(n-1) e_{n-1} e_{n-2} - n sum_a f_a d_a^2
          = sum over unordered triples {a,b,c} and ordered pairs (i,j) in the triple of
            P^2 y_i^2 y_j - 6 P^2 y_a y_b y_c      (y = 1/f, P = prod f),
    written as a polynomial in f (no division) and checked by expansion.
(D) Newton/Garding step: (m-1)/m d d^T - E*H is PSD (on all of R^k) at random positive f,
    checked with 40-digit mpmath eigenvalues, k = 4..10, including near-boundary f.
(E) Lemma 2 (weighted Hansel distance) on actual perfect k-hash codes (k = 4, 5): random codes pruned to (locally) minimal
    length; every pair must satisfy sum_{i: x_i != y_i} g_{x_i y_i}(f_i) >= (1-(k-2)/M)^(k-3) log2(M-k+2).
    Also the assembled embedding: mean ||V||^2 <= n FK/2 and ||V(x)-V(y)||^2 >= that RHS.
(F) Interval certification (mpmath.iv, 256 bits) of a two-sided bracket for rho_k, k = 4..13,
    using the sin(theta) form of the Kabatiansky-Levenshtein exponent:
        K = (1+S)/(2S) log2((1+S)/(2S)) - (1-S)/(2S) log2((1-S)/(2S)),  S = sqrt(1-s^2), s = 1 - r/FK.
(G) Exact Li-Shi C(6,3,2) separation probability by a different enumeration (counts of
    balanced simplex coordinates).
"""
import itertools, math, random
from fractions import Fraction as Fr
import sympy as sp
import numpy as np
import mpmath
from mpmath import iv

def esym(xs, r):
    if r == 0:
        return sp.Integer(1)
    return sp.Add(*[sp.Mul(*c) for c in itertools.combinations(xs, r)])

# ---------------- (A) ----------------
for k in range(4, 9):
    f = sp.symbols(f"x0:{k}", positive=True)
    simp = {f[-1]: 1 - sum(f[:-1])}
    E = esym(f, k - 1)
    for (a, b) in [(0, 1), (1, k - 1)]:
        rest = [c for c in range(k) if c not in (a, b)]
        g = sp.Integer(0)
        for T in itertools.permutations(rest, k - 4):
            g += sp.Mul(*[f[c] for c in T]) * (1 - f[a] - f[b] - sum((f[c] for c in T), sp.Integer(0)))
        hess = math.factorial(k - 3) * sp.diff(E, f[a], f[b])
        assert sp.expand((g - hess).subs(simp)) == 0, (k, a, b)
print("(A) Hansel-average weight == (k-3)! Hessian of e_{k-1} on simplex: OK for k=4..8")

# ---------------- (B) ----------------
for k in range(4, 8):
    f = sp.symbols(f"x0:{k}", positive=True)
    E = esym(f, k - 1)
    d = [sp.diff(E, f[a]) for a in range(k)]
    c = sp.Rational(math.factorial(k - 3) * (k - 2), k - 1)
    # sum_{a,b} f_a f_b (v_a - v_b)^2 / 2 = (sum f)(sum f v^2) - (sum f v)^2 ; v^2 = c d^2/E, v = sqrt(c/E) d
    S1 = sum(f)
    var = S1 * sum(f[a] * c * d[a] ** 2 / E for a in range(k)) - c / E * sum(f[a] * d[a] for a in range(k)) ** 2
    psi = sum(f[a] * f[b] * math.factorial(k - 3) * sp.diff(E, f[a], f[b]) for a in range(k) for b in range(k) if a != b)
    lhs = sp.Rational(1, 2) * (psi + var)
    rhs = sp.Rational(math.factorial(k - 2), 2 * (k - 1)) * sum(f[a] * d[a] ** 2 for a in range(k)) / E
    expr = sp.together((lhs - rhs).subs(f[-1], 1 - sum(f[:-1])))
    assert sp.expand(sp.numer(expr)) == 0, k
print("(B) Step-2 cost identity exact on simplex: OK for k=4..7")

# ---------------- (C) ----------------
for n in range(3, 9):
    f = sp.symbols(f"x0:{n}", positive=True)
    e1 = esym(f, n - 1); e2 = esym(f, n - 2)
    d = [sp.diff(e1, f[a]) for a in range(n)]
    lhs = sp.expand(2 * (n - 1) * e1 * e2 - n * sum(f[a] * d[a] ** 2 for a in range(n)))
    P = sp.Mul(*f)
    # P^2 y_i^2 y_j = P^2/(f_i^2 f_j) ; P^2 y_a y_b y_c = P^2/(f_a f_b f_c): polynomial since n >= 3
    rhs = sp.Integer(0)
    for tri in itertools.combinations(range(n), 3):
        for (i, j) in itertools.permutations(tri, 2):
            rhs += sp.cancel(P ** 2 / (f[i] ** 2 * f[j]))
        rhs -= 6 * sp.cancel(P ** 2 / (f[tri[0]] * f[tri[1]] * f[tri[2]]))
    assert sp.expand(lhs - rhs) == 0, n
print("(C) AM-GM identity (triple-sum form, hence >= 0 termwise) exact: OK for n=3..8")

# ---------------- (D) ----------------
mpmath.mp.dps = 40
def e_list(x, r):
    e = [mpmath.mpf(0)] * (r + 1); e[0] = mpmath.mpf(1)
    for xi in x:
        for j in range(r, 0, -1):
            e[j] += xi * e[j - 1]
    return e[r]
rng = random.Random(7)
worstD = mpmath.mpf(1)
for k in range(4, 11):
    m = k - 1
    for trial in range(60):
        if trial % 3 == 0:
            x = [mpmath.mpf(rng.random()) for _ in range(k)]
        elif trial % 3 == 1:   # near boundary: some tiny entries
            x = [mpmath.mpf(rng.random()) * (mpmath.mpf(10) ** -rng.randint(3, 8) if rng.random() < .4 else 1) for _ in range(k)]
        else:                  # one dominant entry
            x = [mpmath.mpf(rng.random()) * .02 for _ in range(k)]; x[0] = mpmath.mpf(1)
        s = sum(x); x = [xi / s for xi in x]
        E = e_list(x, m)
        d = [e_list(x[:a] + x[a + 1:], m - 1) for a in range(k)]
        H = mpmath.matrix(k, k)
        for a in range(k):
            for b in range(k):
                if a != b:
                    H[a, b] = e_list([x[c] for c in range(k) if c not in (a, b)], m - 2)
        M = mpmath.matrix(k, k)
        for a in range(k):
            for b in range(k):
                M[a, b] = mpmath.mpf(m - 1) / m * d[a] * d[b] - E * H[a, b]
        ev = mpmath.eigsy(M)[0]
        scale = max(abs(M[a, b]) for a in range(k) for b in range(k))
        worstD = min(worstD, min(ev) / scale)
print(f"(D) min eigenvalue of ((m-1)/m dd^T - E H)/max|entry| over 420 points, k=4..10: {mpmath.nstr(worstD, 5)} (>= -1e-30 means PSD)")
assert worstD > -mpmath.mpf(10) ** -30

# ---------------- (E) ----------------
def is_khash(code, k, cols):
    for S in itertools.combinations(range(len(code)), k):
        if not any(len({code[w][i] for w in S}) == k for i in cols):
            return False
    return True

def g_weight(fr, a, b, k):
    rest = [fr[c] for c in range(k) if c not in (a, b)]
    return math.factorial(k - 3) * float(sum(math.prod(t) for t in itertools.combinations(rest, k - 3)))

def embed(fr, k):
    """Explicit embedding of Lemma 3 for one coordinate (interior fr), via classical MDS."""
    m = k - 1
    x = np.array(fr, dtype=float)
    def e(v, r):
        out = np.zeros(r + 1); out[0] = 1
        for vi in v: out[1:] = out[1:] + vi * out[:-1]
        return out[r]
    E = e(x, m); d = np.array([e(np.delete(x, a), m - 1) for a in range(k)])
    G = np.array([[0 if a == b else math.factorial(k - 3) * e(np.delete(x, [a, b]), k - 3) for b in range(k)] for a in range(k)])
    v = math.sqrt(math.factorial(k - 3) * (m - 1) / m) * d / math.sqrt(E)
    D = G + 0.5 * (v[:, None] - v[None, :]) ** 2; np.fill_diagonal(D, 0)
    W = np.diag(x); one = np.ones(k)
    J = np.eye(k) - np.outer(one, x)            # center at f-weighted mean
    B = -0.5 * J @ D @ J.T
    w, U = np.linalg.eigh((B + B.T) / 2)
    assert w.min() > -1e-10 * max(1, abs(w).max())
    Y = U * np.sqrt(np.clip(w, 0, None))
    return Y, G

rs = random.Random(2026)
for k, M, n0, trials in [(4, 7, 40, 6), (4, 9, 60, 4), (5, 7, 120, 4), (5, 8, 160, 3)]:
    for t in range(trials):
        while True:
            code = [tuple(rs.randrange(k) for _ in range(n0)) for _ in range(M)]
            if len(set(code)) == M and is_khash(code, k, range(n0)):
                break
        cols = list(range(n0)); rs.shuffle(cols)
        keep = list(cols)
        for c in cols:   # greedy coordinate deletion -> locally minimal length
            trial = [i for i in keep if i != c]
            if is_khash(code, k, trial):
                keep = trial
        n = len(keep)
        rhs = (1 - (k - 2) / M) ** (k - 3) * math.log2(M - k + 2)
        FK = math.factorial(k) / k ** (k - 1)
        freqs = {i: [sum(1 for w in code if w[i] == a) / M for a in range(k)] for i in keep}
        # Lemma 2 check
        minratio = min(sum(g_weight(freqs[i], x[i], y[i], k) for i in keep if x[i] != y[i]) / rhs
                       for x, y in itertools.combinations(code, 2))
        assert minratio >= 1 - 1e-12, (k, M, minratio)
        # embedding check (perturb zero frequencies slightly; boundary handled by the limit argument in the paper)
        Vs = {w: [] for w in code}; cost = 0.0; ok = True
        for i in keep:
            fr = [max(p, 1e-9) for p in freqs[i]]; s = sum(fr); fr = [p / s for p in fr]
            Y, G = embed(fr, k)
            cost += sum(freqs[i][a] * float(Y[a] @ Y[a]) for a in range(k))
            for w in code:
                Vs[w].append(Y[w[i]])
        Vv = {w: np.concatenate(Vs[w]) for w in code}
        mind = min(float(np.sum((Vv[x] - Vv[y]) ** 2)) for x, y in itertools.combinations(code, 2))
        print(f"(E) k={k} M={M} pruned length n={n}: min_pair sum g / RHS = {minratio:.4f};"
              f" min ||V(x)-V(y)||^2 / RHS = {mind / rhs:.4f}; mean||V||^2/(n FK/2) = {cost / (n * FK / 2):.4f}")
        assert mind >= rhs * (1 - 1e-6) and cost <= n * FK / 2 * (1 + 1e-6)

# ---------------- (F) ----------------
iv.prec = 256
LN2 = iv.log(iv.mpf(2))
def ivq(q):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)
def KL_iv(s):
    S = iv.sqrt(1 - s * s)
    A = (1 + S) / (2 * S); B = (1 - S) / (2 * S)
    return (A * iv.log(A) - B * iv.log(B)) / LN2
def phi(k, r):   # (k-1) K(1 - r/FK) - r ; decreasing in r, root = rho_k
    FK = Fr(math.factorial(k), k ** (k - 1))
    return (k - 1) * KL_iv(ivq(1 - r / FK)) - ivq(r)
published = {5: ("DFCD Table 1, 0.16894 (rounded up)", Fr("0.16894")),
             6: ("DFCD Table 1, 0.08475", Fr("0.08475")),
             7: ("DFCD Table 1, 0.04090", Fr("0.04090")),
             8: ("DFCD Table 1, 0.01889", Fr("0.01889")),
             9: ("GR via DFCD Table 3, 8.4288e-3", Fr("0.0084288")),
             10: ("GR via DFCD Table 3, 3.6287e-3", Fr("0.0036287")),
             11: ("GR via DFCD Table 3, 1.53895e-3", Fr("0.00153895")),
             12: ("GR via DFCD Table 3, 6.44678e-4", Fr("0.000644678")),
             13: ("GR via DFCD Table 3, 2.672760e-4", Fr("0.0002672760"))}
for k in range(4, 14):
    FK = Fr(math.factorial(k), k ** (k - 1))
    # float root, then rational bracket of width ~1e-9 relative
    lo, hi = 0.0, float(FK) * (1 - 1e-15)
    for _ in range(200):
        mid = (lo + hi) / 2
        if float(phi(k, Fr(mid)).mid) > 0: lo = mid
        else: hi = mid
    rlo = Fr(lo) * (1 - Fr(1, 10 ** 8)); rhi = Fr(hi) * (1 + Fr(1, 10 ** 8))
    plo, phi_ = phi(k, rlo), phi(k, rhi)
    assert plo.a > 0 and phi_.b < 0, k
    msg = f"(F) k={k:2d}: rho_k in [{float(rlo):.10g}, {float(rhi):.10g}] (certified)"
    if k in published:
        name, val = published[k]
        msg += f"; vs {name}: {'BEATS' if rhi < val * (1 - Fr(1, 10**5)) or rhi < val else 'does NOT beat'}"
        if rhi < val:
            msg += f" by {float(val - rhi):.3g} ({float((val - rhi) / val) * 100:.3f}%)"
    print(msg)

# ---------------- (G) ----------------
pts = [(1, 0), (0, 1), (1, 1), (1, 2)]
us = [(a, b) for a in range(3) for b in range(3)]
# count 6-tuples of u by the number j of balanced simplex coordinates
cnt = [0] * 5
for tup in itertools.product(range(9), repeat=6):
    j = 0
    for (p0, p1) in pts:
        c = [0, 0, 0]
        for t in tup:
            c[(us[t][0] * p0 + us[t][1] * p1) % 3] += 1
        j += (c == [2, 2, 2])
    cnt[j] += 1
fail = sum(Fr(cnt[j], 9 ** 6) * Fr(7, 8) ** j for j in range(5))
psep = 1 - fail
print(f"(G) balanced-coordinate counts {cnt}; P(sep) = {psep} ; rate = {-math.log2(float(fail)) / 20:.10f}")
print("ALL REFEREE CHECKS PASSED")
