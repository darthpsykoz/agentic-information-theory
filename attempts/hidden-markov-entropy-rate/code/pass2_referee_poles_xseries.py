"""Independent Pass-2 referee check of the cyclotomic pole proposition.
Method (different from the drafter's factored-cyclotomic Q(x) arithmetic):
 * every m_i^{(k)} = [t^k] m_i is computed as an integer power series in x (d_i = sum_r x^{ri});
 * c_k is multiplied by the a-priori denominator Den_k = prod_{i<=k/2} (1-x^i)^{k-2i+1};
   we CHECK that the product is a polynomial (series coefficients vanish beyond its degree),
   then reduce the fraction w.r.t. each cyclotomic Phi_n by exact integer division.
"""
import sys, numpy as np
from fractions import Fraction
from math import comb, factorial, lcm

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 24
X = int(sys.argv[2]) if len(sys.argv) > 2 else 900

def gbinom(a, r):  # generalized binomial, integer a
    num = 1
    for s in range(r):
        num *= (a - s)
    return num // factorial(r)

# T[i][j] = dict l -> integer coefficient of t^l (t = eta^2) in [u^{2j}] g_i
def kernel(i, j):
    out = {}
    for q in range(0, min(2*i, 2*j) + 1):
        r = 2*j - q
        deg_eta = 2*i - q + r
        if deg_eta % 2:  # odd powers of s*eta cancel in the average over s
            continue
        c = comb(2*i, q) * gbinom(1 - 2*i, r)
        out[deg_eta // 2] = out.get(deg_eta // 2, 0) + c
    return {l: c for l, c in out.items() if c}

zero = lambda: np.zeros(X, dtype=object)
m = {}  # m[(i,k)] -> x-series
one = zero(); one[0] = 1
m[(0, 0)] = one
def get(j, k):
    return m.get((j, k))
Tk = {}
for i in range(1, KMAX + 1):
    for j in range(0, KMAX + 1):
        Tk[(i, j)] = kernel(i, j)
# sanity: leading orders
for i in range(1, 9):
    for j in range(0, 9):
        T = Tk[(i, j)]
        lo = min(T)
        L = comb(2*i, 2*j) if j <= i else comb(2*j - 2, 2*i - 2)
        assert lo == abs(i - j) and T[lo] == L, (i, j, T)
assert all(Tk[(i, 0)] == {i: 1} for i in range(1, KMAX + 1))

for k in range(1, KMAX + 1):
    for i in range(1, KMAX + 1 - k + 1):
        if i + k > KMAX:
            continue
        S = zero(); nz = False
        for j in range(0, KMAX + 1):
            for l, c in Tk[(i, j)].items():
                if j == i and l == 0:
                    continue  # (T_ii - 1) has no t^0 term (asserted L_ii = 1)
                kk = k - l
                if kk < 0:
                    continue
                v = get(j, kk)
                if v is None:
                    continue
                S = S + c * v; nz = True
        if not nz:
            continue
        y = zero()
        for n_ in range(i, X):   # (1 - x^i) y = x^i S
            y[n_] = S[n_ - i] + y[n_ - i]
        m[(i, k)] = y

W = 1
for i in range(1, KMAX + 1):
    W = lcm(W, 2*i*(2*i - 1))

def polmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for a, ca in enumerate(p):
        if ca:
            for b, cb in enumerate(q):
                if cb:
                    r[a + b] += ca * cb
    return r
def trim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
def cyclo(n):
    # Phi_n via x^n - 1 = prod_{d|n} Phi_d
    p = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            p, rem = pdivmod(p, cyclo(d))
            assert not any(rem)
    return p
def pdivmod(p, d):  # d monic integer polynomial
    p = list(p); q = [0] * max(len(p) - len(d) + 1, 1)
    for s in range(len(p) - len(d), -1, -1):
        c = p[s + len(d) - 1]
        q[s] = c
        if c:
            for t_, cd in enumerate(d):
                p[s + t_] -= c * cd
    return trim(q), trim(p[:len(d) - 1])
def val(p, phi):
    e = 0
    while True:
        q, r = pdivmod(p, phi)
        if any(r): return e
        p = q; e += 1
def pmod(p, phi):
    return pdivmod(p, phi)[1]

kappa = {}
# kappa_{2n} = (2n)! [z^{2n}] log cosh z via tanh coefficients: tanh' = 1 - tanh^2
N = 2 * KMAX + 2
th = [Fraction(0)] * N; th[1] = Fraction(1)
for it in range(N):
    sq = [Fraction(0)] * N
    for a in range(N):
        if th[a]:
            for b in range(N - a):
                sq[a + b] += th[a] * th[b]
    new = [Fraction(0)] * N
    for e in range(1, N):
        new[e] = ((1 if e == 1 else 0) - sq[e - 1]) / e
    th = new
for n in range(1, KMAX // 2 + 1):
    kappa[n] = factorial(2*n - 1) * th[2*n - 1]
assert [kappa[n] for n in range(1, 5)] == [1, -2, 16, -272]

ok = True
Phi = {n: cyclo(n) for n in range(1, KMAX // 2 + 1)}
for k in range(2, KMAX + 1):
    cser = zero()
    for i in range(1, k + 1):
        v = get(i, k - i)
        if v is not None:
            cser = cser + (W // (2*i*(2*i - 1))) * v
    Den = [1]
    for i in range(1, k // 2 + 1):
        f = [1] + [0]*(i - 1) + [-1]
        for _ in range(k - 2*i + 1):
            Den = polmul(Den, f)
    prod = polmul(list(cser), Den)[:X]
    dd = len(Den) - 1
    tail_ok = all(c == 0 for c in prod[dd + 1:X])
    if not tail_ok:
        print("k", k, "Den_k is NOT a valid denominator (tail nonzero)"); ok = False; continue
    Num = trim(prod[:dd + 1])
    exps = {}
    for n in range(1, k // 2 + 1):
        mult_den = sum(k - 2*i + 1 for i in range(1, k // 2 + 1) if i % n == 0)
        exps[n] = mult_den - val(Num, Phi[n])
    # k < 2n: Phi_n absent (trivially, but report) ; k = 2n: exactly once + residue
    if k % 2 == 0:
        n = k // 2
        if exps[n] != 1:
            print("k", k, "exponent of Phi_n", exps[n]); ok = False
        # residue: (1-x^n) c = W^{-1} Num / Den' ; Den' = Den/(1-x^n)
        Denp, rem = pdivmod([-c for c in Den], [-1] + [0]*(n - 1) + [1])  # Den/(1-x^n) = -Den/(x^n-1)
        assert not any(rem)
        target = Fraction(1, 2*n*(2*n - 1)) * kappa[n] ** 2
        # check Num - W*target*Den' == 0 mod Phi_n ; target rational -> scale by its denominator
        tn, td = target.numerator, target.denominator
        lhs = [td * c for c in Num]
        rhs = [W * tn * c for c in Denp]
        diff = trim([ (lhs[i] if i < len(lhs) else 0) - (rhs[i] if i < len(rhs) else 0) for i in range(max(len(lhs), len(rhs)))])
        resid_ok = not any(pmod(diff, Phi[n]))
        if not resid_ok:
            print("k", k, "residue mismatch"); ok = False
        print(f"k={k:2d} n={n:2d}: Phi_n exponent {exps[n]}, residue w_n kappa^2 = {target} {'OK' if resid_ok else 'FAIL'}; exps={exps}")
    else:
        print(f"k={k:2d}: exps={exps}")
    pattern = all(exps[n] == k - 2*n + 1 for n in exps)
    if not pattern:
        print("   (pattern k-2n+1 fails)")
# closed forms c2,c3,c4 via x-series compare
def ser_of(numden, X0=60):
    pass
print("ALL OK" if ok else "FAILURES")
# closed forms: compare x-series of c_2,c_3,c_4 with the stated rational functions
def series_of_c(k):
    cser = zero()
    for i in range(1, k + 1):
        v = get(i, k - i)
        if v is not None:
            cser = cser + Fraction(1, 2*i*(2*i - 1)) * v
    return cser
def series_rat(num, den, n):  # num/den power series, den[0] != 0
    out = []
    num = list(num) + [0]*n
    for s in range(n):
        c = Fraction(num[s]) - sum(den[t] * out[s - t] for t in range(1, min(s, len(den) - 1) + 1))
        out.append(c / den[0])
    return out
P = lambda *a: list(a)
tests = {2: (P(0, Fraction(1, 2)), P(1, -1)),
         3: (P(0, 0, -1), polmul(P(1, -1), P(1, -1))),
         4: (polmul(P(0, 0, 1), P(Fraction(7,12), Fraction(34,12), Fraction(43,12))), polmul(polmul(polmul(P(1,-1),P(1,-1)),P(1,-1)),P(1,1)))}
for k, (nu, de) in tests.items():
    s = series_of_c(k)
    r = series_rat(nu, de, 80)
    print("c_%d closed form" % k, "OK" if all(Fraction(s[i]) == r[i] for i in range(80)) else "FAIL")
