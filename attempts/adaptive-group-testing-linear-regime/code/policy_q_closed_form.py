"""Closed form of policy Q's rate as a rational function of q = 1-p, and an exact sign analysis
of rate_Q - pairwise on (0, U), U = (3-sqrt5)/2, by Sturm sequences in exact rational arithmetic.

rate_Q(q) is a rational function of q.  Degree bound: in every row of the 8-state chain at most 5
items are involved, so with the row normaliser w_i(q) = P(constraints) (degree <= 5) every
transition probability and expected-resolved count is (polynomial of degree <= 5)/w_i.  By the
Markov chain tree theorem the unnormalised stationary weights times prod_i w_i are polynomials of
degree <= 5 + 7*5 = 40, so rate_Q = A/B with deg A, deg B <= 45.  The identity rate_Q = N/D
(deg N, deg D <= 5) is therefore equivalent to the vanishing of A*D - N*B, of degree <= 50, and
exact agreement at the 117 distinct rational points used below (where B != 0, the chain solve being
successful) proves it.  The sign of rate_Q - pairwise is then settled with exact Sturm sequences.
"""
import sys
from fractions import Fraction as F
import verify_policy as v


def solve(A, b):
    n = len(A)
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    for col in range(n):
        piv = next((i for i in range(col, n) if M[i][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        for i in range(n):
            if i != col and M[i][col] != 0:
                f = M[i][col] / M[col][col]
                M[i] = [a - f * c for a, c in zip(M[i], M[col])]
    return [M[i][n] / M[i][i] for i in range(n)]


def peval(c, x):
    r = F(0)
    for a in reversed(c):
        r = r * x + a
    return r


def reconstruct(f, dmax=48):
    pts = [F(k, 197) for k in range(100, 197)] + [F(k, 211) for k in range(110, 210, 5)]
    vals = {x: f(x) for x in pts}
    for d in range(1, dmax + 1):
        # N(q) - y D(q) = 0, deg N, deg D <= d, D(0) = 1: unknowns N_0..N_d, D_1..D_d
        use = pts[:2 * d + 1]
        A, b = [], []
        for x in use:
            y = vals[x]
            A.append([x ** i for i in range(d + 1)] + [-y * x ** i for i in range(1, d + 1)])
            b.append(y)
        sol = solve(A, b)
        if sol is None:
            continue
        N = trim(sol[:d + 1])
        D = trim([F(1)] + sol[d + 1:])
        if all(peval(D, x) != 0 and peval(N, x) / peval(D, x) == vals[x] for x in pts):
            return N, D, d
    raise RuntimeError("no reconstruction")


# --- polynomial helpers (coefficient lists, low degree first) ---
def trim(a):
    a = a[:]
    while a and a[-1] == 0:
        a.pop()
    return a


def pmul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return trim(r)


def psub(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def pdivmod(a, b):
    a, b = trim(a), trim(b)
    qd = [F(0)] * max(len(a) - len(b) + 1, 1)
    while len(a) >= len(b) and a:
        k = len(a) - len(b)
        c = a[-1] / b[-1]
        qd[k] = c
        a = psub(a, [F(0)] * k + [c * x for x in b])
    return trim(qd), a


def deriv(a):
    return trim([i * a[i] for i in range(1, len(a))])


def sturm_count(p, lo, hi):
    """Number of distinct real roots of p in (lo, hi] (lo, hi not roots)."""
    seq = [trim(p), deriv(p)]
    while seq[-1]:
        _, r = pdivmod(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-x for x in r])

    def var(x):
        s = [peval(c, x) for c in seq]
        s = [t for t in s if t != 0]
        return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))
    return var(lo) - var(hi)


if __name__ == '__main__':
    rate = lambda q: v.exact(1 - q)[0]
    N, D, d = reconstruct(rate)
    print("degree", d)
    print("numerator coeffs (q^0..):", [str(x) for x in N])
    print("denominator coeffs (q^0..):", [str(x) for x in D])
    # rate_Q - pair = (N(1+q) - (2-q^2) D) / (D (1+q))
    G = psub(pmul(N, [F(1), F(1)]), pmul([F(2), F(0), F(-1)], D))
    print("G = N(1+q)-(2-q^2)D coeffs:", [str(x) for x in G])
    # region q in (1-U, 1) = ((sqrt5-1)/2, 1); use rational lo slightly below (sqrt5-1)/2 = 0.6180339...
    lo, hi = F(618, 1000), F(1)
    print("Sturm: #roots of G in (0.618, 1]:", sturm_count(G, lo, hi))
    print("Sturm: #roots of D in (0.618, 1]:", sturm_count(D, lo, hi))
    # isolate the root
    a, b = F(7, 10), F(8, 10)
    print("roots of G in (0.7,0.8]:", sturm_count(G, a, b))
    for _ in range(60):
        m = (a + b) / 2
        if sturm_count(G, a, m) >= 1:
            b = m
        else:
            a = m
    print(f"root q_Q in [{float(a):.15f}, {float(b):.15f}]  ->  p_Q = {1-float(b):.12f}")
    for x in (F(7, 10), F(3, 4), F(76, 100), F(9, 10), F(99, 100)):
        print(f"  sign of G*D at q={x}: {'neg (Q better)' if peval(G, x) * peval(D, x) < 0 else 'pos'}")
