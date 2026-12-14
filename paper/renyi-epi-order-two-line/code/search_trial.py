"""Floating-point search for a trial density (NOT a certificate).

This mpmath Newton search only PROPOSES an even polynomial p of degree 2n
with p(1) = 0 whose Euler-Lagrange residual is small.  Its output is then
certified independently by certify_trial.py and certify_scale_localization.py
(run with --trial FILE).  trial_degree42.txt was produced with n = 21.

Method.  For p = sum_{i=0}^{n} c_i t^{2i} on [-1,1] (c_0 = 1), the triple
autoconvolution on [-1,1] is evaluated through truncated powers:
p 1_[-1,1] = sum_k a_k (t+1)_+^k/k! - sum_k b_k (t-1)_+^k/k!, a_k = p^(k)(-1),
b_k = p^(k)(1), and (t-x)_+^i/i! * (t-y)_+^j/j! = (t-x-y)_+^{i+j+1}/(i+j+1)!.
The residual R(t) = T_v(rt) - J(1+v(rt))/2 is driven to zero at n-1
Chebyshev points in t^2, together with p(1) = 0, by Newton's method with a
finite-difference Jacobian.  The starting point is a lower-degree profile.

Run:  python3 -I search_trial.py N     (writes trial_degree<2N>.txt; 5-60 s)
"""
import sys
from math import comb, factorial

import mpmath
from mpmath import mpf

mpmath.mp.dps = 90
DEN = 60


def jets(c, x):
    """Derivatives p^(k)(x), k = 0..2n, for p = sum c_i t^(2i)."""
    deg = 2 * (len(c) - 1)
    poly = [mpf(0)] * (deg + 1)
    for i, ci in enumerate(c):
        poly[2 * i] = ci
    out = []
    for k in range(deg + 1):
        out.append(sum(poly[j] * mpf(factorial(j)) / factorial(j - k) * x ** (j - k)
                       for j in range(k, deg + 1)))
    return out


def conv(a, b):
    out = [mpf(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def setup(c):
    a = jets(c, mpf(-1))
    b = jets(c, mpf(1))
    # P3 on [-1,1]: knots -3 (aaa) and -1 (aab, multiplicity 3, sign -)
    aaa = conv(conv(a, a), a)
    aab = conv(conv(a, a), b)
    return a, b, aaa, aab


def P3_at(S, t):
    a, b, aaa, aab = S
    s = mpf(0)
    y = t + 3
    for N, cN in enumerate(aaa):
        s += cN * y ** (N + 2) / factorial(N + 2)
    y = t + 1
    if y > 0:
        for N, cN in enumerate(aab):
            s -= 3 * cN * y ** (N + 2) / factorial(N + 2)
    return s


def pval(c, t):
    return sum(ci * t ** (2 * i) for i, ci in enumerate(c))


GL = None


def quantities(c):
    global GL
    n = len(c) - 1
    m = 2 * sum(ci / (2 * i + 1) for i, ci in enumerate(c))
    I2 = mpf(0)
    for i, ci in enumerate(c):
        for j, cj in enumerate(c):
            I2 += 2 * ci * cj / (2 * i + 2 * j + 1)
    S = setup(c)
    # int_{-1}^{1} p P3 with Gauss-Legendre on [-1,1] split at t = -1 only
    # (P3 is a single polynomial on [-1,1]); degree 8n+2 -> 4n+2 nodes
    if GL is None or len(GL[0]) != 4 * n + 4:
        X, W = mpmath.gauss_quadrature(4 * n + 4, "legendre")
        GL = ([X[i] for i in range(X.rows)], [W[i] for i in range(W.rows)])
    X, W = GL
    pP3 = sum(w0 * pval(c, x0) * P3_at(S, x0) for x0, w0 in zip(X, W))
    J = pP3 / (m * m * I2)
    r = I2 / (m * m)
    return m, I2, r, J, S


def residual(c, t, Q=None):
    m, I2, r, J, S = Q if Q else quantities(c)
    return P3_at(S, t) / (m ** 3 * r) - J / 2 - J * pval(c, t) / (2 * m * r)


def F(free, n, pts):
    c = [mpf(1)] + list(free)
    Q = quantities(c)
    eqs = [residual(c, t, Q) for t in pts]
    eqs.append(pval(c, mpf(1)))
    return eqs, Q


def main(n):
    # start: a degree-26 profile found by the same method at lower degree
    base = [10**24, -1413466268442299147016398, 504474341208190397271366,
            -102272195835815280977123, 12200581704897906495865,
            -991583432664012847078, 57561167336429452617, -2520012789509456088,
            85941079556764057, -2349586388864954, 52617692712870,
            -982982736028, 15550185589, -210984695]
    c0 = [mpf(x) / mpf(10) ** 24 for x in base] + [mpf(0)] * max(0, n + 1 - len(base))
    c0 = c0[:n + 1]
    free = c0[1:]
    # collocation points: Chebyshev points in u = t^2 on [0,1]
    pts = [mpmath.sqrt((1 - mpmath.cos(mpmath.pi * (k + mpf(1) / 2) / (n - 1))) / 2)
           for k in range(n - 1)]
    for it in range(12):
        f0, Q = F(free, n, pts)
        nrm = max(abs(x) for x in f0)
        grid = [mpf(k) / 400 for k in range(401)]
        c = [mpf(1)] + list(free)
        sup = max(abs(residual(c, t, Q)) for t in grid)
        print(f"iter {it}: max|eq| = {mpmath.nstr(nrm, 5)}  sup|R| ~ {mpmath.nstr(sup, 5)}  J = {mpmath.nstr(Q[3], 50)}", flush=True)
        if nrm < mpf(10) ** (-70):
            break
        h = mpf(10) ** (-40)
        cols = []
        for k in range(n):
            fr = list(free)
            fr[k] += h
            f1, _ = F(fr, n, pts)
            cols.append([(y - x) / h for x, y in zip(f0, f1)])
        Jm = mpmath.matrix(n, n)
        for i in range(n):
            for k in range(n):
                Jm[i, k] = cols[k][i]
        step = mpmath.lu_solve(Jm, mpmath.matrix(f0))
        free = [free[k] - step[k] for k in range(n)]
    # round to rationals with denominator 10^DEN and write
    with open(f"trial_degree{2 * n}.txt", "w") as fh:
        fh.write(f"# even coefficients c_i of t^(2i), as integers over 10^{DEN}\n")
        ints = [10 ** DEN] + [int(mpmath.nint(x * mpf(10) ** DEN)) for x in free]
        # enforce p(1) = 0 exactly by adjusting the top coefficient
        ints[-1] -= sum(ints)
        for v in ints:
            fh.write(f"{v}\n")
    print("wrote", f"trial_degree{2 * n}.txt")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 18)
