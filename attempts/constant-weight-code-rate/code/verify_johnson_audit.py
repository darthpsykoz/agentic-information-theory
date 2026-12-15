"""Exact primal and dual certificates for the Johnson LP audit. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from math import comb as C, perm


def q(n, w, j, s):
    # Average the product of j signed differences on distinct pairs.
    total = sum((-1)**(j-i)*C(j, i)*perm(s, i)*perm(w-s, j-i)**2
                * perm(n-2*w+s, i) for i in range(j+1))
    return F(total, perm(w, j)*perm(n-w, j))


def coeff(n, w, r, i):
    # Coefficient of normalized q_i in binom(x,r), by inclusion eigenvalues.
    if i > r:
        return F(0)
    dim = C(n, i) - (C(n, i-1) if i else 0)
    return F(dim*C(w-i, r-i)*C(n-r-i, w-r), C(n, w))


def verify(n, w, k):
    assert n >= 2*w and 2 <= k <= w-2
    d, z = w-k+1, n-2*k
    c = C(w, k)
    H = F((d-2)**2, z-2)
    U = F((d-1)**2, z)
    r1 = F(C(w, k+1), c)
    r2 = F(C(w, k+2), c)
    f = U-r1
    A, G, V = [], [], []
    for h in range(k+1):
        X = h*(z+h+1)
        A.append(F((d+1)*X, d*d*k)*(1-F(X-z-2, (k-1)*(d+1)**2)))
        G.append(U*X/(z+X))
        V.append(H*(d-1)**2/(X+2*(z-1)))
    b = r2-H*r1+V[0]
    J = F(C(n, k), c)
    # Verify the three inequalities independently on each affine basis vector.
    # These signed distributions interpolate every LP vector by triangularity.
    rows = [[q(n, w, j, s) for s in range(k)] for j in (k+1, k+2)]
    for h in range(k+1):
        i = k-h
        masses = [F(0)]*k
        scale = c/coeff(n, w, k, i)
        for r in range(k-1, -1, -1):
            masses[r] = (scale*coeff(n, w, r, i)-C(w, r)
                         -sum(C(s, r)*masses[s] for s in range(r+1, k)))
        assert sum(masses)+1 == (J if h == k else 0)
        assert masses[k-2] == d*C(w, k-2)*(1-A[h])
        for j, row, value in zip((k+1, k+2), rows, (G[h]-f, r2-H*r1+V[h])):
            observed = 1+sum(a*qv for a, qv in zip(masses, row))
            assert observed*coeff(n, w, j, j) == c*value
    # Certify the upper bound by an active nonnegative linear combination.
    x = min(F(1), b/(V[0]-V[k]), 1/A[k] if A[k] > 1 else F(1))
    y = F(0)
    if x*G[k] < f:
        mode = 'combined'
        mult = A[1]/G[1]
        costs = [a-mult*g for a, g in zip(A, G)]
        assert costs[k] > 0 and costs[0] == costs[1] == 0 and min(costs[2:]) > 0
        x = (1-mult*f)/costs[k]
        y = (f-G[k]*x)/G[1]
    elif x == 1:
        mode = 'packing'
    elif x*A[k] == 1:
        mode = 'shortened'
        assert min(A[1:]) > 0
    else:
        mode = 'spectral'
        assert x*(V[0]-V[k]) == b and V[0] > max(V[1:])
    assert 0 < x <= 1 and 0 <= y <= 1-x
    # Construct via explicit binomial inversion. Test every transform directly.
    def mass(s):
        return C(w, s)*sum(
            (-1)**(r-s)*C(w-s, r-s)*
            (x*F(C(n-r, k-r), C(w-r, k-r))-1
             + (y*F(z+2, d*k) if r == k-1 else 0))
            for r in range(s, k))
    a = [mass(s) for s in range(k)]
    assert min(a) >= 0 and sum(a)+1 == J*x
    for j in range(1, w+1):
        B = 1+sum(m*q(n, w, j, s) for s, m in enumerate(a))
        assert B >= 0
        if j <= k:
            assert B*coeff(n, w, k, j) == c*{k-1: y, k: 1-x-y}.get(j, 0)
    return mode, x


def main():
    # The eventual formula need not hold at small w even when both
    # finite proxies (w-k)^2/n and k(w-k)/n are below 2.
    n, w, k = 324, 36, 12
    d = w-k+1
    x = F(d*d*(d+1), (n-k+1)*((d+1)**2-(n-k+2)))
    assert x == F(8125, 56653)
    s = k-3
    signed = C(w, s)*sum((-1)**(r-s)*C(w-s, r-s)*
                         (x*F(C(n-r, k-r), C(w-r, k-r))-1)
                         for r in range(s, k))
    assert signed == F(-1393320544000, 543)
    print("Finite obstruction", (n, w, k), signed)
    counts = Counter()
    for w in (36, 48, 60):
        for k in (w//3, w//2, 2*w//3):
            p = w+(w-k+1)**2
            for n in sorted({p-1, p, p+1, w*w, w*w//3, w*w//4, w*w//5}):
                if n <= w*w//4 and k == w//3:
                    continue
                mode, _ = verify(n, w, k)
                counts[mode] += 1
    for n, w, k in [(400, 40, 20), (600, 60, 30), (630, 60, 40)]:
        mode, x = verify(n, w, k)
        print((n, w, k), mode, x)
        counts[mode] += 1
    assert len(counts) == 4
    print(sum(counts.values()), 'exact LP certificates', dict(counts))


if __name__ == '__main__':
    main()
