"""Integer certificate for the three-particle obstruction. Run with Python 3.

Indices in tables are one-based. All errors are bounded in the attempt.
The weight file is a witness. Its method of discovery is immaterial.
"""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("run without -O")

M, R = 30, 128
L = 2*M + 1
S = 1 << 140
ERR = S // 10**23


def root(f):
    lo, hi = 0, 4*S
    assert f(Q(lo, S)) < 0 < f(Q(hi, S))
    while hi-lo > 1:
        k = (hi+lo)//2
        if f(Q(k, S)) < 0:
            lo = k
        else:
            hi = k
    return Q(lo, S)


def pair():
    t = root(lambda x: (x/4)**14 * (10*x+4)**4 - (4*x+10)**4)
    assert Q(348, 100) < t < Q(349, 100)
    a, d = (10*t+4)/21, (4*t+10)/21
    b = root(lambda x: x**5 - (t/(4*d))**2)
    assert Q(89, 100) < b < Q(90, 100)
    z = [0] + [int(S*b*x) for x in [t, a, d, 1]] + [S, S]
    w = [0, 3*z[1]-2*z[2], 0, 0, 5*z[4]-2*z[3]-2*S, 3*S-2*z[4], S]
    assert w[1] > 6*S and w[4] > 4*S//10 and w[5] > S
    return w, z


def ln_unit(x):
    # S*ln(x/S), S <= x <= 2*S
    y = S*(x-S)//(x+S)
    t = y
    ans = 0
    for k in range(1, 111, 2):
        ans += t//k
        t = t*y*y//(S*S)
    return 2*ans


LN2 = ln_unit(2*S)


@cache
def lg(x):
    e = x.bit_length()-S.bit_length()
    v = x >> e if e >= 0 else x << -e
    assert S <= v < 2*S
    return e*S + S*ln_unit(v)//LN2


def kernel(f, r):
    """Compute Kf on [1,r]^2, clipping a geometric wait far outside."""
    n = 2*r+100
    # g = A f
    g = [[0]*(n+1) for _ in range(n+1)]
    for i in range(1, n+1):
        g[i][n] = f(i, n)
        for j in range(n-1, 0, -1):
            g[i][j] = (f(i, j)+g[i][j+1])//2
    # u = M g
    u = [row.copy() for row in g]
    for i in range(n-1, 0, -1):
        u[i][1] = (g[i][1]+g[i+1][1])//2
        for j in range(2, n+1):
            u[i][j] = (g[i][j]+u[i+1][j-1])//2
    for j in range(r, 1, -1):
        u[1][j] = (u[1][j]+u[1][j-1])//2
    u[1][1] = (u[1][1]+g[1][1])//2
    for i in range(2, r+1):
        for j in range(1, r+1):
            u[i][j] = (u[i][j]+u[i-1][j])//2
    return u


def verify():
    w, z = pair()
    rows = [list(map(int, s.split())) for s in
            Path(__file__).with_name("triple_weights.txt").read_text().splitlines()]
    assert list(map(len, rows)) == [M]*5 + [5]*(M-5) + [2]
    assert all(0 <= a < 28*10**15 for row in rows for a in row)
    amp, rev = [a*S//10**15 for a in rows[-1]]
    assert max(amp, rev) < 5*S

    def weight(i, j):
        if i > M:
            return w[min(6, j)] + (amp*(-1)**(i+1) if j == 1 else 0)
        if j > M:
            return w[min(6, i)] + (rev*(-1)**(j+1) if i == 1 else 0)
        if min(i, j) > 5:
            return S
        return rows[i-1][j-1]*S//10**15

    rev_z = kernel(lambda i, j: weight(j, i), L)

    def output(i, j):
        if i > L:
            return z[min(5, j)]
        if j > M:
            t = z[min(5, i)]
            return t + ((rev_z[M][i]-t) >> (j-M))
        return rev_z[j][i]

    for i in range(1, L+2):
        for j in range(1, L+2):
            v = output(i, j)
            if max(i, j) <= L:
                assert abs(v-rev_z[j][i]) <= ERR
            assert 45*S//100+ERR < v < 28*S-ERR
            if i >= 5:
                assert abs(v-z[min(5, j)]) < 7*S//100-ERR
            if i >= 5 and j >= 4:
                assert weight(i, j) > 3*S//10
    assert output(7, 1)-z[1] > 7*S//1000+ERR

    a = kernel(lambda i, j: lg(output(i, j)), R)
    residual = 0
    for i in range(1, R+1):
        for j in range(1, R+1):
            v = a[i][j]-2*((S >> i)+(S >> j)+(S >> (i+j)))
            if j in (2, 3) and i >= 5:
                assert v > 7*S//100+ERR
            residual += (abs(v) if weight(i, j) else max(0, -v))+ERR
    units = (residual*10**16+S-1)//S
    print(f"{R*R} residual checks, sum <= {units} * 10^-16")
    assert units < 300
    print("Three-particle certificate passed")


if __name__ == "__main__":
    verify()
