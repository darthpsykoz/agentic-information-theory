"""Exact (rational) check that the interval of
attempts/extremal-self-dual-72-code/2026-12-12-codex-new-r1-h.md (Claim 2)
is attained by feasible points of the moment program it uses, so neither
endpoint can be improved from that information alone.

Moment program (all numbers exact):
  D-class cosets: counts d_a >= 0, a = a_9 in {0..73}
  L-class cosets: counts l_a >= 0, a = a_9 = #blocks through the 7-leader, a in {0..65}
  sum_a (a)_k d_a = D_k (k=0,1,2), sum_a (a)_k l_a = L_k (k=0,1,2),
  sum (a)_3 d_a + sum (a)_3 l_a = 560E,
  N7 = L_3 - 8 N8 >= 0, N6 = (D_4+L_4 - 28 N7 - 40 N8)/8 >= 0, 0 <= N8 <= 4E,
  N6 + 7 N7 + 28 N8 <= U6   (codex six-set bound),
  T4 = base + N6 + 7 N7 + 33 N8 = base + 7/2 L_3 + (D_4+L_4)/8.
"""
from fractions import Fraction as F
from math import comb as C
A = 249849; E = 2310*A
D0 = 2**35 - sum(C(72, j) for j in (1, 3, 5, 7)); L0 = C(72, 7)
L1 = A*C(16, 7); L2 = 8*E
D1 = C(72, 9) - L1; D2 = 56*A*C(16, 8) - L2
T3 = 560*E
base = 7569175455000
U6 = 11*28*E + 91*(A*(34496+28*2310) - 24*A*C(16, 6) + 156*C(72, 6))
def ff(a, k):
    r = 1
    for i in range(k): r *= (a-i)
    return r
def solve(M, r):
    n = len(M); Mx = [list(map(F, row))+[F(v)] for row, v in zip(M, r)]
    for c in range(n):
        p = next(k for k in range(c, n) if Mx[k][c] != 0); Mx[c], Mx[p] = Mx[p], Mx[c]
        for k in range(n):
            if k != c and Mx[k][c] != 0:
                f = Mx[k][c]/Mx[c][c]; Mx[k] = [x-f*y for x, y in zip(Mx[k], Mx[c])]
    return [Mx[i][n]/Mx[i][i] for i in range(n)]
W = lambda t: (256*t-715)**4
def check(Dsup, Lsup, N8, extra=None):
    nD, nL = len(Dsup), len(Lsup)
    M, r = [], []
    for k, Dk in ((0, D0), (1, D1), (2, D2)):
        M.append([ff(a, k) for a in Dsup] + [0]*nL); r.append(Dk)
    for k, Lk in ((0, L0), (1, L1), (2, L2)):
        M.append([0]*nD + [ff(a, k) for a in Lsup]); r.append(Lk)
    M.append([ff(a, 3) for a in Dsup] + [ff(a, 3) for a in Lsup]); r.append(T3)
    if extra:  # make N6+7N7+28N8 = U6 binding
        M.append([F(ff(a, 4), 8) for a in Dsup] + [F(ff(a, 4), 8) + F(7, 2)*ff(a, 3) for a in Lsup])
        r.append(U6 + 5*N8)
    x = solve(M, r)
    d, l = x[:nD], x[nD:]
    assert all(v >= 0 for v in x), x
    L3 = sum(ff(a, 3)*v for a, v in zip(Lsup, l))
    DL4 = sum(ff(a, 4)*v for a, v in zip(Dsup, d)) + sum(ff(a, 4)*v for a, v in zip(Lsup, l))
    N7 = L3 - 8*N8; N6 = (DL4 - 28*N7 - 40*N8)/8
    assert N7 >= 0 and N6 >= 0 and 0 <= N8 <= 4*E
    assert N6 + 7*N7 + 28*N8 <= U6
    T4 = base + N6 + 7*N7 + 33*N8
    # direct fourth moment of F over odd cosets must agree with the identity
    direct = (sum(C(72, j)*W(k) for j, k in ((1, 545), (3, 154), (5, 38)))
              + sum(W(a)*v for a, v in zip(Dsup, d)) + sum(W(a+7)*v for a, v in zip(Lsup, l)))/2**35 - A*A
    assert direct == T4
    return T4, [float(v) for v in d], [float(v) for v in l], float(N6/E), float(N7/E), float(N8/E)
lo = check([1, 2, 4, 5], [0, 2, 3], 0)
hi = check([1, 2, 3, 4], [1, 3, 7, 64], 4*E, extra=True)
print('min point T4 =', lo[0], lo)
print('max point T4 =', hi[0], hi)
assert lo[0] == 7629528979440 and hi[0] == 7861612716144
print('codex interval endpoints are attained by feasible (fractional) points: OK')
