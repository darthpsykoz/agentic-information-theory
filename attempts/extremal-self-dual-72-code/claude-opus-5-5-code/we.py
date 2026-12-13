from fractions import Fraction as F
from math import comb as C
N = 72
def mul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i+j] += a*b
    return r
def pw(p, k):
    r = [1]
    for _ in range(k): r = mul(r, p)
    return r
g8 = [0]*9; g8[0] = 1; g8[4] = 14; g8[8] = 1
# x^4 y^4 (x^4-y^4)^4 at x=1
g24 = mul([0,0,0,0,1], pw([1,0,0,0,-1], 4))
basis = []
for i in range(4):
    p = mul(pw(g8, 9-3*i), pw(g24, i)); p += [0]*(N+1-len(p)); basis.append(p)
# solve coefficients so A0=1, A4=A8=A12=0
M = [[F(basis[i][k]) for i in range(4)] for k in (0,4,8,12)]
rhs = [F(1),F(0),F(0),F(0)]
# gaussian elimination
n=4
Mx=[row+[r] for row,r in zip(M,rhs)]
for c in range(n):
    p=next(r for r in range(c,n) if Mx[r][c]!=0); Mx[c],Mx[p]=Mx[p],Mx[c]
    for r in range(n):
        if r!=c and Mx[r][c]!=0:
            f=Mx[r][c]/Mx[c][c]; Mx[r]=[a-f*b for a,b in zip(Mx[r],Mx[c])]
coef=[Mx[i][n]/Mx[i][i] for i in range(n)]
A=[sum(coef[i]*basis[i][k] for i in range(4)) for k in range(N+1)]
assert all(a.denominator==1 for a in A)
A=[int(a) for a in A]
print({k:A[k] for k in range(N+1) if A[k]})
print(sum(A)==2**36)
