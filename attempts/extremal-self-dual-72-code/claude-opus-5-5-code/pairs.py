from fractions import Fraction as F
from math import comb as C
A = {16:249849, 20:18106704, 24:462962955, 28:4397342400, 32:16602715899, 36:25756721120}
B = 249849
lam = [F(B*C(16,s), C(72,s)) for s in range(6)]
print('lambda_s', lam)
# block intersection numbers b_j for j=0..8 (pairs of distinct blocks)
def solve(M, r):
    n=len(M); Mx=[list(map(F,row))+[F(v)] for row,v in zip(M,r)]
    for c in range(n):
        p=next(k for k in range(c,n) if Mx[k][c]!=0); Mx[c],Mx[p]=Mx[p],Mx[c]
        for k in range(n):
            if k!=c and Mx[k][c]!=0:
                f=Mx[k][c]/Mx[c][c]; Mx[k]=[a-f*b for a,b in zip(Mx[k],Mx[c])]
    return [Mx[i][n]/Mx[i][i] for i in range(n)]
for w in (16,20,24,28,32):
    I = [i for i in range(0, min(16,w)+1, 2) if 16+w-2*i >= 16]
    if w == 16: I = I + [16]
    print('w', w, 'support', I)
    # moments
    rhs = [lam[s]*C(w,s) for s in range(6)]
    if len(I) == 6:
        print('  determined n_i:', dict(zip(I, solve([[C(i,s) for i in I] for s in range(6)], rhs))))
    # double counting average of r = n_{w/2}
    j = (32-w)//2

tot = B*2310**2 + A[20]*476**2
print('const part', tot)
for w, bj in ((24,123480),(28,84480),(32,5082)):
    S = B*bj; M = A[w]
    q, rem = divmod(S, M)
    # integer minimiser of sum r^2: rem values q+1, rest q
    lb = rem*(q+1)**2 + (M-rem)*q**2
    print(w, 'mean', F(S,M), float(F(S,M)), 'CS', float(F(S*S,M)), 'int', lb)
    tot += lb
print('pair-side lower bound', tot)
print('codex interval', 7629528979440, 7861612716144)

from itertools import combinations
def lp_range(w, target):
    I = [i for i in range(0, min(16,w)+1, 2) if 16+w-2*i >= 16]
    rhs = [lam[s]*C(w,s) for s in range(6)]
    vals=[]
    for basis in combinations(range(len(I)),6):
        Mt=[[C(I[k],s) for k in basis] for s in range(6)]
        try: sol=solve(Mt,rhs)
        except StopIteration: continue
        if all(v>=0 for v in sol):
            full=[F(0)]*len(I)
            for k,v in zip(basis,sol): full[k]=v
            vals.append(full[I.index(target)])
    return min(vals), max(vals)
for w in (24,28,32):
    lo,hi=lp_range(w,w//2); print('w',w,'n_{w/2} range',lo,hi,float(lo),float(hi))
