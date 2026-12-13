from fractions import Fraction as F
from math import comb as C
N = 72
def K(j, w):
    return sum((-1)**i*C(w, i)*C(N-w, j-i) for i in range(j+1))
Ws = [16, 20, 24, 28, 32]
def solve(M, r):
    n=len(M); Mx=[list(map(F,row))+[F(v)] for row,v in zip(M,r)]
    for c in range(n):
        p=next(k for k in range(c,n) if Mx[k][c]!=0); Mx[c],Mx[p]=Mx[p],Mx[c]
        for k in range(n):
            if k!=c and Mx[k][c]!=0:
                f=Mx[k][c]/Mx[c][c]; Mx[k]=[a-f*b for a,b in zip(Mx[k],Mx[c])]
    return [Mx[i][n]/Mx[i][i] for i in range(n)]
def dist(low):
    """low = (a1,a3,a5,a7,a9); returns S_w and full odd distribution a_j."""
    rhs = [F(2**35*low[i]) - K(j, 0) for i, j in enumerate((1,3,5,7,9))]
    S = solve([[K(j, w) for w in Ws] for j in (1,3,5,7,9)], rhs)
    a = {j: (K(j,0) + sum(s*K(j,w) for s,w in zip(S,Ws)))/2**35 for j in range(1,72,2)}
    return S, a
if __name__ == '__main__':
    for name, base in (('D', (0,0,0,0)), ('L', (0,0,0,1))):
        feas = []
        for x in range(0, 200):
            S, a = dist(base+(x,))
            if all(v >= 0 for v in a.values()) and all(v.denominator == 1 for v in a.values()):
                feas.append(x)
        print(name, 'feasible a9:', feas)
    for low in ((1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)):
        S,a=dist(low); print(low, all(v>=0 and v.denominator==1 for v in a.values()), S[0])
    S, a = dist((0,0,0,0,0)); print('a9=0 D:', {j:int(v) for j,v in a.items() if v}, 'S16', S[0])
