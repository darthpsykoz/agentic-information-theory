# Independent exact recomputation of Table II, Corollary 2 and the K=5 remark.
from fractions import Fraction as F
from itertools import combinations, permutations
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
getcontext().prec=60
def subsets(U):
    U=sorted(U)
    for r in range(len(U)+1):
        for c in combinations(U,r): yield frozenset(c)
def indep(eps):
    K=len(eps);P={}
    for E in subsets(range(1,K+1)):
        v=F(1)
        for i in range(1,K+1): v*=(1-eps[i-1]) if i in E else eps[i-1]
        P[E]=v
    return P
def excl(q):
    P={frozenset({i+1}):v for i,v in enumerate(q)}; P[frozenset()]=1-sum(q); return P
def tools(P):
    pU=lambda S: sum(v for E,v in P.items() if E & frozenset(S))
    return pU
def a(pU,pi,R): return sum(R[pi[j]]/pU(pi[:j+1]) for j in range(len(pi)))
def solve(M,b):
    n=len(b); A=[row[:]+[b[i]] for i,row in enumerate(M)]
    for c in range(n):
        piv=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[piv]=A[piv],A[c]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]/A[c][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [A[i][n]/A[i][i] for i in range(n)]
crit=[(2,1,3,4),(3,1,2,4),(3,2,1,4),(4,2,1,3)]
def Rstar(pU):
    M=[[F(0)]*4 for _ in crit]
    for r,pi in enumerate(crit):
        for j in range(4): M[r][pi[j]-1]+=1/pU(pi[:j+1])
    x=solve(M,[F(1)]*4); return {k+1:x[k] for k in range(4)}
def gamma(P,K):
    pU=tools(P); C=frozenset({1,2,3,4})
    pC=lambda S: sum(v for E,v in P.items() if E&C==frozenset(S))
    p=lambda *s: pU(s)
    D=p(2,3)+p(2,4); th=p(2,3)/D; pc=p(1,2,3,4)
    g={1:(1+pC({2})*p(2,3,4)/(D*p(1,3,4))+pC({3})*(1-th)/p(1,2,4)+pC({4})*th/p(1,2,3))/pc,
       2:(1+p(2,3,4)/pc)/D,3:th/p(3)+(1-th)/pc,4:(1-th)/p(4)+th/pc}
    for k in range(5,K+1): g[k]=1/pU(range(1,K+1))
    return g
def rnd(x,places,mode):
    d=Decimal(x.numerator)/Decimal(x.denominator)  # 60 digits, then directed rounding
    q=Decimal(1).scaleb(-places)
    # guard: directed rounding of the 60-digit approximation is safe unless within 1e-50 of grid
    return d.quantize(q,rounding=mode)
rows=[('indep',[F(1,5),F(2,5),F(3,5),F(4,5)]),('indep',[F(1,5),F(2,5),F(2,5),F(2,5)]),
 ('indep',[F(17,20),F(9,10),F(93,100),F(97,100)]),('indep',[F(1,4),F(9,10),F(97,100),F(49,50)]),
 ('indep',[F(4,5),F(99,100),F(499,500),F(499,500)]),('indep',[F(23,25),F(197,200),F(989,1000),F(991,1000)]),
 ('indep',[F(99993049,10**8),F(99998668,10**8),F(99999141,10**8),F(99999142,10**8)]),
 ('excl',[F(16,23),F(3,23),F(2,23),F(2,23)])]
for kind,v in rows:
    P=indep(v) if kind=='indep' else excl(v); pU=tools(P)
    R=Rstar(pU); assert all(R[k]>0 for k in R)
    mx=max(a(pU,pi,R) for pi in permutations((1,2,3,4)))
    g=gamma(P,4); gr=sum(g[k]*R[k] for k in R)
    t=1/gr; dfc=1-t
    print(kind,[str(x) for x in v],'maxa=',mx==1,'t<=',rnd(t,7,ROUND_CEILING),'def>=',rnd(dfc*100,4,ROUND_FLOOR),'%')
# Corollary 2: Psi
def Psi(P,R):
    pU=tools(P); p=lambda *s: pU(s); pc=p(1,2,3,4); D=p(2,3)+p(2,4)
    q=lambda i,S: P[frozenset(S)]*R[i]/pc
    c3=(1-p(3)/pc)*R[3]; c4=(1-p(4)/pc)*R[4]
    b=q(2,{1})+q(2,{3})+q(2,{1,3})+q(2,{4})+q(2,{1,4})
    P1=p(2,3,4)/pc*q(1,{2})+p(2)/p(1,2,4)*q(1,{3})+p(2)*p(2,3,4)/(p(2,4)*pc)*q(1,{4})
    P2=p(2,3,4)/pc*q(1,{2})+p(2)*p(2,3,4)/(p(2,3)*pc)*q(1,{3})+p(2)/p(1,2,3)*q(1,{4})
    return sum(R.values())/pc+p(2,3)/(D*p(3))*c3+p(2,4)/(D*p(4))*c4+(b+max(P1,P2))/D
for v in ([F(1,4),F(9,10),F(97,100),F(49,50)],[F(1,2),F(19,20),F(49,50),F(99,100)],[F(4,5),F(99,100),F(499,500),F(499,500)],[F(1,5),F(2,5),F(3,5),F(4,5)]):
    P=indep(v); R=Rstar(tools(P)); s=Psi(P,R)
    print('Psi',[str(x) for x in v],rnd(s,10,ROUND_FLOOR),'1/Psi<=',rnd(1/s,6,ROUND_CEILING),'def>=',rnd((1-1/s)*100,4,ROUND_FLOOR))
# K=5 remark
v=[F(1,5),F(2,5),F(3,5),F(4,5),F(9,10)]; P=indep(v); pU=tools(P)
R4=Rstar(lambda S: pU(S))  # marginal p on C equals pU restricted
Rb={1:R4[1],2:R4[2],3:R4[3],4:R4[4],5:F(0)}
perms=list(permutations(range(1,6)))
print('Rbar in Cout:',max(a(pU,pi,Rb) for pi in perms)<=1)
# largest common rate c: max_pi a_pi.(1,..,1) -> c=1/that
c=1/max(a(pU,pi,{k:F(1) for k in range(1,6)}) for pi in perms)
d=F(1,10**4); R={k:(1-d)*Rb[k]+d*c for k in range(1,6)}
g=gamma(P,5); gr=sum(g[k]*R[k] for k in R); mx=max(a(pU,pi,R) for pi in perms)
print('K=5 def >=',rnd((1-mx/gr)*100,4,ROUND_FLOOR),'%  gamma.R=',rnd(gr,8,ROUND_FLOOR))
