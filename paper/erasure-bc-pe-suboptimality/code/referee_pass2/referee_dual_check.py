# Independent Pass-2 check: build Wang's Prop.3 constraints (8)-(11) as read from the author's
# manuscript, weight them with the paper's multipliers, and check that every variable coefficient
# of the weighted sum is >= 0 and the R coefficient is gamma, RHS = 1.  Exact Fractions.
from fractions import Fraction as F
from itertools import combinations, permutations
import random
def subsets(U):
    U=sorted(U); 
    for r in range(len(U)+1):
        for c in combinations(U,r): yield frozenset(c)
def make(K,P):
    Kset=frozenset(range(1,K+1))
    def pU(S): return sum(v for E,v in P.items() if E & frozenset(S))
    def f(S,B): S=frozenset(S);B=frozenset(B); return sum(v for E,v in P.items() if S<=E and not (E&B))
    C=frozenset({1,2,3,4})
    def pC(S): return sum(v for E,v in P.items() if E&C==frozenset(S))
    p=lambda *a: pU(a)
    D=p(2,3)+p(2,4); th=p(2,3)/D
    pc=p(1,2,3,4)
    g={}
    g[1]=(1+pC({2})*p(2,3,4)/(D*p(1,3,4))+pC({3})*(1-th)/p(1,2,4)+pC({4})*th/p(1,2,3))/pc
    g[2]=(1+p(2,3,4)/pc)/D; g[3]=th/p(3)+(1-th)/pc; g[4]=(1-th)/p(4)+th/pc
    for k in range(5,K+1): g[k]=1/pU(Kset)
    def nu4(k,S):  # S nonempty subset of C\{k}
        if k==3: return th/p(3)
        if k==4: return (1-th)/p(4)
        if k==2: return F(0) if {3,4}<=S else 1/D
        if k==1:
            if len(S)>=2: return F(0)
            i=next(iter(S)); return {2:p(2,3,4)/(D*p(1,3,4)),3:(1-th)/p(1,2,4),4:th/p(1,2,3)}[i]
    def mu4(T,k):
        if len(T)==1: return F(1)
        if k==3: return th
        if k==4: return 1-th
        if k==2:
            if {3,4}<=T: return F(0)
            if 3 in T: return 1-th
            if 4 in T: return th
            assert T==frozenset({1,2}); return 1-p(2,3,4)/D
        if k==1:
            if len(T)>=3: return F(0)
            return {2:p(2,3,4)/D,3:1-th,4:th}[next(iter(T-{1}))]
    def nu(k,S):
        if k not in C: return F(0)
        SC=S&C
        return nu4(k,SC) if SC else g[k]
    def mu(T,k):
        if k not in C: return F(1) if len(T)==1 else F(0)
        TC=T&C
        return F(1) if TC==frozenset({k}) else mu4(TC,k)
    # weighted sum
    coef={}; Rco={k:F(0) for k in Kset}; rhs=F(0)
    def add(v,c): coef[v]=coef.get(v,F(0))+c
    # (8) sum x <= 1 (relaxed), weight 1
    for T in subsets(Kset): add(('x',T),F(1))
    rhs+=1
    # (9) sum_{S: T\k ⊆ S ⊆ K\k} w_{k;S->T\k} - x_T <= 0
    for T in subsets(Kset):
        for k in T:
            m=mu(T,k); assert m>=0
            add(('x',T),-m)
            for S in subsets(Kset-{k}):
                if (T-{k})<=S: add(('w',k,S,T-{k}),m)
    # (10) R_k - p([K]) w_{k;0->0} <= 0
    for k in Kset:
        Rco[k]+=g[k]; add(('w',k,frozenset(),frozenset()),-g[k]*pU(Kset))
    # (11) sum_{S1,T1} f(S\T1, K\S) w_{k;S1->T1} - p(K\S) sum_{T1⊆S} w_{k;S->T1} <= 0
    for k in Kset:
        for S in subsets(Kset-{k}):
            if not S: continue
            n=nu(k,S); assert n>=0
            if n==0: continue
            for S1 in subsets(Kset-{k}):
                if S<=S1: continue
                for T1 in subsets(S1):
                    if T1<=S: add(('w',k,S1,T1), n*f(S-T1,Kset-S))
            for T1 in subsets(S): add(('w',k,S,T1), -n*pU(Kset-S))
    # all variables must appear (also those with zero coef)
    neg=[(v,c) for v,c in coef.items() if c<0]
    ok = (not neg) and all(Rco[k]==g[k] for k in Kset) and rhs==1
    return ok, neg, g
def indep(eps):
    K=len(eps); P={}
    for E in subsets(range(1,K+1)):
        v=F(1)
        for i in range(1,K+1): v*= (1-eps[i-1]) if i in E else eps[i-1]
        P[E]=v
    return P
def randlaw(K,rng,zero_frac=0.0):
    P={}
    for E in subsets(range(1,K+1)):
        P[E]=F(0) if rng.random()<zero_frac else F(rng.randint(1,30))
    tot=sum(P.values()); return {E:v/tot for E,v in P.items()}
rng=random.Random(20261214)
cnt=0; fails=0
tests=[]
for K in (4,5,6):
    for _ in range({4:60,5:25,6:6}[K]):
        tests.append(('indep',K,indep([F(rng.randint(1,99),100) for _ in range(K)])))
    for zf in (0.0,0.5,0.8):
        for _ in range({4:40,5:10,6:3}[K]):
            tests.append(('corr zf=%s'%zf,K,randlaw(K,rng,zf)))
# edge cases: receivers 1 or 2 never receive; only {3},{4} singletons
tests.append(('edge p1=0',4,{frozenset({3}):F(1,2),frozenset({4}):F(1,3),frozenset():F(1,6)}))
tests.append(('edge p2=0',4,{frozenset({1}):F(1,4),frozenset({3,4}):F(1,4),frozenset({3}):F(1,4),frozenset({4}):F(1,4)}))
tests.append(('edge p(2,3,4)=D',4,{frozenset({2}):F(1,3),frozenset({3}):F(1,3),frozenset({4}):F(1,3)}))
tests.append(('edge all in {1,3,4}',4,{frozenset({1,3,4}):F(1)}))
for name,K,P in tests:
    P={E:v for E,v in P.items()}
    def pU(S): return sum(v for E,v in P.items() if E & frozenset(S))
    if pU({3})==0 or pU({4})==0: continue
    ok,neg,g=make(K,P); cnt+=1
    if not ok: fails+=1; print('FAIL',name,K,neg[:3])
print('laws tested',cnt,'failures',fails)
# negative control: perturb gamma_1 upward -> must fail at some law
