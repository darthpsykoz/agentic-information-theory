import sympy as sp, itertools, time, sys
from sympy.polys.rings import ring
from sympy import ZZ
e1,e2,e3,e4=sp.symbols('e1 e2 e3 e4')
eps={1:e1,2:e2,3:e3,4:e4}
def p(*S): return 1-sp.Mul(*[eps[i] for i in S])
def ps(S): return p(*sorted(S))
# r explicitly (paper's normalisation), built from the difference equations by hand
r1=e2*(1-e1)*p(1,3); r2=e1*(1-e2)*p(2,3)
r3=(r2*(1/p(2)-1/p(2,3))+r1*(1/p(1,2)-1/p(1,2,3)))/(1/p(3)-1/p(1,2,3))
r4=(r3*(1/p(1,2,3)-1/p(1,2,3,4))+r2*(1/p(2)-1/p(2,4))+r1*(1/p(1,2)-1/p(1,2,4)))/(1/p(4)-1/p(1,2,3,4))
r={1:r1,2:r2,3:sp.cancel(r3),4:sp.cancel(r4)}
for k in (3,4):
    n,d=sp.fraction(r[k]); print('r%d denominator factors:'%k, sp.factor_list(d))
def a(pi): return sum(r[pi[j]]/ps(pi[:j+1]) for j in range(4))
piA=(2,1,3,4)
R,x1,x2,x3,x4,x5=ring('x1,x2,x3,x4,x5',ZZ)
s=x1+x2+x3+x4+x5
sub={e1:x1,e2:x1+x2,e3:x1+x2+x3,e4:x1+x2+x3+x4}
def to_ring_hom(poly):
    P=sp.Poly(sp.expand(poly),e1,e2,e3,e4)
    d=P.total_degree()
    E=[x1,x1+x2,x1+x2+x3,x1+x2+x3+x4]
    # precompute powers
    pw=[[R(1)] for _ in range(4)]; spw=[R(1)]
    out=R(0)
    for mon,c in P.terms():
        t=R(int(c))
        for i,m in enumerate(mon):
            while len(pw[i])<=m: pw[i].append(pw[i][-1]*E[i])
            t*=pw[i][m]
        k=d-sum(mon)
        while len(spw)<=k: spw.append(spw[-1]*s)
        out+=t*spw[k]
    return out
def signs(Q):
    cs=[c for c in Q.values()]
    return all(c>0 for c in cs), all(c<0 for c in cs), len(cs)
aA=a(piA)
res=[]
for pi in itertools.permutations((1,2,3,4)):
    t0=time.time()
    diff=sp.cancel(sp.together(aA-a(pi)))
    if diff==0: print(pi,'tight (identically zero)'); continue
    n,d=sp.fraction(diff)
    # denominator: factor; every factor must be a known positive atom
    c,fl=sp.factor_list(d)
    nh=to_ring_hom(n)
    pos,neg,nt=signs(nh)
    # sign of denominator factors on region: evaluate each factor's homogenized form sign pattern
    dsign=sp.sign(c)
    dok=True
    for f,m in fl:
        fh=to_ring_hom(f); fp,fn,_=signs(fh)
        if fp: s_=1
        elif fn: s_=-1
        else: dok=False; s_=0
        dsign*=s_**m
    nsign=1 if pos else (-1 if neg else 0)
    ok = dok and nsign*dsign==1
    print(pi,'numerator terms',nt,'num sign',nsign,'den sign',dsign,'den ok',dok,'=> a_piA.r - a_pi.r >= 0:',ok,'(%.1fs)'%(time.time()-t0),flush=True)
    res.append(ok)
print('ALL 20 OK' if len(res)==20 and all(res) else 'NOT ALL OK', len(res))
