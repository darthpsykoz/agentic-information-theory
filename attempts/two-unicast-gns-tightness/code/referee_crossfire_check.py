"""Referee checks for the weighted crossfire family of
attempts/two-unicast-gns-tightness/2026-12-12-codex-new-r1-b.md.

Checks (exact rational arithmetic, fixed seeds):
 1. GNS region formula: brute force over all 2^15 edge subsets, min-cuts and min GNS cut
    vs  min(a,P), Y, min(a+Y,S).
 2. Slot identity  P-y+min(m,q-l)+min(l,r-m) = min(P,S-y,T-2y)  for all splits m+l=y.
 3. Explicit bit-level scheme (Claim 2) at integer parameters: every vertex of the claimed
    capacity polytope is achieved with zero error (exhaustive check over all messages when small,
    random messages otherwise).
 4. Success-set entropy inequality H(A,B)+H(B|A) <= H(U,V)+H(C,D) on random deterministic
    codes over small alphabets (uniform distribution on the joint-success set).
 5. Exponent achievability/converse at unit capacities, (x,y)=(1,2), n=2: brute-force
    upper bound check is infeasible; we check the converse inequality numerically on random codes
    and the achievability by the explicit reduced code.
Run:  python3 referee_crossfire_check.py
"""
import itertools, random, math
from fractions import Fraction as Fr
from collections import Counter, defaultdict

DIST = [('s1','h','a'), ('w','u','p'), ('s2','v','q'), ('z','t2','r'), ('k','j','d')]
AUX = [('h','w'),('h','z'),('h','k'),('s2','w'),('u','t1'),('u','z'),
       ('v','t1'),('v','k'),('j','t1'),('j','t2')]

def edges(par):
    L = max(par.values())
    E = [(u,v,par[c]) for (u,v,c) in DIST] + [(u,v,L) for (u,v) in AUX]
    return E

def reach(E, removed, src):
    adj = defaultdict(list)
    for i,(u,v,_) in enumerate(E):
        if i not in removed: adj[u].append(v)
    seen = {src}; st=[src]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return seen

def is_acyclic(E):
    nodes = {u for u,_,_ in E} | {v for _,v,_ in E}
    indeg = Counter(v for _,v,_ in E); q=[n for n in nodes if indeg[n]==0]; cnt=0
    adj=defaultdict(list)
    for u,v,_ in E: adj[u].append(v)
    while q:
        x=q.pop(); cnt+=1
        for y in adj[x]:
            indeg[y]-=1
            if indeg[y]==0: q.append(y)
    return cnt==len(nodes)

def brute(par):
    E = edges(par); m=len(E)
    best = {'c11':None,'c22':None,'gns':None}
    for mask in range(1<<m):
        R = {i for i in range(m) if mask>>i&1}
        cost = sum(E[i][2] for i in R)
        r1 = reach(E,R,'s1'); r2 = reach(E,R,'s2')
        n11 = 't1' not in r1; n22 = 't2' not in r2
        n21 = 't1' not in r2; n12 = 't2' not in r1
        for key,ok in (('c11',n11),('c22',n22),('gns',n11 and n22 and (n21 or n12))):
            if ok and (best[key] is None or cost<best[key]): best[key]=cost
    return best

def formula(par):
    a,p,q,r,d = (par[k] for k in 'apqrd')
    P=p+d; Y=min(p,r)+min(q,d); S=P+min(q,r); T=P+q+r
    return {'c11':min(a,P),'c22':Y,'gns':min(a+Y,S)}, (P,Y,S,T)

def check1(trials=60, seed=1):
    rng = random.Random(seed)
    assert is_acyclic(edges(dict(a=1,p=1,q=1,r=1,d=1)))
    bad=0
    for t in range(trials):
        par = {k:Fr(rng.randint(1,12),rng.randint(1,4)) for k in 'apqrd'}
        b = brute(par); f,_ = formula(par)
        if b!=f: bad+=1; print('MISMATCH',par,b,f)
    print(f'[1] GNS formula vs brute force: {trials} random rational instances, mismatches={bad}')
    b = brute(dict(a=1,p=1,q=1,r=1,d=1)); print('    unit capacities:', b)

def check2():
    bad=0; cnt=0
    for P_ in range(0,7):
      for p in range(0,7):
        d=P_  # reuse loop var
        for q in range(0,6):
          for r in range(0,6):
            Pp=p+d; Y=min(p,r)+min(q,d); S=Pp+min(q,r); T=Pp+q+r
            for m in range(0,min(p,r)+1):
              for l in range(0,min(q,d)+1):
                y=m+l; cnt+=1
                lhs = Pp-y+min(m,q-l)+min(l,r-m)
                if lhs!=min(Pp,S-y,T-2*y): bad+=1
    print(f'[2] slot identity: {cnt} integer cases, failures={bad}')

def scheme(par, x, y, m, A, B):
    """Bit-level implementation of the Claim-2 scheme at integer parameters, block length 1.
    A: list of x bits, B: list of y bits. Returns (decoded A at t1, decoded B at t2) and
    checks capacity usage."""
    a,p,q,r,d = (par[k] for k in 'apqrd')
    l = y-m
    assert 0<=m<=min(p,r) and 0<=l<=min(q,d) and x<=a
    B1, B2 = B[:m], B[m:]           # stream 1 via U->C, stream 2 via V->D
    o1 = min(m, q-l); o2 = min(l, r-m)
    direct = (p-m)+(d-l)
    assert x <= direct+o1+o2, 'rate not supported'
    Aq = list(A)
    # allocate A bits: first to op1, then op2, then direct
    n1 = min(o1, len(Aq)); A1 = Aq[:n1]; Aq=Aq[n1:]
    n2 = min(o2, len(Aq)); A2 = Aq[:n2]; Aq=Aq[n2:]
    nU = min(p-m, len(Aq)); AU = Aq[:nU]; Aq=Aq[nU:]
    nD = min(d-l, len(Aq)); AD = Aq[:nD]; Aq=Aq[nD:]
    assert not Aq
    F = list(A)                       # s1->h carries A (x<=a)
    # node w: sees F (via h) and B1 (via s2->w)
    U = [B1[i]^A1[i] if i<n1 else B1[i] for i in range(m)] + AU
    V = list(B2) + B1[:n1]            # s2->v
    # node k: sees F (all A) and V (stream 2)
    D = [B2[i]^A2[i] if i<n2 else B2[i] for i in range(l)] + AD
    # node z: sees F and U
    C = [U[i]^A1[i] if i<n1 else U[i] for i in range(m)] + A2
    assert len(F)<=a and len(U)<=p and len(V)<=q and len(C)<=r and len(D)<=d
    # t1 sees U, V, D
    VB2, VB1 = V[:l], V[l:]
    a1 = [U[i]^VB1[i] for i in range(n1)]
    a2 = [D[i]^VB2[i] for i in range(n2)]
    aU = U[m:]; aD = D[l:]
    Ahat = a1+a2+aU+aD
    # t2 sees C, D
    b1 = C[:m]; cA2 = C[m:]
    b2 = [D[i]^cA2[i] if i<n2 else D[i] for i in range(l)]
    Bhat = b1+b2
    return Ahat, Bhat

def polytope_vertices(par):
    a,p,q,r,d = (par[k] for k in 'apqrd')
    P=p+d; Y=min(p,r)+min(q,d); S=P+min(q,r); T=P+q+r
    pts=[]
    for y in range(0, Y+1):
        x = min(a,P,S-y,T-2*y)
        if x>=0: pts.append((x,y))
    return pts

def check3(seed=2):
    rng=random.Random(seed); tested=0
    for trial in range(300):
        par0={k:rng.randint(1,4) for k in 'apqrd'}
        # block length n=2 (capacities doubled): integer y now includes every half-integer
        # breakpoint of the original polytope, so all its vertices are tested
        par={k:2*v for k,v in par0.items()} if trial%2 else par0
        for (x,y) in polytope_vertices(par):
            a,p,q,r,d=(par[k] for k in 'apqrd')
            m=min(y,p,r)
            msgs = itertools.product([0,1],repeat=x+y) if x+y<=10 else (tuple(rng.randint(0,1) for _ in range(x+y)) for _ in range(300))
            for bits in msgs:
                A=list(bits[:x]); B=list(bits[x:])
                Ah,Bh=scheme(par,x,y,m,A,B)
                assert Ah==A and Bh==B, (par,x,y)
            tested+=1
    print(f'[3] explicit scheme: {tested} (instance, max-x-for-integer-y) points, all decoded with zero error')
    # also check every split m works
    par=dict(a=3,p=2,q=2,r=2,d=2)
    for y in range(0,5):
        for m in range(max(0,y-2),min(y,2)+1):
            x=min(3,4,6-y,8-2*y)
            for bits in itertools.product([0,1],repeat=x+y):
                Ah,Bh=scheme(par,x,y,m,list(bits[:x]),list(bits[x:]))
                assert Ah==list(bits[:x]) and Bh==list(bits[x:])
    print('    all splits m checked for (a,p,q,r,d)=(3,2,2,2,2)')

def H(counter):
    n=sum(counter.values())
    return -sum(c/n*math.log2(c/n) for c in counter.values() if c)

def check4(trials=3000, seed=3):
    """Random deterministic codes on the graph with small alphabets. Each node maps its inputs to
    each out-edge by a random function; decoders are MAP-free: decoder = arbitrary random map.
    To get non-trivial success sets we use decoders that pick the most common message among
    preimages. Check H(A,B)+H(B|A) <= H(U,V)+H(C,D) on the uniform law over the success set."""
    rng=random.Random(seed); worst=-1e9; nonempty=0
    for t in range(trials):
        MA=rng.choice([2,3,4]); MB=rng.choice([2,3,4]); K=rng.choice([2,3,4])
        f = {}
        def rf(name,*args):
            key=(name,)+args
            if key not in f: f[key]=rng.randrange(K)
            return f[key]
        recs=[]
        for A in range(MA):
            for B in range(MB):
                F=rf('F',A); V=rf('V',B)
                hw=rf('hw',F); hz=rf('hz',F); hk=rf('hk',F); sw=rf('sw',B)
                U=rf('U',hw,sw); ut1=rf('ut1',U); uz=rf('uz',U)
                vt1=rf('vt1',V); vk=rf('vk',V)
                D=rf('D',hk,vk); jt1=rf('jt1',D); jt2=rf('jt2',D)
                C=rf('C',hz,uz)
                recs.append((A,B,U,V,C,D,(ut1,vt1,jt1),(C,jt2)))
        # majority decoders
        d1=defaultdict(Counter); d2=defaultdict(Counter)
        for A,B,U,V,C,D,o1,o2 in recs: d1[o1][A]+=1; d2[o2][B]+=1
        succ=[rec for rec in recs if d1[rec[6]].most_common(1)[0][0]==rec[0] and d2[rec[7]].most_common(1)[0][0]==rec[1]]
        if not succ: continue
        nonempty+=1
        hAB=H(Counter((s[0],s[1]) for s in succ)); hA=H(Counter(s[0] for s in succ))
        hUV=H(Counter((s[2],s[3]) for s in succ)); hCD=H(Counter((s[4],s[5]) for s in succ))
        lhs=hAB+(hAB-hA); rhs=hUV+hCD
        worst=max(worst,lhs-rhs)
        # exponent-form bound with alphabet sizes: log(MA MB^2)+2 log b <= 2 log K + 2 log K
        b=len(succ)/(MA*MB)
        assert math.log2(MA*MB*MB)+2*math.log2(b) <= 4*math.log2(K)+1e-9
    print(f'[4] success-set inequality on {nonempty} random codes: max(LHS-RHS)={worst:.3e} (<=0 expected); alphabet-size form also held')

def check5():
    # unit capacities, block length n=2, (x,y)=(1,2) -> messages 2 bits A, 4 bits B; send (1,1.5)
    # i.e. 3 bits of B, guess the 4th as 0 -> success 1/2 = 2^{-n*delta}, delta=(1+4-4)/2=1/2
    par=dict(a=2,p=2,q=2,r=2,d=2)  # block length 2 => capacities x2
    ok=0; tot=0
    for bits in itertools.product([0,1],repeat=2+4):
        A=list(bits[:2]); B=list(bits[2:])
        Ah,Bh=scheme(par,2,3,min(3,2,2),A,B[:3])
        tot+=1; ok += (Ah==A and Bh+[0]==B)
    print(f'[5] unit crossfire, n=2, (x,y)=(1,2): reduced code success prob = {ok}/{tot} = {ok/tot} (2^(-n/2)=0.5)')

if __name__=='__main__':
    check2(); check3(); check4(); check5(); check1()
