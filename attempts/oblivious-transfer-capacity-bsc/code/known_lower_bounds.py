#!/usr/bin/env python3
"""Floating-point illustration (NOT certified) of published BSC OT lower bounds versus
the position-label barrier h(2p)/2 of the attempt
attempts/oblivious-transfer-capacity-bsc/2026-12-13-claude-opus-5-5-label-barrier.md.
Columns: (6) Suda-Watanabe-Yamaguchi recursive BSEC bound (T=30 rounds);
(11) Suda-Watanabe polar bound for N=4,8,16 (computed by enumerating the noise of one block);
codex = Claim 1 of attempts/.../2026-12-12-codex-new-r1-b.md optimized over m with d<=1/4.
The margins to h(2p)/2 are large, so floating point suffices for this sanity check.
The (11) implementation reproduces the curves of Fig. 1 of arXiv:2501.11883v2."""
import math, itertools
def h(x):
    if x<=0 or x>=1: return 0.0
    return -x*math.log2(x)-(1-x)*math.log2(1-x)
def ent(ps):
    s=sum(ps); return -sum(q/s*math.log2(q/s) for q in ps if q>0)
def lb6(q,T=30):
    tot=0; pref=1; qq=q
    for t in range(1,T+1):
        pt=2*qq*(1-qq); qn=qq*qq/((1-qq)**2+qq*qq)
        tot+=pref*pt/2*(1-h(qn)); pref*= (1-2*pt)/2; qq=qn
    return tot
def polar_cols(s):
    F=[[1,0],[1,1]]; G=[[1]]
    for _ in range(s):
        G=[[G[i//2][j//2]*F[i%2][j%2] for j in range(2*len(G))] for i in range(2*len(G))]
    N=len(G); return [[G[i][t] for i in range(N)] for t in range(N)]
def lb11(q,s):
    N=2**s; cols=polar_cols(s)
    vecs=list(range(2**N))
    w=[bin(e).count('1') for e in vecs]
    prob=[q**k*(1-q)**(N-k) for k in w]
    masks=[sum(c[i]<<i for i in range(N)) for c in cols]
    par=lambda e,m: bin(e&m).count('1')&1
    alive=[True]*len(vecs)  # E in C_{t-1}
    tot=0; pref=1
    for t in range(N-1):
        m=masks[t]
        P_prev=sum(prob[e] for e in vecs if alive[e])
        er=[prob[e] for e in vecs if alive[e] and par(e,m)]
        ne=[prob[e] for e in vecs if alive[e] and not par(e,m)]
        pt=sum(er)/P_prev
        if pt>0.5: break
        tot+=pref*pt/N*(ent(er)-ent(ne)) if er else 0
        pref*=(1-2*pt)
        alive=[alive[e] and not par(e,masks[t]) for e in vecs]
    return tot
def codex(p):
    best=-1
    for m in range(1,100000):
        d=1-(1-p)**m
        if d>0.25: break
        best=max(best,h(p)-(h(d)+2*d)/(m*(1-2*d)))
    return best
QS=[0.0001,0.001,0.005,0.01,0.02,0.05,0.1,0.15,0.2,0.3]
for q in QS:
    r=[lb6(q),lb11(q,2),lb11(q,3),lb11(q,4),codex(q)]
    print(q, ' '.join(f"{x:.5f}" for x in r), f"| max={max(r):.5f} halfh2p={0.5*h(min(2*q,.5)):.5f} h={h(q):.5f}")
# threshold where the codex-new-r1-b Claim 1 bound becomes positive, and where it beats SW (11), N=16
lo,hi=1e-6,0.05
for _ in range(60):
    mid=(lo+hi)/2
    if codex(mid)>0: lo=mid
    else: hi=mid
print('codex Claim-1 bound positive for p <', round(lo,6))
lo,hi=1e-6,0.01
for _ in range(40):
    mid=(lo+hi)/2
    if codex(mid)>max(lb11(mid,4),lb11(mid,3)): lo=mid
    else: hi=mid
print('codex Claim-1 bound exceeds SW (11) with N=8,16 for p <', round(lo,6))
