"""Exact maximum sizes of binary codes correcting one burst of exactly b deletions (B_b(n)),
of at most b deletions (B_{<=b}(n)), and the largest perfect exact-b code, via 0/1 ILP (HiGHS).
Formulation: a set C is a code iff every burst-insertion ball I_s(y) (a clique of the confusion graph,
and every confusable pair lies in a common one) contains at most one codeword.
Every reported code is re-verified exactly by brute force (verify())."""
import sys, json, time, highspy, numpy as np
from itertools import product
def words(n): return [tuple((v>>(n-1-i))&1 for i in range(n)) for v in range(2**n)]
def toint(x):
    v=0
    for t in x: v=2*v+t
    return v
def ins_ball(y,s): return {y[:p]+c+y[p:] for p in range(len(y)+1) for c in product((0,1),repeat=s)}
def verify(C,n,b,atmost):
    for s in (range(1,b+1) if atmost else [b]):
        seen={}
        for v in C:
            x=tuple((v>>(n-1-i))&1 for i in range(n))
            for p in range(n-s+1):
                y=x[:p]+x[p+s:]
                if seen.setdefault(y,v)!=v: return False
    return True
def solve(n,b,mode,tl):
    N=2**n
    rows=[]
    for s in (range(1,b+1) if mode=='atmost' else [b]):
        if s>n: continue
        rows+= [sorted(toint(x) for x in ins_ball(y,s)) for y in words(n-s)]
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('time_limit',float(tl))
    h.setOptionValue('mip_rel_gap',0.0); h.setOptionValue('mip_abs_gap',0.0)
    h.addVars(N,np.zeros(N),np.ones(N))
    h.changeColsIntegrality(N,np.arange(N,dtype=np.int32),np.array([highspy.HighsVarType.kInteger]*N))
    h.changeColsCost(N,np.arange(N,dtype=np.int32),np.ones(N))
    h.changeObjectiveSense(highspy.ObjSense.kMaximize)
    lo=1.0 if mode=='perfect' else -highspy.kHighsInf
    for r in rows: h.addRow(lo,1.0,len(r),np.array(r,dtype=np.int32),np.ones(len(r)))
    t=time.time(); h.run(); dt=time.time()-t
    st=h.modelStatusToString(h.getModelStatus()); info=h.getInfo()
    C=[]
    if info.primal_solution_status==2:
        sol=h.getSolution().col_value; C=[i for i in range(N) if sol[i]>0.5]
        assert verify(C,n,b,mode=='atmost')
        if mode=='perfect':
            outs=set()
            for v in C:
                x=tuple((v>>(n-1-i))&1 for i in range(n)); outs|={x[:p]+x[p+b:] for p in range(n-b+1)}
            assert len(outs)==2**(n-b)
    ub=info.mip_dual_bound if st!='Optimal' else len(C)
    return dict(n=n,b=b,mode=mode,status=st,size=len(C),upper=float(np.floor(ub+1e-6)) if ub==ub else None,secs=round(dt,1),code=C)
if __name__=="__main__":
    out=sys.argv[1]; tl=float(sys.argv[2]); jobs=json.loads(sys.argv[3])
    for (b,n,mode) in jobs:
        r=solve(n,b,mode,tl)
        with open(out,'a') as f: f.write(json.dumps(r)+'\n')
        print(b,n,mode,r['status'],r['size'],r['upper'],r['secs'],flush=True)
