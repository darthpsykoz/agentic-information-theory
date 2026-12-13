"""General stage-graph LP for scan-genie potential certificates (heuristic discretization).
stages: dict name -> list of moves. move = (kind, target) with kind in
 'G1','G2' (scan one piece of such component, go to target), 'K' (K1 piece), 'skip',
 'F' (fresh slice then end; target ignored), 'E' (end without fresh: value c z).
Start stage 'S0' must satisfy V_S0(0) <= c."""
import numpy as np, scipy.sparse as sp, math
from scipy.optimize import linprog
UG=np.concatenate([[0],np.geomspace(0.01,1,25)[:-1],np.linspace(1,4,16)[:-1],np.linspace(4,8.0,9)])
FG=np.concatenate([np.linspace(0.02,0.9,45),[0.93,0.96,0.98,0.99,1.0]])
ZG=np.concatenate([np.linspace(0,2,21)[:-1],np.linspace(2,8,13)[:-1],np.linspace(8,40,9)])
XS=np.concatenate([np.linspace(0.01,3,60),np.linspace(3.2,8,15)])
p1=lambda x:-math.expm1(-x)
p2=lambda x:(x*x/2-x**3/3+x**4/8) if x<1e-4 else 1-(1+x)*math.exp(-x)
def run(stages,ug=UG,fg=FG,zg=ZG,xs=XS):
    names=list(stages); S=len(names); sid={n:i for i,n in enumerate(names)}
    n=len(ug)-1; nz=len(zg)
    ic=0;i1=1;i2=i1+n+1;iV=i2+n+1;nv=iV+S*nz
    Vb=lambda s:iV+sid[s]*nz
    rows=[];cols=[];vals=[];rhs=[];r=[0];tags=[];cur=[None]
    def addrow(terms,b):
        for (j,v) in terms: rows.append(r[0]);cols.append(j);vals.append(v)
        rhs.append(b);r[0]+=1;tags.append(cur[0])
    def pt(base,u,coef):
        if u>=ug[-1]: return [(base+n,coef)]
        k=np.searchsorted(ug,u,side='right')-1; fr=(u-ug[k])/(ug[k+1]-ug[k])
        o=[(base+k,coef*(1-fr))]
        if fr>1e-12:o.append((base+k+1,coef*fr))
        return o
    def vt(s,z,coef):
        if z>=zg[-1]: return [(Vb(s)+nz-1,coef),(ic,coef*(z-zg[-1]))]
        k=np.searchsorted(zg,z,side='right')-1; fr=(z-zg[k])/(zg[k+1]-zg[k])
        o=[(Vb(s)+k,coef*(1-fr))]
        if fr>1e-12:o.append((Vb(s)+k+1,coef*fr))
        return o
    addrow([(i1,1),(ic,1)],1);addrow([(i1,-1),(ic,-1)],-1)
    for k in range(n+1): addrow([(i1+k,-1)],0);addrow([(i2+k,-1)],0)
    addrow([(Vb('S0'),1),(ic,-1)],0)
    for s in names:
        for kind,tgt in stages[s]:
            if kind=='skip':
                for iz in range(nz): addrow([(Vb(tgt)+iz,1),(Vb(s)+iz,-1)],0)
            elif kind=='E':
                for iz,z in enumerate(zg): addrow([(ic,z),(Vb(s)+iz,-1)],0)
            elif kind=='F':
                for iz,z in enumerate(zg): addrow([(ic,z),(Vb(s)+iz,-1)],0)
                for x in xs:
                    for iz,z in enumerate(zg):
                        cur[0]=('F',s,x,z)
                        addrow(pt(i2,x,p2(x))+[(ic,z*math.exp(-x))]+pt(i1,x,z*p1(x))+[(Vb(s)+iz,-1)],-x*math.exp(-x))
            elif kind=='K':
                for iz,z in enumerate(zg):
                    for sv in [0.05,0.1,0.2,0.5,1,2,5,10,30]:
                        cur[0]=('K',s,sv,z); addrow(vt(tgt,z+sv,1)+[(Vb(s)+iz,-(1+sv))],0)
            else:
                T=kind
                for u in ug[1:]:
                    for f in fg:
                        A=f*u;B=u-A
                        if B<1e-12:B=0.0;A=u
                        if T=='G1': pu=p1(u);q0=math.exp(-A)*p1(B)/pu;q1=A*math.exp(-A)/pu;q2=p2(A)/pu
                        else: pu=p2(u);q0=math.exp(-A)*p2(B)/pu;q1=A*math.exp(-A)*p1(B)/pu;q2=p2(A)/pu
                        for iz,z in enumerate(zg):
                            cur[0]=(T,s,u,f,z); t=[]
                            if T=='G1':
                                t+=pt(i1,B,q0*(1+z))+pt(i1,u,-q0*(1+z))+[(ic,-q1)]+pt(i1,u,-q1)
                                t+=pt(i2,A,q2)+pt(i1,u,-q2)+pt(i1,A,z*(1-q0))+pt(i1,u,-z*(1-q0)); const=q1
                            else:
                                k=1+z
                                t+=pt(i2,B,q0*k)+pt(i2,u,-q0*k)+[(ic,-q1*k)]
                                if B>0:t+=pt(i1,B,q1*k)
                                t+=pt(i2,u,-q1*k)+pt(i2,A,q2*k)+pt(i2,u,-q2*k); const=q1*k
                            if q0>1e-14: t+=vt(tgt,z+q1/q0,q0)
                            else: t+=[(ic,q1)]
                            t+=[(Vb(s)+iz,-1)]
                            addrow(t,-const)
    A=sp.csr_matrix((vals,(rows,cols)),shape=(r[0],nv)); cobj=np.zeros(nv);cobj[ic]=1
    res=linprog(cobj,A_ub=A,b_ub=np.array(rhs),bounds=[(None,None)]*nv,method='highs')
    res.tags=tags; res.layout=(ic,i1,i2,iV,n,nz,names)
    return res

if __name__=='__main__':
    cases={
     'full Count-2 genie (any mixing)':{'S0':[('G1','S0'),('G2','S0'),('K','S0'),('F',None)]},
     'pure splitting (one G alone, or fresh alone)':{'S0':[('G1','E'),('G2','E'),('F',None)],'E':[('E',None)]},
     'one G piece + fresh, no K1':{'S0':[('G1','S1'),('G2','S1'),('F',None)],'S1':[('F',None)]},
     'one G piece + K1 pieces, no fresh':{'S0':[('G1','S1'),('G2','S1'),('K','S0'),('F',None)],'S1':[('K','S1'),('E',None)]},
     'K1 + fresh; G only alone':{'S0':[('G1','E'),('G2','E'),('K','S2'),('F',None)],'S2':[('K','S2'),('F',None)],'E':[('E',None)]},
     'several G pieces, no fresh with them, no K1':{'S0':[('G1','S1'),('G2','S1'),('F',None)],'S1':[('G1','S1'),('G2','S1'),('E',None)]},
     'type order G2 < G1 < K1 < fresh':{'S0':[('G2','S0'),('skip','S1')],'S1':[('G1','S1'),('skip','S2')],'S2':[('K','S2'),('F',None)]},
    }
    for k,st in cases.items():
        res=run(st); print(f"{k:48s} status={res.status}  min c = {res.fun:.5f}",flush=True)
