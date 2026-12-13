import numpy as np, scipy.sparse as sp, sys
from scipy.optimize import linprog
def C(x): return 0.5*np.log2(1+x)
A=np.array([[1,0,0,0],[1,0,0,1],[1,1,0,0],[1,1,0,1],
            [0,0,1,0],[0,1,1,0],[0,0,1,1],[0,1,1,1]],float)
def rvec(al,P1,P2,p1,p2):
    N1=1+al**2*p2; N2=1+al**2*p1
    return np.stack([C(p1/N1), C((p1+al**2*(P2-p2))/N1), C(P1/N1), C((P1+al**2*(P2-p2))/N1),
       C(p2/N2), C((p2+al**2*(P1-p1))/N2), C(P2/N2), C((P2+al**2*(P1-p1))/N2)],axis=-1)
def solve(al,P,Pgrid,fgrid):
    P1,P2,f1,f2=np.meshgrid(Pgrid,Pgrid,fgrid,fgrid,indexing='ij')
    P1=P1.ravel();P2=P2.ravel();p1=(f1.ravel()*P1);p2=(f2.ravel()*P2)
    R=rvec(al,P1,P2,p1,p2)  # G x 8
    G=len(P1)
    # vars: R(4), mu(G). maximize sum R
    c=np.concatenate([-np.ones(4),np.zeros(G)])
    Aub=sp.vstack([sp.hstack([sp.csr_matrix(A),-sp.csr_matrix(R.T)]),
                   sp.hstack([sp.csr_matrix((2,4)),sp.csr_matrix(np.stack([P1,P2]))])]).tocsr()
    bub=np.concatenate([np.zeros(8),[P,P]])
    Aeq=sp.hstack([sp.csr_matrix((1,4)),sp.csr_matrix(np.ones((1,G)))])
    res=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*(4+G),method='highs')
    mu=res.x[4:]; idx=np.where(mu>1e-6)[0]
    return -res.fun, [(mu[i],P1[i],P2[i],p1[i],p2[i]) for i in idx], res
if __name__=="__main__":
    al=float(sys.argv[1]); P=float(sys.argv[2]); Pmax=float(sys.argv[3]); n=int(sys.argv[4]); m=int(sys.argv[5])
    v,sup,res=solve(al,P,np.linspace(0,Pmax,n),np.linspace(0,1,m))
    print(al,P,"HK-TS grid sum",v,"TDMA",C(2*P),"TIN",2*C(P/(1+al**2*P)))
    for s in sup: print("  ",np.round(s,4))
    print(" duals ineq",np.round(res.ineqlin.marginals,5))
