"""Independent referee end-to-end test of Theorem 1 (d2=1) and Theorem 2 (rank-one).
1) random instance; 2) KKT point of Gaussian program via DCA; 3) KKT multipliers via SDP;
4) certificate built exactly as in the paper (Lemma 6 -> Y, Lemma 3 -> K,G, or Thm 2 explicit G);
5) checks (cert) in original coordinates; 6) evaluates the Wang-Chen program Psi_Z with that Z
   by an independent conic solve and compares with f(B)."""
import numpy as np, cvxpy as cp, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
SOLV='CLARABEL'
def sym(X): return (X+X.T)/2
def msqrt(X):
    w,V=np.linalg.eigh(sym(X)); return (V*np.sqrt(np.clip(w,0,None)))@V.T
def bd(X,d1):
    Y=np.zeros_like(X); Y[:d1,:d1]=X[:d1,:d1]; Y[d1:,d1:]=X[d1:,d1:]; return Y
def mineig(X): return np.linalg.eigvalsh(sym(X)).min()

def phi(S,d1,D,k):
    S11,S12,S21,S22=S[:d1,:d1],S[:d1,d1:],S[d1:,:d1],S[d1:,d1:]
    if k==1:
        Si=np.linalg.inv(S11); return S22-S21@Si@(S11-D)@Si@S12
    Si=np.linalg.inv(S22); return S11-S12@Si@(S22-D)@Si@S21
def regime(S,d1,D1,D2):
    a=phi(S,d1,D1,1)-D2; b=phi(S,d1,D2,2)-D1
    if mineig(a)>=0 and mineig(b)>=0: return 'D0'
    if np.linalg.eigvalsh(sym(a)).max()<=0: return 'D1'
    if np.linalg.eigvalsh(sym(b)).max()<=0: return 'D2'
    return 'D3'

def dca(S,d1,D1,D2,iters=300):
    n=S.shape[0]; d2=n-d1; A=sym(np.linalg.inv(S))
    B1=cp.Variable((d1,d1),PSD=True); B2=cp.Variable((d2,d2),PSD=True)
    Wp=cp.Parameter((n,n),symmetric=True)
    Bm=cp.bmat([[B1,np.zeros((d1,d2))],[np.zeros((d2,d1)),B2]])
    J1=np.vstack([np.eye(d1),np.zeros((d2,d1))]); J2=np.vstack([np.zeros((d1,d2)),np.eye(d2)])
    cons=[cp.bmat([[A+Bm,J1],[J1.T,D1]])>>0, cp.bmat([[A+Bm,J2],[J2.T,D2]])>>0]
    prob=cp.Problem(cp.Minimize(cp.trace(Wp@Bm)),cons)
    lam=10.0*(1+rng.random()); B=lam*np.eye(n)
    # random start: random block-diag PSD large
    G1=rng.standard_normal((d1,d1)); G2=rng.standard_normal((d2,d2))
    B[:d1,:d1]=lam*np.eye(d1)+G1@G1.T; B[d1:,d1:]=lam*np.eye(d2)+G2@G2.T
    fold=np.inf
    for it in range(iters):
        E=np.linalg.inv(A+B); Wp.value=sym(E)
        prob.solve(solver=SOLV)
        B=np.zeros((n,n)); B[:d1,:d1]=sym(B1.value); B[d1:,d1:]=sym(B2.value)
        f=np.linalg.slogdet(np.eye(n)+msqrt(S)@B@msqrt(S))[1]
        if fold-f<1e-12: break
        fold=f
    return B,f

def kkt_mult(E,B,D1,D2,d1):
    n=E.shape[0]; d2=n-d1
    L1=cp.Variable((d1,d1),PSD=True); L2=cp.Variable((d2,d2),PSD=True)
    M1=cp.Variable((d1,d1),PSD=True); M2=cp.Variable((d2,d2),PSD=True)
    L=cp.bmat([[L1,np.zeros((d1,d2))],[np.zeros((d2,d1)),L2]])
    ELE=E@L@E
    cons=[ELE[:d1,:d1]+M1==E[:d1,:d1], ELE[d1:,d1:]+M2==E[d1:,d1:]]
    obj=cp.trace(L1@(D1-E[:d1,:d1]))+cp.trace(L2@(D2-E[d1:,d1:]))+cp.trace(M1@B[:d1,:d1])+cp.trace(M2@B[d1:,d1:])
    p=cp.Problem(cp.Minimize(obj),cons); p.solve(solver=SOLV)
    L=np.zeros((n,n)); L[:d1,:d1]=sym(L1.value); L[d1:,d1:]=sym(L2.value)
    M=np.zeros((n,n)); M[:d1,:d1]=sym(M1.value); M[d1:,d1:]=sym(M2.value)
    return L,M,p.value

def psi(S,Z,D1,D2,d1):
    n=S.shape[0]; d2=n-d1
    A=np.linalg.inv(S); K=np.linalg.inv(A+np.linalg.inv(Z))
    Y=cp.Variable((n,n),PSD=True); H1=cp.Variable((d1,d1),PSD=True); H2=cp.Variable((d2,d2),PSD=True)
    H=cp.bmat([[H1,np.zeros((d1,d2))],[np.zeros((d2,d1)),H2]])
    cons=[S-Y>>0, D1-Y[:d1,:d1]>>0, D2-Y[d1:,d1:]>>0, cp.bmat([[Y+Z,Z],[Z,Z-H]])>>0]
    obj=np.linalg.slogdet(S+Z)[1]-cp.log_det(Y+Z)+np.linalg.slogdet(K[:d1,:d1])[1]+np.linalg.slogdet(K[d1:,d1:])[1]-cp.log_det(H1)-cp.log_det(H2)
    p=cp.Problem(cp.Minimize(obj),cons); p.solve(solver=SOLV)
    return p.value

def cert_vs(E,L,M,d1):
    """Paper's construction for d2=1: normalized coords, Lemma 6 point, Lemma 3."""
    n=E.shape[0]
    T1=np.linalg.inv(msqrt(E[:d1,:d1])); T2=1/np.sqrt(E[d1,d1])
    T=np.zeros((n,n)); T[:d1,:d1]=T1; T[d1,d1]=T2
    Ti=np.linalg.inv(T)
    En=T@E@T.T; Ln=Ti.T@L@Ti; Mn=T@M@T.T
    C=En[:d1,d1:]  # d1x1
    sig=np.linalg.norm(C)
    c1=Ln[:d1,:d1]@C+C*Ln[d1,d1]
    M1n=msqrt(Mn[:d1,:d1]); M1n=M1n@M1n+1e-12*np.eye(d1); m2=max(Mn[d1,d1],0)+1e-12
    # dist(2C,V)
    Yv=cp.Variable((d1,1))
    cons=[cp.bmat([[M1n,Yv-c1],[(Yv-c1).T,np.array([[m2]])]])>>0]
    p=cp.Problem(cp.Minimize(cp.norm(Yv-2*C)),cons); p.solve(solver=SOLV)
    Y1=Yv.value; dist=p.value
    best=None
    for th in [1e-3,1e-2,0.05,0.1,0.2,0.3,0.5]:
        Y=(1-th)*Y1+th*c1
        W=Y-C; s=sig**2; q=0.5*(1-s-(W.T@W).item())
        if np.linalg.norm(Y)<1 and np.linalg.norm(Y-2*C)<1 and q>abs((C.T@W).item()):
            Kk=s+q
            CKC=(C@C.T)/Kk; WW=(W@W.T)/(1-Kk)
            eta=0.5*(1-np.linalg.eigvalsh(sym(CKC+WW)).max())
            F=np.block([[CKC+eta*np.eye(d1),C],[C.T,np.array([[Kk]])]])
            G=En-F
            Q=np.block([[np.eye(d1),Y],[Y.T,np.eye(1)]])
            Mp=Q-En@Ln@En
            Go=Ti@G@Ti.T; Mpo=Ti@Mp@Ti.T
            m=min(mineig(Go),mineig(E-Go),mineig(E@L@E+Mpo-E+Go))
            if best is None or m>best[0]: best=(m,Go,Mpo)
    return sig,dist,best

def delta(sig):
    s=sig**2; ls=np.linspace(0,1/(1+s),20001)
    f=s*(1-(1-s)*ls)**2+s*(1-s)*ls*(1-(1+s)*ls)/(1-s+s*s*ls)
    return max(sig,np.sqrt(f.max()))

def rand_inst(d1,d2,rank1=False):
    n=d1+d2
    while True:
        if rank1:
            a=rng.standard_normal((d1,1)); b=rng.standard_normal((d2,1))
            S11=np.eye(d1)+0.0; R1=rng.standard_normal((d1,d1)); S11=R1@R1.T+0.3*np.eye(d1)
            R2=rng.standard_normal((d2,d2)); S22=R2@R2.T+0.3*np.eye(d2)
            rho=rng.uniform(0.3,0.97)
            ua=msqrt(S11)@a/np.linalg.norm(a); ub=msqrt(S22)@b/np.linalg.norm(b)
            S12=rho*ua@ub.T
            S=np.block([[S11,S12],[S12.T,S22]])
        else:
            R=rng.standard_normal((n,n)); S=R@R.T+0.2*np.eye(n)
        if mineig(S)>1e-3: break
    def rd(Skk):
        d=Skk.shape[0]; R=rng.standard_normal((d,d)); X=R@R.T
        X=X/np.linalg.eigvalsh(X).max()*rng.uniform(0.2,0.9)
        # scale to be <= Skk
        m=np.linalg.eigvalsh(Skk).min()
        return sym(X*m+1e-2*np.eye(d)*m)
    return S,rd(S[:d1,:d1]),rd(S[d1:,d1:])
