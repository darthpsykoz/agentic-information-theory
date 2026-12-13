"""Independent referee (Round 2) sanity checks, written separately from prelog_checks.py.

A: ideal-witness sigma_min vs N incl. L = Rb and L not a multiple of b (Lemma 7).
B: key log-det inequality with T <= 3 and bursty powers (Lemma 3; T_n by Riemann sum).
C: witness transfer with true spectral averages of a non-flat density (Lemmas 8-9, Sec. V-E).
D: Monte Carlo E log|J| against the homogeneity/Jensen bound (Lemma 6, step (d)).
E: retained-frequency count of Lemma 4.  F: values of eq. (4) of Salim-Slock.
Illustrations only; nothing here is used in a proof.  Usage: python3 referee2_checks.py (NumPy >= 2).
"""
import numpy as np, itertools, math
rng=np.random.default_rng(7)
def e(N,lam): return np.exp(2j*np.pi*np.arange(N)*lam)
def banded(m,R):
    q=R-m; C=np.zeros((R,m),complex)
    for r in range(R):
        for i in range(m):
            if 0<=r-i<=q: C[r,i]=rng.normal()+1j*rng.normal()
    return C
def s1(C,m,R):
    q=R-m; best=np.inf
    for i0 in range(m):
        for i1 in range(i0,m):
            cols=list(range(i0,i1+1))
            for t in range(q+1):
                best=min(best,np.linalg.svd(C[np.ix_([c+t for c in cols],cols)],compute_uv=False)[-1])
    return best
def jac(m,R,L,b,C,carrier=None,keep=None):
    """time-domain Jacobian; carrier: list of vectors a_j (j=0..d) replacing z^j (unnormalized)"""
    q=R-m;N=m*L;d=q*b
    z=lambda p:e(N,p/N)
    A=(lambda j:z(j)) if carrier is None else (lambda j:carrier[j])
    cols=[]
    for i in range(m):
        blk=np.zeros((R*N,N),complex)
        for r in range(R):
            if 0<=r-i<=q: blk[r*N:(r+1)*N,:]=np.diag(C[r,i]*A((r-i)*b))
        cols.append(blk)
    js=range(d) if keep is None else [j for j in range(d) if keep[j]]
    for r in range(R):
        for i in range(m):
            blk=np.zeros((R*N,len(js)),complex)
            for c,j in enumerate(js): blk[r*N:(r+1)*N,c]=A(j)*z(i*L)/np.sqrt(N)
            cols.append(blk)
    return np.hstack(cols)
print("== A. ideal witness: smin vs N, incl. L=Rb exactly and L not multiple of b ==")
for (m,R) in [(1,2),(1,4),(2,3),(2,5),(3,4),(3,6)]:
    C=banded(m,R); s=s1(C,m,R); sig0=min(s/(2*(np.linalg.norm(C)+1)),0.5)
    vals=[]
    for b in [1,2,3]:
        for L in [R*b,R*b+1,R*b+b-1,2*R*b+1]:
            J=jac(m,R,L,b,C); vals.append(np.linalg.svd(J,compute_uv=False)[-1])
    print((m,R),"smin min/max=%.5f/%.5f sigma0=%.5f ok=%s"%(min(vals),max(vals),sig0,min(vals)>=sig0-1e-12))
print("== B. Lemma 3 key inequality, T up to 3, bursty powers ==")
worst=np.inf
for trial in range(200):
    n=int(rng.integers(3,25));T=int(rng.integers(1,4));c=10**rng.uniform(-2,0)
    a=rng.uniform(-.5,.4);w=rng.uniform(.02,.5)
    lam=np.linspace(-.5,.5,4001)[:-1];dl=lam[1]-lam[0]
    S=((lam-a)%1<w)
    if rng.random()<.5: S|=((lam-a-.5)%1<w/2)
    E=np.exp(2j*np.pi*np.outer(np.arange(n),lam[S]))
    Tn=(E@E.conj().T)*dl
    x=(rng.normal(size=(n,T))+1j*rng.normal(size=(n,T)))*10**rng.uniform(-3,4,size=(n,1))
    x[rng.random(n)<.2]=0
    K=sum(np.diag(x[:,t])@Tn@np.diag(x[:,t]).conj() for t in range(T))
    lhs=np.linalg.slogdet(np.eye(n)+c*K)[1]; rhs=S.mean()*np.sum(np.log1p(c*np.sum(abs(x)**2,1)))
    worst=min(worst,(lhs-rhs)/max(1,abs(rhs)))
print("min relative slack (Riemann-sum T_n, so tiny negatives ~1e-3 would be discretization):",worst)
print("== C. transfer: true spectral averages, nonflat density ==")
def dens(l,th0,mu): # nonflat positive density on [th0,th0+mu]
    u=(l-th0)/mu; return np.where((u>=0)&(u<=1),(1+0.9*np.sin(7*u))*(u*(1-u))**0.3,0.0)
for (m,R,L,b) in [(1,2,4,1),(1,3,6,2),(2,3,6,1),(2,3,9,2)]:
    q=R-m;N=m*L;d=q*b;mu=0.8;th0=-0.4
    Z=np.trapezoid(dens(np.linspace(th0,th0+mu,200001),th0,mu),np.linspace(th0,th0+mu,200001))
    theta=th0+0.05; h=0.5*N**-4
    a=[];w=[]
    for j in range(d+1):
        lj=theta+j/N; g=np.linspace(lj-h,lj+h,2001); f=dens(g,th0,mu)/Z
        wj=np.trapezoid(f,g); w.append(wj)
        a.append(np.array([np.trapezoid(f*np.exp(2j*np.pi*k*g),g) for k in range(N)])/wj)
    C=banded(m,R); sig0=min(s1(C,m,R)/(2*(np.linalg.norm(C)+1)),.5)
    J0=jac(m,R,L,b,C); Jt=jac(m,R,L,b,C,carrier=a)
    Om=np.kron(np.eye(R),np.diag(e(N,theta)))
    # ideal is computed with z^j; true carrier a_j approx e(theta)*z^j: compare Jt vs Om@J0
    Delta=Jt-Om@J0
    bound=np.pi*N**-3*(np.linalg.norm(C)+np.sqrt(R*N))
    print((m,R,L,b),"||Delta||=%.2e bound=%.2e  smin(Jt)=%.5f smin(J0)=%.5f sigma0=%.5f minw*N^5=%.2e"%(np.linalg.norm(Delta,2),bound,np.linalg.svd(Jt,compute_uv=False)[-1],np.linalg.svd(J0,compute_uv=False)[-1],sig0,min(w)*N**5))
print("== D. Lemma 6: Monte Carlo E log|J| vs homogeneity bound (small example) ==")
# S(Gamma)=(sum_i H^{(r,i)} . U_i)_r with H = sum_j sqrt(w_j) a_j G_{ri,j} + B xi ; use ideal stationary-free toy: H^{(r,i)}=sum_j z^j G_{ri,j}/sqrt(N)*? 
for (m,R,L,b) in [(1,2,2,1),(1,3,3,1),(2,3,3,1)]:
    q=R-m;N=m*L;d=q*b;C=banded(m,R)
    # Gamma = (U (m*N), G (R*m*(d+1))) ; H^{(r,i)} = sum_{j<=d} z^j G_{ri,j}
    z=lambda p:e(N,p/N)
    def Jfun(U,G):
        cols=[]
        for i in range(m):
            blk=np.zeros((R*N,N),complex)
            for r in range(R):
                H=sum(z(j)*G[r,i,j] for j in range(d+1)); blk[r*N:(r+1)*N,:]=np.diag(H)
            cols.append(blk)
        for r in range(R):
            for i in range(m):
                blk=np.zeros((R*N,d),complex)
                for j in range(d): blk[r*N:(r+1)*N,j]=z(j)*U[i]
                cols.append(blk)
        return np.hstack(cols)
    U0=[z(i*L) for i in range(m)];G0=np.zeros((R,m,d+1),complex)
    for r in range(R):
        for i in range(m):
            if 0<=r-i<=q: G0[r,i,(r-i)*b]=C[r,i]
    J0=Jfun(U0,G0);D=J0.shape[1]
    Q,_=np.linalg.qr(J0)
    g0n=math.sqrt(sum(np.linalg.norm(u)**2 for u in U0)+np.linalg.norm(G0)**2)
    logdet0=np.linalg.slogdet(Q.conj().T@J0)[1]
    bound=logdet0-D*math.log(g0n)-D*np.euler_gamma/2
    vals=[]
    for s in range(3000):
        U=[(rng.normal(size=N)+1j*rng.normal(size=N))/np.sqrt(2) for i in range(m)]
        G=(rng.normal(size=G0.shape)+1j*rng.normal(size=G0.shape))/np.sqrt(2)
        vals.append(np.linalg.slogdet(Q.conj().T@Jfun(U,G))[1])
    print((m,R,L,b),"D=%d  MC E log|J|=%.3f +- %.3f  bound=%.3f ok=%s"%(D,np.mean(vals),2*np.std(vals)/np.sqrt(len(vals)),bound,np.mean(vals)>bound))
print("== E. Lemma 4 retained-frequency count |P| <= (mu+2eps)M+1 ==")
bad=0
for t in range(20000):
    M=int(rng.integers(5,400));mu=rng.uniform(.01,.98);eps=rng.uniform(1e-4,(1-mu)/2);th=rng.uniform(-.5,.5)
    p=np.arange(M)/M
    rel=(p-th)%1  # position relative to arc start
    dist=np.where(rel<=mu,0,np.minimum(rel-mu,1-rel))
    cnt=np.sum(dist<eps)
    if cnt>(mu+2*eps)*M+1+1e-9: bad+=1
print("violations:",bad)
print("== F. Salim-Slock numbers ==")
f=lambda T,R,mu:(lambda k:k*(1-k*mu))(min(T,R,1/(2*mu)))
print("(2,3,1/6):",f(2,3,1/6)," SISO mu=0.75:",f(1,1,.75),"vs 1-mu",.25)
