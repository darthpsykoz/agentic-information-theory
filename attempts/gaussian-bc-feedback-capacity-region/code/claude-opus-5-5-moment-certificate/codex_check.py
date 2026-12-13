import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(1)
def Lmin(A,B,x,y):
    S=x+y+x*y; best=np.inf
    for r in np.linspace(0,0.999,2000):
        a=A*x/(1-r*r); b=B*y/(1-r*r)  # minimal P1,P2 from individual
        # need P1/A+P2/B+2r sqrt(P1P2/AB) >= S; with u=P1/A, v=P2/B: minimize A u + B v s.t. u>=x/(1-r2), v>=y/(1-r2), u+v+2r sqrt(uv)>=S
        u0=x/(1-r*r); v0=y/(1-r*r)
        if u0+v0+2*r*np.sqrt(u0*v0)>=S: best=min(best,A*u0+B*v0); continue
        # increase along boundary: param u, solve for v
        def vof(u):
            # sqrt(v) root of v + 2r sqrt(u) sqrt(v) + u - S = 0
            t=-r*np.sqrt(u)+np.sqrt(r*r*u-(u-S)); return max(t,0)**2
        us=np.linspace(u0,S,400); vs=np.array([vof(u) for u in us]); ok=vs>=v0
        if ok.any(): best=min(best,np.min(A*us[ok]+B*vs[ok]))
    return best
mx1=0; mx2=0; n1=n2=0
for _ in range(300):
    A=rng.uniform(.2,2); B=rng.uniform(.2,4); x=rng.exponential(3); y=rng.exponential(3)
    C=0; D=A+B; H=A*B/D; al=A/D; be=B/D; S=x+y+x*y; p=np.sqrt(1+S)
    G=H*S+D*max(al*al*x,be*be*y); k0=be/al
    L=Lmin(A,B,x,y)
    if x>=k0*(p+1) or y>=(p+1)/k0:
        n1+=1; mx1=max(mx1,abs(L-G)/G)
    else:
        z=np.sqrt(x*y); t=z/(p+1)
        J=H*S+D*(al*al*x+be*be*y-2*al*be*t*z)/(1-t*t)
        n2+=1; mx2=max(mx2,abs(L-J)/J); assert J-G< D/4+1e-12 and L>=G-1e-9
print("arc points",n1,"max rel |L-G|",mx1,"; middle points",n2,"max rel |L-J|",mx2)
