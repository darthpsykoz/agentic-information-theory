import numpy as np
from scipy.optimize import minimize
def Gstar(x,y,a,lam):
    m=a/lam
    phi=lambda s: np.where(s>=m,np.log(np.maximum(s,1e-300)),np.log(m)-1+s/m)
    return phi(1+x+a*y)-np.log(1+a*y)+phi(1+y+a*x)-np.log(1+a*x)-lam*(x+y)
def margin(al,P,n=600):
    a=al**2; lam=1/(1+2*P); T=np.log(1+2*P)-2*P*lam
    Xm=max(10*P,50)
    g=np.concatenate([np.linspace(0,Xm,n),np.geomspace(1e-4,Xm,n)]); g=np.unique(g)
    X,Y=np.meshgrid(g,g,indexing='ij'); Z=Gstar(X,Y,a,lam)
    i=np.unravel_index(Z.argmax(),Z.shape)
    x0=np.array([X[i],Y[i]])
    r=minimize(lambda v:-Gstar(abs(v[0]),abs(v[1]),a,lam),x0,method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-14})
    return max(Z.max(),-r.fun)-T, np.abs(r.x)
if __name__=="__main__":
    for al in [0.3,0.4,0.5,0.6,0.7,0.8,0.9,0.95]:
        Ps=np.geomspace(0.05,2000,60)
        ok=[P for P in Ps if margin(al,P,300)[0]<=1e-9]
        print(al, "cert holds for P in", (min(ok),max(ok)) if ok else None, "count",len(ok))
