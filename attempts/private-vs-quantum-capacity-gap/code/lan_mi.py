import numpy as np
def g(nu):
    nu=np.asarray(nu,float)
    out=((nu+1)/2)*np.log((nu+1)/2)
    m=nu>1+1e-15
    out=out-np.where(m,((nu-1)/2)*np.log(np.where(m,(nu-1)/2,1.0)),0.0)
    return out
def params(p):
    a,b=1-p,p/3
    return dict(beta=(a-b)**2,c=2*b,j=4*a*b/(a+b),r=(a-b)/(a+b))
def R(p,S,T):
    P=params(p);beta,c,j,r=P['beta'],P['c'],P['j'],P['r']
    IB=0.5*np.log1p(beta*S/(1+beta*T))
    IW=0.5*np.log1p(c*S/(1+c*T))
    SW=S*(1+c*T)/(1+c*(S+T)); t=T/(1+c*T)
    Io=g(np.sqrt(1+j*t+j*SW/(1+c*T)**2)/r)-g(np.sqrt(1+j*t)/r)
    return IB-IW-Io
def best(p):
    S=np.logspace(-6,6,241)[:,None]; T=np.logspace(-4,8,241)[None,:]
    v=R(p,S,T); i=np.unravel_index(np.argmax(v),v.shape)
    return v[i],S[i[0],0],T[0,i[1]]
if __name__=="__main__":
    for p in [0.1,0.15,0.18,0.2,0.21,0.215,0.22,0.2266,0.23,0.24]:
        print(p,best(p))
