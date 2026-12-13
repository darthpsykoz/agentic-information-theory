import numpy as np
from scipy.optimize import minimize_scalar, minimize
def G2(al,P,s,c):
    p=al**2*P; L=1+p; b=al*L
    T=0.5*np.log2(1+P/L)
    return 2*(T+0.5*np.log2(1+P*(b-c)**2/((P+L)*(L*s-c**2))))
def best(al,P):
    bb=1e9;arg=None
    for s in np.linspace(0.001,0.999,999):
        cm=np.sqrt(s*(1-s))
        for c in np.linspace(0,cm,200):
            v=G2(al,P,s,c)
            if v<bb: bb=v;arg=(s,c)
    return bb,arg
al,P=0.5,10
print(best(al,P), np.log2(7883/1358), G2(al,P,49/58,21/58))
