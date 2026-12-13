import numpy as np
from scipy.optimize import minimize
f=lambda v: 0.25*np.log2(1/(2*v[0]*v[2]*v[3]*(1-v[0])))
def cons(v):
    a,b,c,d=v
    return np.array([2*d*(1-c)-a**2, a**3-2*(1-a)*c*d, 4*b*(1-c)**2*(1-d)-a**2*(1-a)*c, 32*b**2*(1-b)*(1-c)**2*(1-d)**2-a*c**2*d**2*(1-a)**2])
best=None
rng=np.random.default_rng(0)
for s in range(200):
    x0=rng.uniform(0.05,0.95,4)
    r=minimize(f,x0,method='SLSQP',bounds=[(1e-6,1-1e-6)]*4,constraints=[{'type':'ineq','fun':cons}],options={'ftol':1e-14,'maxiter':500})
    if r.success and cons(r.x).min()>-1e-12 and (best is None or r.fun<best.fun): best=r
print(best.fun, best.x, cons(best.x))
