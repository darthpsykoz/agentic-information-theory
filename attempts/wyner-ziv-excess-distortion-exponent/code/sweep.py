"""Tabulate bounds and run sanity checks (lower <= every valid upper bound)."""
import numpy as np, sys
from math import log, log2, cosh
from wz_dsbs_bounds import *
viol=0
for p in [0.05,0.1,0.2]:
  for D in [0.01,0.02,0.05]:
    if D>=p: continue
    a=0.5*log((1-p)/p); B=log2(cosh(a)); R0=1-h(D); U=B-log2(cosh(a*(1-2*D)/3))
    rw=Rwz(D,p)
    print(f"\n=== p={p} D={D} B={B:.4f} B/2={B/2:.4f} U={U:.4f} R_WZ={rw:.4f} R0={R0:.4f}")
    print("   R     Eout_lb  minUpper  E_avg   E_bal")
    for R in np.linspace(max(rw+1e-3,R0-0.3), R0-1e-4, 9):
        up=min(U,B*max(4*D,dLP(R0-R))) if D<=0.125 else U
        eo=Eout_lb(R,D,p); ea=E_trans(R,D,a); eb=E_bal(R,D,a)
        noTS = abs(Rwz(D,p)-(h(D*(1-p)+p*(1-D))-h(D)))<1e-9
        # sanity: achievable must not exceed a valid upper bound (E_avg vs E_bal differ only by grid noise ~1e-4)
        if eb>min(up,eo if noTS else 9)+1e-6: viol+=1; print("VIOLATION")
        print(f"  {R:.4f}  {eo:.4f}  {min(up,eo) if True else up:.4f}   {ea:.4f}  {eb:.4f}")
print("violations",viol)
