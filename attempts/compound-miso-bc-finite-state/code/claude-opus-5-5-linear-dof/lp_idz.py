#!/usr/bin/env python3
"""max I(A-B; A+B) s.t. delta = 2H(A)+2H(B)+2H(A+B)-3H(A,B) <= 1."""
import time, sys
from entlp import EntLP
from lp_sumdiff import V

def run(names, use12=True, use3=True, extra=None):
    lp = EntLP(names, [V[n] for n in names]); t0=time.time()
    lp.shannon(); lp.functional(); have=set(names)
    if use12 and 'A2' in have:
        m={'A1':'A2','B1':'B2','Z':'Z','D1':'D2'}
        lp.copy_map({k:v for k,v in m.items() if k in have and v in have}); lp.indep(['A1'],['A2'],['Z'])
    if use3 and 'A3' in have:
        m={'A1':'A3','B1':'B3','Z':'Z3','D1':'D3'}
        lp.copy_map({k:v for k,v in m.items() if k in have and v in have})
        rest=[x for x in names if V[x][3]==0 and V[x][4]==0]; lp.indep(rest,['A3','Z3'])
    H=lp.H
    delta={}
    for msk,c in ((H(['A1']),2),(H(['B1']),2),(H(['Z']),2),(H(['A1','B1']),-3)):
        delta[msk]=delta.get(msk,0)+c
    obj={H(['D1']):1, H(['Z']):1, H(['D1','Z']):-1}
    res=lp.solve(obj, extra_ub=[(delta,1)])
    print(len(names), names, 'status',res.status,'max I(D;Z)/delta =', (-res.fun if res.status==0 else None),'%.1fs'%(time.time()-t0),flush=True)
    return lp,res

if __name__=='__main__':
    sets=[['A1','B1','Z','D1'],
          ['A1','B1','Z','D1','A2','B2','A1-B2'],
          ['A1','B1','Z','D1','A2','B2','D2','A1-B2'],
          ['A1','B1','Z','D1','A3','B3','Z3','A1+B3','B1+B3'],
          ['A1','B1','Z','D1','A2','B2','D2','A1-B2','A1+A2'],
         ]
    for s in sets: run(s)
