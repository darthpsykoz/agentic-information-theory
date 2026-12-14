#!/usr/bin/env python3
import time
from entlp import EntLP
# atoms A1,A2,Z,A3,Z3
V={'A1':(1,0,0,0,0),'B1':(-1,0,1,0,0),'Z':(0,0,1,0,0),'D1':(2,0,-1,0,0),
   'A2':(0,1,0,0,0),'B2':(0,-1,1,0,0),'W':(1,1,-1,0,0),
   'A3':(0,0,0,1,0),'B3':(0,0,0,-1,1),'Z3':(0,0,0,0,1),'D3':(0,0,0,2,-1),
   'P':(0,-1,1,1,0),'Q':(1,0,0,-1,1),'A3+B1':(-1,0,1,1,0),'A1+B3':(1,0,0,-1,1),
   'A3-B2':(0,1,-1,1,0),'A3-B1':(1,0,-1,1,0), 'A1-B3':(1,0,0,1,-1)}
def build(names, indepAB):
    lp=EntLP(names,[V[n] for n in names]); lp.shannon(); lp.functional(); have=set(names)
    m={'A1':'A2','B1':'B2','Z':'Z','D1':'D2'}
    if 'A2' in have:
        lp.copy_map({k:v for k,v in m.items() if k in have and v in have}); lp.indep(['A1'],['A2'],['Z'])
    m={'A1':'A3','B1':'B3','Z':'Z3','D1':'D3'}
    lp.copy_map({k:v for k,v in m.items() if k in have and v in have})
    rest=[x for x in names if V[x][3]==0 and V[x][4]==0]; lp.indep(rest,['A3','Z3'])
    if indepAB:
        lp.indep(['A1'],['B1'])
        # (A3,B1) is then distributed as (A1,B1): equate entropies of matching functions
        if 'A3+B1' in have: lp.copy_map({'A3':'A1','B1':'B1','A3+B1':'Z'})
    return lp
def go(names, indepAB, target):
    t0=time.time(); lp=build(names,indepAB); H=lp.H
    ub=[({H(['A1']):1},1),({H(['B1']):1},1),({H(['Z']):1},1)]
    res=lp.solve({H([target]):1},extra_ub=ub)
    print(names,'indep' if indepAB else 'dep', target, res.status, -res.fun if res.status==0 else None, '%.1fs'%(time.time()-t0), flush=True)
base=['A1','B1','Z','A2','B2','W','A3','B3','Z3','D3']
go(base+['P','Q'],True,'D3')
go(base+['A3+B1','A1+B3'],True,'D3')
go(base+['A3-B2','A3-B1'],True,'D3')

# Sanity: variables of the textbook proof (X=A3, Y=B3, Y'=B1 independent copy of Y):
# H(X-Y) <= H(X+Y') + H(Y+Y') - H(Y') and H(Y+Y') <= H(X+Y+Y') <= 2H(X+Y) - H(X).
V['B1+B3']=(-1,0,1,-1,1); V['A3+B3+B1']=(-1,0,1,0,1)
go(['A1','B1','Z','A3','B3','Z3','D3','A3+B1','B1+B3','A3+B3+B1'],True,'D3')
# Same variables WITHOUT independence of A and B (dependent pair): no bound below 2.
go(['A1','B1','Z','A3','B3','Z3','D3','A3+B1','B1+B3','A3+B3+B1'],False,'D3')
