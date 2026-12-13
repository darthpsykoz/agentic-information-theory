import numpy as np, itertools, sys
from linear_wsk import analyze, pin_source
rng = np.random.default_rng(1)
p=2
for name,(m,E,k) in {'K5':(5,list(itertools.combinations(range(5),2)),1),
                     'K4x2':(4,list(itertools.combinations(range(4),2)),2),
                     'C4x2':(4,[(0,1),(1,2),(2,3),(3,0)],2)}.items():
    A,N=pin_source(m,E,k); gaps=0; trials=0
    for w in range(1,N+1):
        for t in range(15):
            W=rng.integers(0,p,size=(w,N)); d,ba,bp=analyze(A,W,p); trials+=1
            if ba[0]!=bp[0]:
                gaps+=1
                if gaps<=2: print(name,'GAP',W.tolist(),d,ba[0],ba[1].tolist(),bp)
    print(name,trials,gaps,flush=True)
