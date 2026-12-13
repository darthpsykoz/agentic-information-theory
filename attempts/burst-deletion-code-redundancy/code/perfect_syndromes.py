# Does {0,1}^n admit a partition into M=2^{b-1}(n-b+2) classes, each meeting every insertion ball exactly once?
import sys, highspy, numpy as np
from common import *
def run(n,b,usepd=False,tl=600):
    M=2**(b-1)*(n-b+2); N=2**n
    balls=[sorted(toint(x) for x in ins_ball(y,b)) for y in words(n-b)]
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('time_limit',float(tl))
    inf=highspy.kHighsInf
    nv=N*M
    h.addVars(nv,np.zeros(nv),np.ones(nv))
    h.changeColsIntegrality(nv,np.arange(nv,dtype=np.int32),np.array([highspy.HighsVarType.kInteger]*nv))
    var=lambda x,c: x*M+c
    for x in range(N):
        h.addRow(1,1,M,np.array([var(x,c) for c in range(M)],dtype=np.int32),np.ones(M))
    for B in balls:
        for c in range(M):
            h.addRow(1,1,len(B),np.array([var(x,c) for x in B],dtype=np.int32),np.ones(len(B)))
    # symmetry breaking: first ball's elements get distinct colors in order
    for k,x in enumerate(balls[0]):
        h.changeColBounds(var(x,k),1,1)
    h.run()
    st=h.modelStatusToString(h.getModelStatus())
    col=None
    if st=='Optimal':
        sol=h.getSolution().col_value
        col=[max(range(M),key=lambda c: sol[var(x,c)]) for x in range(N)]
        # exact check
        for B in balls: assert len({col[x] for x in B})==M
    return st,col
if __name__=="__main__":
    b=int(sys.argv[1])
    for n in range(int(sys.argv[2]),int(sys.argv[3])+1):
        st,col=run(n,b)
        print(b,n,st,flush=True)
        if col: open(f'coloring_b{b}_n{n}.txt','w').write(' '.join(map(str,col)))
