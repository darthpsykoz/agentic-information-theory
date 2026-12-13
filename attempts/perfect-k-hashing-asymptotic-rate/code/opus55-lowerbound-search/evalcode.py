import itertools, math, sys
from fractions import Fraction
def F_uniform(code,q):
    N=len(code); L=len(code[0]); S=0
    for sub in itertools.combinations(range(N),q):
        for t in range(L):
            if len({code[i][t] for i in sub})==q: S+=1; break
    F=1-Fraction(math.factorial(q)*S, N**q)
    return S,F
def rate(F,L,q): return -math.log2(F)/(L*(q-1))
if __name__=="__main__":
    q=5
    for B in [(0,1),(0,1,2),(0,1,3),(0,1,2,3),(0,1,2,3,4)]:
        for X in [list(range(5)), list(range(5))+['inf']]:
            code=[[ (a+b*x)%q if x!='inf' else b for x in X] for b in B for a in range(q)]
            S,F=F_uniform(code,q); print(B,len(X),S,float(F),rate(F,len(X),q))
