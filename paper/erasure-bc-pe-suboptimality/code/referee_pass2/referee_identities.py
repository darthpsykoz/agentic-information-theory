# Independent Pass-2 check of Lemma 3, identity (decomp) and the gap formula, with sympy.
import sympy as sp, itertools, time
e1,e2,e3,e4=sp.symbols('e1 e2 e3 e4',positive=True)
eps={1:e1,2:e2,3:e3,4:e4}
def p(*S): return 1-sp.Mul(*[eps[i] for i in S])
def a(pi,R):
    return sum(R[pi[j]]/p(*pi[:j+1]) for j in range(4))
R1,R2,R3,R4=sp.symbols('R1:5')
Rs={1:R1,2:R2,3:R3,4:R4}
piA,piB,piC,piD=(2,1,3,4),(3,1,2,4),(3,2,1,4),(4,2,1,3)
# solve a_pi.R=1 for the four
sol=sp.solve([a(pi,Rs)-1 for pi in (piA,piB,piC,piD)],[R1,R2,R3,R4],dict=True)
assert len(sol)==1; sol=sol[0]
Rst={k:sp.factor(sp.cancel(sol[Rs[k]])) for k in (1,2,3,4)}
for k in (1,2,3,4): print('R*_%d ='%k, sp.count_ops(Rst[k]))
# relation
rel=sp.cancel(e2*(1-e1)*Rst[2]*p(1,3)-e1*(1-e2)*Rst[1]*p(2,3)); print('relation zero:',rel==0)
# r3 closed form check (ratio r3/r1 with r1 = e2(1-e1)p13)
r1=e2*(1-e1)*p(1,3); lam=sp.cancel(Rst[1]/r1)
Q=p(1,2)*p(1,2,3)+e2*(1-e1)*p(1,3)
r3=e1*e2*(1-e3)**2*Q/(e3*p(1,2)**2)
print('r3 closed form:',sp.cancel(Rst[3]-lam*r3)==0)
# gamma for independent channel
pC1=lambda i: (1-eps[i])*sp.Mul(*[eps[j] for j in (1,2,3,4) if j!=i])
D=p(2,3)+p(2,4); th=p(2,3)/D; pc=p(1,2,3,4)
g1=(1+pC1(2)*p(2,3,4)/(D*p(1,3,4))+pC1(3)*(1-th)/p(1,2,4)+pC1(4)*th/p(1,2,3))/pc
g2=(1+p(2,3,4)/pc)/D; g3=th/p(3)+(1-th)/pc; g4=(1-th)/p(4)+th/pc
gam=g1*R1+g2*R2+g3*R3+g4*R4
dec=th*a(piC,Rs)+(1-th)*a(piD,Rs)+(pC1(2)*p(2,3,4)/p(1,3,4)*R1-pC1(1)*R2)/(pc*D)
print('decomp identity:',sp.cancel(sp.together(gam-dec))==0)
gapexpr=gam.subs({Rs[k]:Rst[k] for k in Rs})-1
gform=e1*(1-e2)*e3**2*e4*(1-e4)*(e2-e1)/(pc*D*p(1,3)*p(1,3,4))*Rst[1]
print('gap formula:',sp.cancel(sp.together(gapexpr-gform))==0)
print('p234 p13 - p23 p134 =', sp.factor(sp.expand(p(2,3,4)*p(1,3)-p(2,3)*p(1,3,4))))
