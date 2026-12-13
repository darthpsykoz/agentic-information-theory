import math
from fractions import Fraction as Q
b=5907/10000; delta=9/20000
def A(P):
    L=-math.log(1-P)
    return 0.05064444444444444*P*P+delta*L-(2*b/9)*(1-P)*(L-P)
# exact coeff: 1/9-(2b-1)/3? f(P,0)=P^2(1-2b)/3+delta P ; coeff total 1/9+(1-2b)/3
print("coeff",1/9+(1-2*b)/3)
for P in [.023,.03,.031,.0318,.032,.47,.5]:
    print(P,A(P))
# rational enclosure log(100/53): log((1+u)/(1-u)), u=(100-53)/(100+53)=47/153
u=Q(47,153); s=sum(u**(2*k+1)/(2*k+1) for k in range(30))
tail=2*u**61/(61*(1-u*u))
lo=2*s; hi=2*s+tail
print("L enclosure",float(lo),float(hi),float(hi-lo))
# A(.47) exact rational in L: coeff P^2 + delta L -(2b/9)(53/100)(L-47/100)
P=Q(47,100); bb=Q(5907,10000); dd=Q(9,20000)
coeff=Q(1,9)+(1-2*bb)/3
def Aq(L): return coeff*P*P+dd*L-(2*bb/9)*(1-P)*(L-P)
print("A(.47) enclosure",float(Aq(hi)),float(Aq(lo)))  # decreasing in L
# A(.031) enclosure L=-log(969/1000), u=31/1969
u=Q(31,1969); s=sum(u**(2*k+1)/(2*k+1) for k in range(10)); tail=2*u**21/(21*(1-u*u))
lo=2*s; hi=2*s+tail; P=Q(31,1000)
def Aq2(L): return coeff*P*P+dd*L-(2*bb/9)*(1-P)*(L-P)
print("A(.031) enclosure",float(Aq2(hi)),float(Aq2(lo)))
