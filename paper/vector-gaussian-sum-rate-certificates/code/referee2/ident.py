# Exact check of Lemma 5 identities and the Thm-2 / App-B algebra on a rational grid
from fractions import Fraction as Fr
ok=True
for i in range(0,15):
  s=Fr(i,15)
  for j in range(0,17):
    l=Fr(j,16)/(1+s)   # l in [0,1/(1+s)]
    psi=s*(1-s)*l*(1-(1+s)*l)/(1-s+s*s*l)
    g=s*(1+(1-s)*l)**2+psi
    f=s*(1-(1-s)*l)**2+psi
    ok &= (1-g)==(1-s)**2*(1-s*l)**3/(1-s+s*s*l)
    ok &= f==g-4*s*(1-s)*l
    # end-point value in App. B: x^2=(1-s)(1-(1+s)l), A=sig(1-(1-s)l), B^2=s x^2 l/(1-s+s^2 l)
    x2=(1-s)*(1-(1+s)*l); A2=s*(1-(1-s)*l)**2; B2=s*x2*l/(1-s+s*s*l)
    ok &= (A2+B2)==f
    # Thm 2: u=s(1-s)l, g=(1-s)(1-sl): 1-g=s+u
    gg=(1-s)*(1-s*l); u=s*(1-s)*l
    ok &= (1-gg)==s+u
    # delta1 - l = (1-s)(1-(1+s)l)
    ok &= (1-s+s*s*l-l)==(1-s)*(1-(1+s)*l)
print("all exact identities hold:",ok)
