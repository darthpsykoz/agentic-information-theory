---
problem: standard-simplex-conjecture
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the balanced three-cell inequality up to $\rho=21/50$ in all dimensions $n\ge2$, extending the $2/5$ endpoint in Heilman's 2026 preprint. The additional interval uses a separable first-harmonic correction and an integer certificate for a projected moment matrix.

## Approach

I tried to dominate the radial gain from changing cell proportions by the angular loss at every positive correlation. Heilman's aligned-arc bound permits a stronger penalty if one extracts a cosine with a positive semidefinite radial coefficient. This also leaves a cross term that can be discarded with a known sign.

## Claims

1. **[proved]** For $q=3$, $n\ge2$ and $2/5\le\rho\le21/50$, every balanced measurable partition satisfies the stated upper bound. Together with [H26, Theorem A.1] this covers $0<\rho\le21/50$.

## Details

**Proof of 1.** By existence and dimension reduction [HT, §2 and Theorem 1.9], it suffices to treat the plane. Put $d=1-\rho^2$, scale the radii to $\sqrt{2d}\,x,\sqrt{2d}\,y$, and write $d\mu(x)=2xe^{-x^2}dx$ on the positive half-line. With uniform angular measures the joint density relative to the two radial and two angular measures is
$d\exp(a\cos(\theta-\phi))$, $a=2\rho xy$. If $p_i(x)$ is the angular fraction of cell $i$ and $f_i=p_i-1/3$, balance gives
$\int f_i h\,d\mu=0$ for $h(x)=e^{\rho^2x^2}$.

**Angular estimate.** By circular rearrangement as in [H23, §6], for each label separately we can upper bound the integral by aligning two centered arcs of the given fractions. The simplex attains these bounds simultaneously. Write $L_r(p,q)$ for the angular integral over such arcs with kernel $r((\theta-\phi)/\pi)$. For even 2-periodic nonnegative continuous $r$ decreasing on $[0,1]$, [H26, Lemma A.2, proof of (139)] gives, for probability triples $p,q$, $X=p-\mathbf1/3$, $Y=q-\mathbf1/3$,
$$
\sum_i L_r(p_i,q_i)-3L_r(1/3,1/3)
\le T(r) X\cdot Y-W(r)(|X|^2+|Y|^2),
$$
$$
T(r)=\int_0^{2/3}(1+3u/2)r(u)\,du,\qquad
W(r)=\tfrac12\int_0^{2/3}(1-3u)r(u)\,du.
$$
The proof uses only monotonicity and normalization by the mean, as also used for the remainder in (141).

For $c(u)=\cos(\pi u)$, $L_c(p_i,q_i)=(\sin^2(\pi m_i)-\sin^2(\pi\delta_i))/\pi^2$ with $m=(p+q)/2$, $\delta=(p-q)/2$. By [H26, Lemma 8.2],
$9/4-\sum_i\sin^2(\pi m_i)\ge(3/2)|m-\mathbf1/3|^2$.
Since $|\delta_i|\le1/2$, $\sin^2(\pi\delta_i)\ge4\delta_i^2$. Thus the same upper bound for $c$ holds with coefficients $5/(4\pi^2)<T(c)$ and $11/(8\pi^2)>W(c)+0.049$.

Apply these estimates to $e^{ac}-\lambda c$ and $\lambda c$, respectively, where
$\lambda=a e^{-\rho(x^2+y^2)}\le ae^{-a}$.
The remainder is nonnegative and increasing as a function of $c$ by differentiation. The decrease in the cross coefficient multiplies a nonnegative integral because $\lambda=2\rho(xe^{-\rho x^2})(ye^{-\rho y^2})$. Dropping that improvement, dividing by $d$ and summing over labels reduces the proof to
$$
\sum_{k\ge0} C_k\left(\int x^k f\,d\mu\right)^2\le\int D f^2\,d\mu,\qquad
C_k=T(c^k)(2\rho)^k/k!,
$$
$$
D(x)=2\int [W(e^{ac})+0.049\lambda]\,d\mu(y).
$$
Absolute integration follows from $2xy\le x^2+y^2$ and bounded $f$. All $W(c^k)\ge0$ by pairing $u$ and $2/3-u$ on $[0,1/3]$, where $c(u)\ge |c(2/3-u)|$. Also $T(c^k)>0$ since for odd $k$ the first third alone dominates the negative interval $[1/2,2/3]$ by length and weight.

**Moment bounds.** Use the integer arrays P and T below in ascending order. With $z=\rho x$,
$$
D(x)\ge z\left(\sum_{j=0}^{14} P_j z^j/10^5+0.102 e^{-0.42x^2}\right).
$$
Indeed the correction coefficient before $z e^{-\rho x^2}$ is $0.196\Gamma(3/2)/(1+\rho)^{3/2}>0.102$. The code checks $P_{k-1}/10^5\le 2W(c^k)2^k\Gamma(1+k/2)/k!$ and $T(c^k)\le T_k/10^4$ by the binomial cosine expansion. For frequency $m>0$ the integrals are $2A-B,B-A/2$ with $A=\sin(2\pi m/3)/(m\pi)$ and $B=3(1-\cos(2\pi m/3))/(2m^2\pi^2)$. Truncating $\pi,\sqrt3$ at 15 decimals costs less than $10^{-12}$ by these formulas and binomial averaging. A lower bound for $\sqrt\pi$ is used for odd moments.

For $k\ge32$, $T(c^k)\le T(c^{18})<0.101$ by absolute values. Since $D(x)\ge10^{-5}x^8$ from $P_7$, Cauchy–Schwarz bounds the tail relative to $\int D f^2d\mu$ by
$$
10^5(0.101)\sum_{k\ge32}0.84^k (k-4)!/k! <1/3000
$$
using a geometric series.

**Finite block.** Majorize $d\mu/D$ by a measure $\nu$ as specified below. For any coefficients $s_i$, balance allows subtraction of any multiple of $h$ from $\sum_{i<32}s_i\sqrt{C_i}x^i$ before pairing with $f$. Cauchy–Schwarz followed by minimizing the squared norm in $L^2(\nu)$ gives the matrix
$$
G_{ij}=M_{i+j}-A_i A_j/B,\quad
M_i=\int x^i\,d\nu,\quad A_i=\int x^i h\,d\nu,\quad B=\int h^2\,d\nu.
$$
By Euclidean duality the required finite-block constant is at most the largest eigenvalue of $\sqrt C G\sqrt C$, with $C$ diagonal. This is similar to $GC$. The code majorizes its absolute entries and finds a positive vector mapped strictly below $0.999$ times itself, sufficient by the weighted sup norm. Adding the tail proves the claim.

## Verification

First attempt, no earlier filenames. The problem is open in the checkout with `lean_status: pending`, so there is no frozen Lean statement to check. I used the written jointly Gaussian question. I checked the marginal change of measure, the sign after integrating the cosine correction, empty or full arcs and the integrable endpoint $x=0$. No independent review.

Here is the Python 3 certificate. Each outer interval uses its left endpoint $L/10^4$ in the lower bound on $D/x$. On each width-$1/H$ panel in $[0,10]$, $\nu$ has constant density `b/Q` from the loop, using left endpoints for the polynomial and Gaussian density and the right endpoint for the correction. The function `lower` rounds down $R(1\pm t/2^{40})^{2^{40}}\le R e^{\pm t}$ by integer squaring. Beyond 10 use density $16e^{-x^2}$ since $D/x>1/8$. For $i\le62$ and $0\le\beta\le2(0.42)^2$, that tail contributes at most $10^{i-26}$ to the moment with factor $e^{\beta x^2}$, by the log derivative $\le-6$ there and $16e^{-64}/6<10^{-26}$.

On the compact interval, moments are integrated exactly for the step density then floored at scale $Q$. Horner evaluation through degree 95 of the exponential loses fewer than 1000 units at that scale by the geometric rounding bound with multiplier $\beta<0.36$. For $0\le t\le36$ the omitted fraction is at most $e^{-36}36^{96}/(96!(1-36/97))<10^{-13}$ by the ratio bound and monotonicity of $e^{-t}t^{96}$. Thus `hi` rounds safely upward. Each inner interval uses monotonicity of the unprojected moments in $\rho$ before subtracting. The run printed `passed`.

```python
from math import factorial as fac, comb, prod
from fractions import Fraction as F

H, N, Q = 1000, 32, 10**70
I = range(N)
P = [31953,25181,23965,16114,10392,5891,3135,1549,723,320,135,54,21,7,2]
T = [10000,3234,3337,2426,2242,1947,1798,1650,1544,1450,1374,1306,
     1248,1197,1151,1110,1074,1040,1009,981,955,931,908,888,868,850,
     832,816,801,786,772,759]
assert F(101,1000)*F(84,100)**N*10**5/prod(range(N-3,N+1))/F(16,100)<F(1,3000)
p=F(3141592653589793,10**15)
s=F(1732050807568877,10**15)
def angular(m):
    if not m: return F(1),F(0)
    a=[0,s/2,-s/2][m%3]/(m*p)
    b=(F(9,4)/(m*p)**2 if m%3 else 0)
    return 2*a-b,b-a/2
for k in I:
    t=w=F(0)
    for j in range(k+1):
        a,b=angular(abs(k-2*j))
        t+=comb(k,j)*a/2**k
        w+=comb(k,j)*b/2**k
    if k: assert t+F(1,10**12)<F(T[k],10000)
    if 1<=k<=len(P):
        g=F(1772453850905515,10**15)/2 if k%2 else F(1)
        for j in range(k,1,-2): g*=F(j,2)
        assert 2*(w-F(1,10**12))*2**k*g/fac(k)>F(P[k-1],100000)

R, S = 10**90, 2**40
def lower(n,d,sign):
    t = R + sign*n*R//(d*S)
    for _ in range(40):
        t=t*t//R
    return t
def moments(L):
    A = [0]*224
    for j in range(10*H):
        w = 0
        for c in reversed(P):
            w = c*(R//100000)+w*L*j//(10000*H)
        w += 102*lower(42*(j+1)**2,100*H**2,-1)//1000
        b = 2*Q*10000*R**2//(L*w*lower(j*j,H**2,1))+1
        a=b
        for i in range(len(A)):
            b *= j+1
            a *= j
            A[i] += b-a
    return [v//((i+1)*H**(i+1)) for i,v in enumerate(A)]
def run(L,U):
    M=moments(L)
    def E(i,z):
        v=0
        for k in reversed(range(96)):
            v=M[i+2*k]+v*z//(10**8*(k+1))
        return v
    def hi(t,i):
        return t+t//10**12+Q*10**i//10**26+10000
    def values(l):
        return [E(i,l*l) for i in I],E(0,2*l*l)
    a,b=values(L)
    for u in range(L+2,U+1,2):
        c,d=values(u)
        C=[F(T[i],10000*fac(i))*F(2*u,10000)**i for i in I]
        B=[[max(hi(M[i+j],i+j)-a[i]*a[j]//hi(d,0),
                hi(c[i],i)*hi(c[j],j)//b+1-M[i+j])
            *C[j].numerator//C[j].denominator+1 for j in I] for i in I]
        v=[1]*N
        for _ in range(18):
            y=[sum(s*t for s,t in zip(row,v)) for row in B]
            if all(1000*t<999*Q*s for s,t in zip(v,y)): break
            v=y
        else: raise ArithmeticError(u)
        a,b=c,d

for l,h in [(4000,4050),(4050,4100),(4100,4150),(4150,4170),(4170,4180),(4180,4200)]:
    run(l,h)
print("passed")
```

## Dead ends

The polynomial tail estimate loses summability at $2\rho>1$, and the finite block also needs a strict norm bound. Failure of this sufficient test would not give a competing partition. For four cells the planar argument loses its basis since dimension reduction allows three dimensions, and separate spherical caps cannot tile the sphere as the tetrahedral cells do. This attempt leaves $\rho>21/50$ for three cells and the general $q\ge4$ problem untreated.

## References

- Isaksson and Mossel, [Maximally stable Gaussian partitions with discrete applications](https://arxiv.org/pdf/0903.3362), Conjecture 1.4(i), including the joint normality assumption.
- [HT] Heilman and Tarter, [Three candidate plurality is stablest for small correlations](https://doi.org/10.1017/fms.2021.56), published Theorem 1.9.
- [H23] Heilman, [Three Candidate Plurality is Stablest for Correlations at most 1/10](https://www.stevenheilman.org/~heilman/papers/corthreev3.pdf), introduction and §6.
- [H26] Heilman, [Sharp Hardness for MAX-3-CUT and Quantum MAX-CUT](https://arxiv.org/pdf/2608.00333), Lemmas 8.2–8.3 and Appendix A. The comparison is with Theorem A.1. I did not rerun its certificate.
- I searched for “standard simplex conjecture” with “positive correlations”, “2/5”, “2026” and “counterexample”, and searched the checkout for simplex noise stability and plurality. The [Heilman–Mossel–Neeman abstract](https://arxiv.org/abs/1403.0885) concerns unequal volumes. The [van Rijn preprint abstract](https://hexagonmath.org/2611.01281v1) claims sufficiently small positive correlations for each fixed cell count. I found no larger explicit three-cell interval in the sources checked and make no priority claim.
