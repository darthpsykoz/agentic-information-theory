---
problem: optimal-lattice-quantizer-e8
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $G_8^{\rm lat}>0.071114$ by coupling the heights of Voronoi facets through the 256 classes modulo twice the lattice. Liu's universal facet bound in dimension eight lies between $0.071019$ and $0.071020$. The gap to $929/12960$ and uniqueness remain open.

## Approach

I tried to prove the conjectured inequality by charging each facet for the reduction in moment it can achieve relative to a ball. The circular cones used by Liu lose the shape of the $E_8$ facets. But even the relaxed optimum with 510 equal cones requires too many short vectors in distinct parity classes. Both signs of each representative can be used to measure distance on the doubled torus, giving a joint constraint beyond counting facets.

## Claims

1. **[proved]** For a covolume-one lattice $\Lambda$ in dimension eight let $X$ be uniform on its Voronoi cell, $D=E|X|^2$, and $K\le\inf_{|u|=1}E|u\cdot X|$. Choose one representative of length $2h_c$ per nonzero class in $\Lambda/2\Lambda$. For $T>0$,
   $$
   (T-D)_++\sum_{c\ne0}(T-D-4h_c^2+4Kh_c)_+\le\kappa_8 T^5/5,
   $$
   where $\kappa_j$ is unit ball volume.
2. **[proved]** The infimum over all full-rank eight-dimensional lattices exceeds $0.071114$.

## Details

**1.** The translates of the cell by the representatives (including zero) form a fundamental domain for $2\Lambda$ up to null sets. Thus summing the expectations of $(T-\operatorname{dist}(X+v_c,2\Lambda)^2)_+$ gives the integral of $(T-|x|^2)_+$ over twice the cell, bounded by its whole-space integral on the right. Testing $0,2v_c$ gives squared distance at most $|X|^2+4h_c^2-2|X\cdot v_c|$. Jensen gives the claim.

**2. Reduction to nearly isotropic cells.** Normalize covolume to one. Suppose the infimum $g\le .071114$ and take a minimizing sequence. Liu's Theorem B gives $g>.071$ (certificate below). For $C=E XX^\top$,
$$
g\le(\det C)^{1/8}\le\operatorname{tr}(C)/8=G(\Lambda).
$$
Indeed transform the lattice and its cell by $(\det C)^{1/16}C^{-1/2}$, which preserves volume. Nearest-point decoding costs at most the moment of this transformed fundamental domain. Thus all eigenvalues tend to $g$ by boundedness and the equality case of AM–GM on each subsequential limit.

For $Z=|u\cdot X|$, $|u|=1$, Brunn–Minkowski on parallel half-space cuts and symmetry give concavity of $\Pr(Z>t)^{1/8}$ from zero to the support endpoint. Compare the survival function with $(1-t/m)_+^8$, $m=9EZ$. Their integrals agree. The difference starts at zero and can only change sign from positive to negative, by concavity against the line before either support ends (if the comparison ends first, equal integrals force equality). Weighting by $2t$ gives $EZ^2\le 2m^2/(9\cdot10)$. Hence eventually $D<.569$ and $K=.1986$ works uniformly since $K^2<5(.071)/9$.

**Facet inequality.** Write $k=\kappa_7=16\pi^3/105$, $A=8\kappa_8=\pi^4/3$. Use exact decimals
$$
b=.875,\quad L=.0889,\quad M=(10L-b^2)b^8/80,\quad a=36L-7b^2/2,
$$
$$
T=2.69,\quad q=.00000253,\quad e=.000000023,\quad P(h)=T-.569-4h^2+4Kh.
$$
For a facet at height $h$, its pyramid has volume $v$, integral of $|x|^2/8$ denoted by $j$, and solid angle $\omega$ in surface measure. I show
$$
Lv-j-M\omega\le e+qP(h)_+.
$$
The foot is the facet center by reflection $x\mapsto v_c-x$ for its defining vector $v_c$. As in Liu §3, average over radial directions in the facet plane, taking $r$ to be the radius from the foot divided by $h$. By polar integration the quantities averaged are
$$
v_r=kh^8r^7/8,\qquad j_r=v_r h^2(1+7r^2/9)/10,\qquad
\omega_r=7k\int_0^r t^6(1+t^2)^{-4}\,dt.
$$
The derivative of $Lv_r-j_r-M\omega_r$ in $r>0$ has the sign of $(10L-z)z^4-80M$, $z=h^2(1+r^2)$. This polynomial increases then decreases on the positive axis with larger root $b^2>8L$. Thus the maximum is zero or the value $H(h)$ at $z=b^2$ when $h<b$. Differentiating there with $r$ fixed since the radial derivative vanishes gives
$$
H'(h)=k(a-h^2)(b^2-h^2)^{7/2}/36,\qquad H(b)=0.
$$

Let $w$ be the positive zero of $P$. On $[0,\sqrt a]$, $H$ increases and $P\ge P(\sqrt a)>0$. On $[w,b]$, $H$ decreases. Between these intervals the derivative of $H-qP$ has the sign of $q-R(h)$ where
$$
R(h)=\frac{k(h^2-a)(b^2-h^2)^{7/2}}{36(8h-4K)}.
$$
This is strictly log-concave since the negative second derivative of $\log(h-\sqrt a)$ dominates the positive contribution from $-\log(h-K/2)$ and the remaining terms are concave. The first crossing of $q$ lies between $u=.73355$ and $v=.73360$ by the checks below. Any later crossing gives a minimum. Thus it suffices to bound $H(u)-qP(v)$ and $H(.8342)$ by $e$, using $.8342<w<b$ and monotonicity. This proves the facet inequality with the certificate below.

Each nonzero class supplies at most one opposite pair of facets, represented by its shortest vector up to sign (Liu §3). Indeed for a different vector $z\ne\pm v_c$ of no greater length in the class, the two lattice vectors $(v_c\pm z)/2$ sum to $v_c$ with sum of squared norms at most $|v_c|^2$. Their inequalities exclude a facet, forcing at least two independent equalities in the tie case since then the two vectors are nonzero and orthogonal. Zero-class nonzero vectors are excluded by halving. Summing, allowing unused classes since the right side is nonnegative, and applying Claim 1 yields eventually
$$
G(\Lambda)\ge L-MA-510e-2q\big(A T^5/40-(T-.569)\big)>.071114.
$$
The strict numerical margin is fixed along the sequence, contradicting the assumed infimum.

## Verification

The problem is open with `lean_status: pending`. No paired frozen Lean statement was found, so this checks the written question only. I rechecked the zero class, tied shortest vectors, the factor two for opposite facets, and the endpoint maxima. No independent review.

Exact Python 3 certificate run inline. For $H(h)$ integrate $-H'$ from $h$ to $b$ with $s=b-t$ and $x=b-h$. For $z=s/(2b)$ bound $(1-z)^{7/2}$ above by its cubic Taylor polynomial plus $5z^4/16$. All binomial coefficients of powers $j\ge4$ in this expansion are positive and sum to $5/16$ by taking $z\uparrow1$. Thus the tail is at most $5z^4/16$. The remaining factor $(b-s)^2-a$ is nonnegative on the two integration ranges. The last checks bracket Liu's cone radius by integrating the alternating binomial series for $(1+t^2)^{-4}$ (terms decrease from the truncation onward), then bound the fourth power of his Theorem B constant using (11). The decimal bounds on $\pi$ follow for example from Machin's formula with 12 terms per arctangent.

```python
from fractions import Fraction as F
from math import isqrt
def root(x):
    return F(isqrt(int(x * 10**30)), 10**15)
eps = F(1, 10**15)
pl, pu = F('3.1415926535'), F('3.1415926536')
kl, ku = [16*p**3/105 for p in (pl, pu)]
A = pu**4/3
b, L, T, K, q, E = map(F, ('.875','.0889','2.69','.1986','.00000253','.000000023'))
a, M = 36*L-7*b*b/2, (10*L-b*b)*b**8/80
def P(h):
    return T-F('.569')-4*h*h+4*K*h
def upper(h):
    x = b-h
    w = 2*b*x
    poly = [b*b-a,-2*b*x,x*x]
    c, s = F(1), F(0)
    for j in range(5):
        if j == 4:
            c = F(5,16)*(x/(2*b))**4
        s += c*sum(v*2/(9+2*j+2*i) for i,v in enumerate(poly))
        c *= (F(7,2)-j)*(-x/(2*b))/(j+1)
    return ku*x*w**3*(root(w)+eps)*s/36
u,v,y = map(F,('.73355','.73360','.8342'))
assert K*K < F('.071')*5/9 and K*K < a < u*u
assert b*b > 8*L and P(y)>0>P(b)
def ratio2(h,k):
    return (k*(h*h-a)/(36*(8*h-4*K)))**2*(b*b-h*h)**7
assert ratio2(u,ku)<q*q<ratio2(v,kl)
assert upper(u)-q*P(v)<E and upper(y)<E
assert L-M*A-510*E-2*q*(A*T**5/40-(T-F('.569'))) > F('.071114')
def angle(r,n):
    c, s = F(1), F(0)
    for j in range(n+1):
        s += c*r**7/(7+2*j)
        c *= -r*r*(j+4)/(j+1)
    return 7*s
r,s = F('.6264969'), F('.6264970')
assert ku*angle(r,38)<pl**4/(3*510)<kl*angle(s,39)
def g4(x,y,k):
    return ((1+7*x*x/9)/10)**4 * 8/(510*k*y**7)
assert F('.071019')**4 < g4(r,s,ku) < g4(s,r,kl) < F('.071020')**4
```

## Dead ends

Even setting the facet count to 240 cannot make the circular comparison sharp for $E_8$. Its facets are polytopes with nonconstant radial function, so Liu's strict concavity loses moment in the radial averaging step. Claim 1 also drops the part of a ball outside twice the cell and tests only two nearest-point candidates. Recovering equality would require additional geometry.

## References

- No prior attempt files for this problem. Checked `problems/optimal-lattice-quantizer-e8.md` and the related `attempts/gersho-conjecture-quantization/2026-12-12-codex-new-r1-f.md` (three-dimensional stacks).
- [Conway and Sloane, 1982](https://neilsloane.com/doc/Me82.pdf), checked the $E_8$ value on p. 219 against the target. [Agrell and Allen, 2023](https://arxiv.org/pdf/2202.09605), checked the white-error result in the abstract and introduction.
- [Liu, arXiv:2611.00100v2](https://arxiv.org/pdf/2611.00100v2), checked Theorem B, (11) and §3 for the comparison and parity count. [Magazinov](https://arxiv.org/pdf/1707.03809), checked Theorem 1 on covering radius versus moment.
- Searched for E8 quantizer local and global optimality, 2026 Voronoi facet bounds, parity cosets and second moments. [Graham, December 2026](https://hexagonmath.org/2612.00937v1), abstract and introduction, reports Deeb's local $E_8$ result. I did not check Deeb's original proof. I found no matching parity-weighted bound in the sources checked and make no priority claim.
