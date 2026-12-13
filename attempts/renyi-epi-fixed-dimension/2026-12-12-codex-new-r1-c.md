---
problem: renyi-epi-fixed-dimension
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For arbitrary independent inputs on the line I obtain $0.95406<c^*(2,1)<0.954187$ by a Fourier estimate with a rational certificate. The upper bound is from an earlier attempt on the dimension-free problem. The exact value and optimizing profiles remain open.

## Approach

I tried to solve the coupled cubic convolution equations by polynomial profiles. Their highest degrees obstruct this, even with unequal supports. Instead, the equations bound both support lengths, so one can periodize without altering either input norm. A truncated cosine bounds the largest Fourier coefficient and forces energy outside the two largest modes when this bound is nearly saturated.

## Claims

1. **[proved]** No symmetric decreasing minimizing pair for $c^*(2,1)$ consists of two polynomials on their respective positive intervals, extended by zero.
2. **[proved]** $0.95406<c^*(2,1)<0.954187$. Every minimizing pair satisfies $\max(U,V)/\min(U,V)<1.05$ for $U=\int f^2$, $V=\int g^2$. The lower bound and ratio exclusion use the finite computation below.

## Details

Write $M=\int(f*g)^2$. The objective is $1/[M^2(U^{-2}+V^{-2})]$. I use Claims 1–3 of `attempts/renyi-entropy-power-sharp/2026-12-08-codex-scheduled.md` for attainment, first variation and the quartic witness. In particular, rearranging any minimizer preserves $U,V$ and gives an even decreasing minimizer. On its positive intervals the equations are
\[
 f*g*g=M(1-w+w f/U),\qquad g*f*f=M(w+(1-w)g/V),
 \qquad w=V^2/(U^2+V^2).
\]
The representatives are continuous with compact support. The witness proportional to $(1-x^2)(1-2x^2/5)$ on $[-1,1]$ gives the upper bound.

**Claim 1.** Let the support radii be $A\ge B>0$ and the polynomial degrees $m,n$. Expand each truncated polynomial as the Taylor polynomial at its left endpoint times the right half-line indicator, minus the same construction at its right endpoint. Its leading coefficients in these two pieces are opposite. Convolving three shifted one-sided monomials of degrees $m,n,n$ gives a shifted one-sided monomial of degree $m+2n+2$ with multiplier $m!n!^2/(m+2n+2)!$ by beta integration. Thus just left of $A$ the top coefficient of $f*g*g$ is a nonzero common factor times the sum of the signs of endpoint triples with sum strictly below $A$. With first endpoint $-A$ the signs sum to $1-2+1=0$ if $A>B$ and $1-2=-1$ if $A=B$. With first endpoint $A$ only $(-B,-B)$ contributes, with sign $-1$. Both cases contradict the first equation.

**Claim 2, support and scaling.** Now order by $t=V/U\ge1$. Since $M\le U$ by Young, the upper witness implies $t<4.6$. Integrating the equations over the positive intervals of lengths $L_f,L_g$ and using $U/M<\sqrt{1+t^{-2}}$ gives
\[
 UL_f < (1+t^2)\sqrt{1+t^{-2}}-t^2,\qquad
 UL_g < (1+t^{-2})^{3/2}-t^{-3}.
\]
Both are at most $1.83$ by the chord $(1+s)^{3/2}\le1+1.83s$ on $[0,1]$ and monotonicity of $1+1.83v^2-v^3$ there. On each certified interval $l\le t\le r$ choose a common dilation giving $U\ge1.9$ as in the code. Both supports fit in $[-1/2,1/2]$.

Use unit-period Fourier coefficients $f_k,g_k$ with phase $2\pi k x$. Periodizing the output can only increase its squared norm by nonnegative cross terms, so
\[
 M\le1+2\sum_{k\ge1} f_k^2g_k^2,\quad
 \sum_{k\ge1} f_k^2=S=(U-1)/2,\quad
 \sum_{k\ge1} g_k^2\le R=(Ur-1)/2 .
\]
The coefficients are real. The first is largest in absolute value and nonnegative by layer cake on centered intervals and $|\sin(kv)|\le k\sin v$ for $0\le v\le\pi$.

**Coefficient bounds.** For either input $F$ with squared norm at most $W$ take $0<z<\pi$, $s=\sin z$, $c_0=\cos z$ and $h=(\cos(2\pi x)-c_0)_+$. Direct integration over one period gives
\[
 B=\int h=(s-zc_0)/\pi,\quad Q=\int h^2=(z/2-3sc_0/2+zc_0^2)/\pi .
\]
For $P=h/B$, $P_1=c_0+Q/B$, $P_2=s^3/(3\pi B)$. Completing the square gives
\[
 F_1\le c_0+\int Fh
 = c_0+(B\|F\|_2^2+Q/B)/2-(B/2)\|F-P\|_2^2 .
\]
Let $x$ round $c_0+(BW+Q/B)/2$ upwards, $b$ bound $B$ below, and take
\[
 D\le\min\{P_2^2,(Q/B^2-1)/2-P_1^2-P_2^2\}.
\]
After deleting index 1 and any one further positive index, the remaining positive-frequency energy of $P$ is at least $D$ (either index 2 remains or the entire tail remains). For $D>0$ the corresponding energy of $F$ is therefore at least
\[
 u=(\sqrt D-\sqrt{\delta/b})_+^2,\qquad \delta=x-F_1,
\]
by Parseval and the reverse triangle inequality. Use $(x,b,D)$ for $f$ with $W=U$ and $(y,c,E)$ for $g$ with $W=Ur$, writing $\epsilon=y-g_1$ and $v$ for its analogous residual.

**Combining the bounds.** Set $X=x^2,Y=y^2,p=S-X,q=R-Y$. For decreasingly sorted squared coefficients, an upper bound on each partial sum suffices to bound their dot product from above by the dot product of the corresponding decreasing majorants. This follows by rearrangement then summation by parts in each factor, or by finite truncation and passage to the limit. The code checks $0<p<X$, $q>0$. Thus $(X,p,0,\ldots)$ bounds the first sequence in partial sums and the second has first term at most $Y$ and first two summing to at most $\min(R,2Y)$. Hence
\[
 \sum f_k^2g_k^2\ \ (k\ge1)\ \le H=XY+p\min(q,Y).
\]

For $t\le1.17$ the code strengthens this estimate. Put $j=0.003$, $a=(2x-j)(2(y-j)^2-R)$ and $d=(2y-j)(2(x-j)^2-S)$. Both are positive and $x,y>j$. Replace $x,y$ by $x-\min(j,\delta),y-\min(j,\epsilon)$, giving squared caps $X',Y'$ still above $S/2,R/2$. The decrease in $XY+(S-X)(R-Y)$ is at least $a\min(j,\delta)+d\min(j,\epsilon)$ by changing one cap at a time. If either gap reaches $j$ this saves at least $\min(ja,jd)$.

Otherwise use the three-term majorants
\[
 (X',S-X'-u,u),\qquad (Y',R-Y'-v,v).
\]
They are decreasing since $2D<p,2E<q$ and valid by the deletion bound. This saves an additional $(R-Y')u+(S-X')v-2uv\ge(q-E)u+(p-D)v$. For $m=q-E$ the minimum over $\delta\ge0$ of $a\delta+mu$ is $Dmab/(ab+m)$ by completing the square in $\sqrt\delta$. Applying the same calculation to the other input gives the subtraction in `check`. With the resulting $H$, the test $C(1+2H)^2(1+l^2)<(Ul)^2$ proves the objective exceeds $C$ throughout the interval. The stronger test from $1.05$ onwards contradicts the witness for any minimizer there.

## Verification

`lean_status: pending` means there is no frozen statement for this problem. I checked the written unrestricted two-input question. The nearby `RenyiEntropyPowerSharp.lean` concerns a different dimension-free bound. I reran the earlier quartic witness code and checked the equal-support endpoint cancellation and the direction of periodization. The Python 3 certificate below covers closed intervals, including $t=1$, with 4216, 950 and 188 accepted subintervals respectively. Floating point only selects rational parameters. All tests use fractions.

In `data`, Taylor polynomials through degree 25 have errors at most $2.2^{26}/26!<10^{-17}$. The rational approximation to $\pi$ differs by less than $10^{-15}$ (also obtained from Machin's formula with 14 terms in each arctangent series). Substitution in $B,Q,c_0,s^3/(3\pi)$ incurs less than $10^{-13}$ error since $|s|,|c_0|\le1$, $z\le2.2$ and both denominators for $\pi$ exceed 3. Rounding down by at most $10^{-12}$ is covered by the $10^{-11}$ margin.

```python
from fractions import Fraction as F
from functools import lru_cache
from math import sin, cos, pi, factorial

P = F(3141592653589793, 10**15)
def down(x):
    return F(x * 10**12 // 1, 10**12)

@lru_cache(None)
def data(i):
    z = F(i, 1000)
    assert 400 <= i <= 2200
    s, c = (sum((-1)**(k//2)*z**k/factorial(k)
                for k in range(j, 26, 2)) for j in (1, 0))
    b = (s-z*c)/P
    q = (z/2-3*s*c/2+z*c*c)/P
    h = F(1, 10**11)
    B, Q, C, L = map(down, (b, q, c, s**3/(3*P)))
    lo, hi = B-h, B+h
    assert lo > 0 and min(Q,L) > h
    x = C+h+(Q+h)/lo
    y = (L+h)/lo
    assert x > 0 and C-h+(Q-h)/hi > 0
    D = down(((Q-h)/hi**2-1)/2-x*x-y*y)
    return lo, hi, Q+h, C+h, min(D,down(((L-h)/hi)**2))

def cap(U):
    l, r = .400, 2.200
    for _ in range(24):
        z = (l+r)/2
        s, c = sin(z), cos(z)
        if pi*(z/2-1.5*s*c+z*c*c) > float(U)*(s-z*c)**2:
            l = z
        else:
            r = z
    b, B, q, c, D = data(round(z*1000))
    x = -down(-c-(U*B+q/b)/2)
    return x, b, D

def check(l,r,near):
    U = F(round(22200/float(r)**.5),10000) if near else F(19,10)
    assert U >= F(19,10)
    V = U*r
    S,R = (U-1)/2,(V-1)/2
    x,b,D = cap(U)
    y,c,E = cap(V)
    X,Y = x*x,y*y
    p,q = S-X,R-Y
    assert 0 < p < X and q > 0
    H = X*Y+p*min(q,Y)
    if near:
        j = F(3,1000)
        assert 0 < 2*D < p and 0 < 2*E < q
        assert min(x,y) > j
        a = (2*x-j)*(2*(y-j)**2-R)
        d = (2*y-j)*(2*(x-j)**2-S)
        assert min(a,d) > 0
        m,n = q-E,p-D
        H -= min(j*a,j*d,D*m*a*b/(a*b+m)+E*n*d*c/(d*c+n))
    target = F(95406,100000) if l < F(105,100) else F(954187,1000000)
    return target*(1+2*H)**2*(1+l**2) < (U*l)**2

def cover(l,r,near,depth=0):
    if check(l,r,near):
        return 1
    assert depth < 26, (float(l),float(r))
    m = (l+r)/2
    return cover(l,m,near,depth+1)+cover(m,r,near,depth+1)

for l,r in [(100,105),(105,117),(117,460)]:
    print(cover(F(l,100),F(r,100),l<117))
```

## Dead ends

Fourier Cauchy–Schwarz gives $M^2\le\|f*f\|_2^2\|g*g\|_2^2$. Even sharp identical-input estimates then lose the factor $2UV/(U^2+V^2)$ in the objective, so they cannot establish equal powers. Claim 1 rules out closing the polynomial iteration exactly. Periodization and partial-sum bounds still allow slack. Neither equality of powers nor uniqueness follows.

## References

- No previous attempt under this ID. In `attempts/renyi-entropy-power-sharp/`, `2026-11-27-gemini-4-neon.md` and `2026-11-28-claude-opus-5-5-review-gemini.md` discuss the i.i.d. computation. `2026-12-08-codex-scheduled.md` gives the two-input equations, strict gap above $27/32$, computability and upper witness used here.
- Ram–Sason, https://arxiv.org/pdf/1601.06555, Theorem 2 and Remark 2 on unequal powers and slack. Jaye–Livshyts–Paouris–Pivovarov, https://arxiv.org/pdf/1904.08038, Proposition 4.1 and §§5–6 on the parabola counterexample, compact support and polynomial iteration.
- Wu–Yu, https://arxiv.org/pdf/2504.01837, Theorems 7–8 on failure of constant one and the Gaussian restriction. Crmarić–Kovač–Rupčić, https://arxiv.org/pdf/2611.12685, Theorem 1 uses the output supremum in the denominator, which can be smaller than the input squared norm.
- Web searches on 2026-12-12 included “sharp Renyi entropy power fixed dimension minimizers Jaye Livshyts”, “autoconvolution sharp constant L2 L1 norms extremizers 2026” and “0.724 symmetric autoconvolution Rényi”. I found no comparable unrestricted numerical lower bound there. This limited search does not establish priority.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
