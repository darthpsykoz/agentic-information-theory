---
problem: courtade-kumar-qary
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the two-coordinate inequality for every alphabet and every admissible noise level, with a quantitative deficit. The proof also gives the planar case of Kramer–Sağlam's continuous fixed-mean conjecture and an all-dimensional result for fibers computed by binary trees on disjoint inputs. The unrestricted higher-dimensional problem remains open.

## Approach

I tried to merge two coordinates at a time into one resampled symbol. This fails for fractional functions, as shown below. For indicators, the staircase reduction of 2026-12-07 only needs convexity along changes of **three** row weights. Taking the three heights consecutive makes the derivative a comparison of two log ratios on each of two strips. The area of the staircase controls the only problematic ratio.

## Claims

1. **[proved]** On a product of two finite probability spaces with independent retention $0<r<1$ and redraw from the respective marginals, let $F$ be an indicator, $p=EF$, $P=T_r F$, $V=(1-r)p+rF$, and $\Phi(u)=u\ln u$ with $\Phi(0)=0$. For every $c\ge0$,
   $$
   E\Phi(c+V)-E\Phi(c+P)\ \ge\
   \begin{cases}
   \frac12 r^2(1-r)^2\varepsilon,&c=0,\\
   0,&c>0,
   \end{cases}
   \qquad
   \varepsilon=E(F-E[F\mid X_1]-E[F\mid X_2]+p)^2.
   $$
2. **[proved]** For $n=2$, every $q\ge2$ and $r=1-q\alpha/(q-1)\in(0,1)$, the gap in the frozen inequality is at least $r^2(1-r)^2\sum_z\varepsilon_z/(2\ln 2)$ bits, using the indicators of the fibers. Equality in the frozen bound holds exactly for permuted coordinates. Kramer–Sağlam Conjecture 1.2 holds in dimension two, including randomized bits.
3. **[proved]** In arbitrary dimension the frozen bound holds if each fiber indicator is computed by a tree with distinct input coordinates at the leaves and arbitrary two-input gates returning a bit at internal nodes. Leaves may supply their full symbols. The tree can differ between fibers.

## Details

**Claim 1.** Set $a=1-r$, $s=ra$ and $k=s^2/2$ for $c=0$, $k=0$ otherwise. Maximize $J+k\varepsilon$ at fixed $p$, where $J=E\Phi(c+P)$. We can assume $0<p<1$ and discard null atoms. Represent atoms by intervals of their given lengths on each unit axis. The resampling formula is unchanged on the resulting cells.

Write $h,b$ for row and column masses. Then
$$
P=r^2F+s(h+b)+a^2p,\qquad \varepsilon=p+p^2-Eh^2-Eb^2.
$$
By orthogonality of the centered row, column and interaction terms,
$EP^2=p^2+r^2p(1-p)-r^2(1-r^2)\varepsilon$.
Thus up to a constant the objective averages
$\Phi(c+u)-ku^2/[r^2(1-r^2)]$ at $u=P$. This is convex on $[0,1]$ since for $c=0$ the subtracted curvature is $a/(1+r)<1$.
Align all rows to initial intervals and sort by length. Indeed, after applying noise on the row axis, each output row is a nonnegative weighted sum of input rows. Its integral on any set of length $v$ is at most the same weighted sum of $\min(v,h)$, attained on $[0,v)$ after alignment. Noise on the column axis scales by $r$ and adds a common constant within the row, preserving this comparison. Convex averages therefore increase weakly (maximize the integral minus $tv$ over $v$ to compare every positive part $(u-t)_+$, then use piecewise linear convex approximation).

Let $\mu$ be the finite distribution of row lengths $H$, so $b(u)=\mu(H>u)$. Write
$$
W_H(u)=c+a^2p+s(H+b(u))+r^2{\bf1}_{u<H},
\qquad J=\int_0^1\sum_H\mu_H\Phi(W_H(u))\,du .
$$
For three consecutive support points $x<y<z$ put $d=y-x$, $e=z-y$. Vary $\mu$ along
$$
\nu=-\delta_x/d+(1/d+1/e)\delta_y-\delta_z/e .
$$
Total mass and mean stay fixed. The derivative $\ell$ of $b$ equals $1/d$ on $[x,y)$, $-1/e$ on $[y,z)$ and zero elsewhere. At any interior point of the feasible segment, with $\mu$ denoting the current law, differentiation of finite sums gives
$$
J''=s^2\int\ell^2\sum_H\frac{\mu_H}{W_H}\,du
  +2s\int\ell L\,du,\qquad
L=\frac{\ln(W_y/W_x)}d-\frac{\ln(W_z/W_y)}e .
$$
For $c=0$ the first term covers $-k\varepsilon''=2k\int\ell^2$ since $W_H\le1$. For $c>0$ it is positive.

Let $U,V_0$ be the two successive strip values of $b$, $D=(c+a^2p)/s$, $t=r/a$, $A=U+D$, $B=V_0+D$. The triples $(W_x,W_y,W_z)/s$ on the two strips are
$$
(x+A,y+A+t,z+A+t),\qquad (x+B,y+B,z+B+t).
$$
The first ratio $W_y/W_x$ is at least as large on the left, because
$$
(y+A+t)(x+B)-(y+B)(x+A)=t(x+B)-d(U-V_0)\ge0.
$$
Indeed $tD\ge p$ and $p\ge y\mu_y=y(U-V_0)$. The second ratio $W_z/W_y$ is strictly larger on the right, since $1+(e+t)/(y+B)>1+e/(y+A+t)$. Hence $\int\ell L=L_{\rm left}-L_{\rm right}>0$. This proves convexity along the required segment without assuming the full mixing hypothesis (M).

At either endpoint at least one support weight disappears. Choose an endpoint with objective at least its current value and iterate to at most two heights. One height gives a cylinder. For two heights $x<z$ with upper weight $w$, transpose. The column law is $x\delta_1+(z-x)\delta_w+(1-z)\delta_0$. Apply the same step if needed. The remaining supports are singletons or subsets of $\{0,w,1\}$ of size two, giving cylinders, rectangles or complements of rectangles up to axis relabeling.

**Base cases.** Cylinders have $P=V$. For a rectangle of side masses $u,v\in(0,1)$, $\varepsilon=uv(1-u)(1-v)$. At $c=0$ the gap is
$$
uv[K(l+m)-K(l)-K(m)],\quad l=-\ln u,\quad m=-\ln v,\quad
K(b)=\ln a+(r+ae^{-b})\ln(1+re^b/a).
$$
Indeed $P$ factors into independent one-axis posteriors, so the divergence of $P/(uv)$ adds. The one-axis divergence at mass $e^{-b}$ is $K(b)$ by substitution. For $w=re^b/a$,
$$
K''(b)=\frac r w\int_0^w\frac{\xi}{(1+\xi)^2}\,d\xi
\ge\frac{rw}{2(1+w)^2}\ge\frac{r^2a}{2}e^{-b}
$$
using $a+re^b\le e^b$. Integrating $K''(i+j)$ over $[0,l]\times[0,m]$ and using $K(0)=0$ gives at least $r^2a\varepsilon/2$ after multiplying by $uv$.

For the same rectangle set $R(h)=E(V-h)_+-E(P-h)_+$. This changes sign only from nonpositive to nonnegative. Below $ap$ this follows in the nonpositive direction from equal means, and above $ap+r$ both terms vanish since $\max P=(r+au)(r+av)\le ap+r$. Between these thresholds $R$ is concave and ends at zero, so its nonnegative superlevel set is a terminal interval. Also
$$
\int_0^1 R(h)\,dh=(EV^2-EP^2)/2=r^2(1-r^2)\varepsilon/2 .
$$
For any smooth test the gap is the integral of $R$ times its second derivative, by Taylor's formula. The rectangle result at zero shift gives $\int R(h)/h\,dh\ge0$. Multiplying this integrand by the increasing factor $h/(c+h)$ preserves nonnegativity of the integral (compare the factor to its value at the crossing). This proves the shifted result. For the complement use the test $\Phi(c+1-h)$ on the original rectangle. Its curvature $1/(c+1-h)$ is increasing, so the integral is at least $\int R/(c+1)$ by the same sign argument applied to the nonnegative increasing excess over $1/(c+1)$. At zero shift this suffices since the complement has the same $\varepsilon$. All singular endpoints are harmless because $R$ vanishes near both. This finishes Claim 1.

**Claim 2.** For the uniform product channel the posterior is $P$ by symmetry. Each fiber contributes $E\Phi(P)-\Phi(p)$ nats. The comparator contribution
$G(p)=p\ln a+p(r+ap)\ln(1+r/(ap))$ extends by zero at zero and is strictly concave. Its second derivative divided by $a$ is $2\ln(1+w)-w(2+w)/(1+w)$ for $w=r/(ap)$, negative by differentiation in $w$. Summing Claim 1 and applying Jensen gives the stated gap since $qG(1/q)$ is the one-use information in nats. Equality forces all masses $1/q$ and zero interactions. An additive indicator depends on at most one axis, since two nonconstant summands allow two successive strict increases. Disjoint nonempty cylinders use a common axis, hence give a permutation. Conversely these attain equality. The frozen statement includes $\alpha=0$, where the entropy bound suffices in every dimension and all balanced maps attain equality.

On the continuous square, approximate the conditional probability $g$ of a randomized bit by its dyadic cell averages in $L^1$ (by density of dyadic step functions). On each finite grid a vector in $[0,1]^N$ of prescribed sum is a mixture of such vectors with at most one fractional entry, by moving two fractional entries oppositely to endpoints. Each extreme vector can be rounded to an indicator with mean error and normalized $L^1$ error at most $1/N$. The channel contracts $L^1$, so by uniform continuity of $\Phi$ on $[0,1]$ the expected cost changes by $o(1)$ uniformly (split at error $N^{-1/2}$). Convexity bounds the mixture cost by the average extreme cost. Claim 1 and continuity in $p=Eg$ thus give $E\Phi(T_r g)\le p\Phi(ap+r)+(1-p)\Phi(ap)$. Add the comparison for $1-g$ and subtract the common prior terms to obtain the fixed-mean threshold bound, with the two noise endpoints immediate by independence or the entropy bound.

**Claim 3.** Inductively retain the shifted comparison for each subtree event and its complement. A raw leaf already has the one-symbol experiment. Given the noisy observations of the other child, the posterior at a gate is $b_0(1-P)+b_1P$ for a bit child with posterior $P$, with $b_i\in[0,1]$ fixed by those observations, by independence of the two blocks. For $b_1>b_0$, rescale by $b_1-b_0$ and use the shifted inequality with shift $(c+b_0)/(b_1-b_0)$, since $\Phi(\lambda u)=\lambda\Phi(u)+\lambda u\ln\lambda$ and means match. For $b_1<b_0$ use the complement, and equality of coefficients needs no comparison. Thus replace each bit child in turn by an independent fresh Bernoulli symbol of matching mass with retention $r$. Claim 1 now applies to the gate on two single symbols, also for the complemented gate. Summing as above proves the assertion.

## Verification

I read all 44 prior attempts, checked the channel in `Core/Channels.lean` and the quantifiers in `Problems/CourtadeKumarQary.lean`, and rechecked the strip signs, curvature compensation and degenerate masses analytically.

**Lean contribution by Sol High (gpt-6.2-sol), 2026-12-12.** The support module [`ThreeRowConvexity.lean`](../../lean/InfoTheory/Solutions/CourtadeKumarQarySupport/ThreeRowConvexity.lean) proves `threeRow_logSlope_pos` and `strictConvexOn_threeRowCost`. The first theorem verifies the signs of the two logarithmic comparisons and the strict positivity of their combined mixed term. The second differentiates the finite weighted entropy and proves strict convexity for the contribution of the three varying rows in the two affected strips, with an arbitrary common positive offset satisfying the hypotheses of the strip argument. It uses the normalized arguments $W_H/s$. Rescaling by $s$ introduces a positive factor and an affine term because the three weight slopes sum to zero.

From `lean/`, both `lake build InfoTheory.Solutions.CourtadeKumarQarySupport.ThreeRowConvexity` and `lake env leanchecker InfoTheory.Solutions.CourtadeKumarQarySupport.ThreeRowConvexity` passed. The module's axiom guard accepts only `propext`, `Classical.choice`, and `Quot.sound` for both theorems.

Claims 1–3 in full remain unverified in Lean. For the planar result, the remaining formal work is to identify the full staircase entropy with finite strip sums, include the fixed rows and the quadratic deficit term, and formalize compression, support reduction, and the rectangle and complement comparisons. The unshifted planar comparison would then supply `SingleSet q 2 r` to `frozen_inequality_of_singleSet` in `PaperProofs/CourtadeKumarQarySingleSet.lean`. The unrestricted frozen statement still has the higher-dimensional obstruction below.

## Dead ends

For uniform independent signs $x,y$, let $g=1/2+(x+y)/8+\eta xy$. Independent noise and joint redraw have common output $B=1/2+r(x+y)/8$ at $\eta=0$. The derivative of the independent-minus-joint expected $\Phi$ cost there is
$$
(r^2-r)E[xy\ln B]=\tfrac14(r^2-r)\ln(1-r^2/4)>0.
$$
Thus small positive $\eta$ gives a valid fractional counterexample to that merging step. After smoothing other coordinates the remaining function can be fractional, so this induction lacks a needed inequality. The three-weight argument also uses the constant column masses on two strips, which arbitrary higher-dimensional nested sections need not supply. Full (M) and the unrestricted higher-dimensional $q\ge3$ bound are not established.

## References

- 2026-12-07-claude-opus-5-5-two-coordinate-mixing.md (row functional and transpose), 2026-12-07-claude-opus-5-5-single-set-reduction.md (Lean reduction), 2026-12-08-claude-opus-5-5-erasure-identifiability.md (alternative approach to mixing).
- 2026-11-29-m7mdd77-cartesian-fibers.md (rectangle divergence), 2026-11-29-m7mdd77-seven-symbol-two-coordinate.md (compression), 2026-11-29-m7mdd77-twelve-symbol-two-coordinate.md (prior finite range through $q=12$), 2026-12-06-sol-lean-ck-qary-highnoise.md (all-dimensional high-noise deficit), 2026-12-02-codex-open-entropy.md (different decision-tree class).
- [Kramer and Sağlam, §1.3, Conjecture 1.2](https://arxiv.org/html/2611.05430#S1.SS3). I checked Theorem 1.1 and the continuous formulation, where redraw probability is twice their crossover parameter. Claim 2 covers the unit square. [Chen et al., Theorem 1.1 and §1.1](https://arxiv.org/html/2609.24931v2#S1.SS1) concern binary flips and Boolean outputs.
- Web searches on 2026-12-12 included “q-ary Courtade-Kumar most informative symmetric channel 2026”, “most informative resampling Courtade Kumar nonbinary product single set entropy”, “Kramer Sağlam continuous threshold functions Conjecture 1.2” and “q-ary Courtade–Kumar two-coordinate entropy symmetric proof staircase”. I found no all-alphabet planar proof in the results checked. This is a limited search and no priority claim.
