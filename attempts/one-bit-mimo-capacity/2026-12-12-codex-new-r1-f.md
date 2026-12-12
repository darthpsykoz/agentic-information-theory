---
problem: one-bit-mimo-capacity
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

For the finite-dimensional characterization requested in `problems/one-bit-mimo-capacity.md`, I obtain a compact two-scalar convex minimization with a planar inner maximum. For every matrix with two nonzero rows the inner maximizers at the optimum form a finite set containing **every** optimal constellation, and a linear system gives the exact minimum support size, locations and weights. Identical rows also give a counterexample to the file's high-SNR orthant formula.

## Approach

Central reflection leaves just one output parameter, the mean product of the signs. Dualize this parameter and power. The main geometric issue is excluding curves of maximizers in two dimensions, since a finite-output support bound only guarantees existence of some discrete optimizer.

## Claims

1. **[proved]** The compact formula below gives capacity for every real $2\times2$ matrix and $P>0$. For $H\ne0$ every optimum exhausts power and $C(H,\cdot)$ is differentiable with positive derivative.
2. **[proved]** For $H\ne0$ the candidate set is finite. The subset test below gives all optimal supports and in particular constructs a smallest one with at most five points. Some symmetric optimum uses at most three antipodal orbits.
3. **[proved]** For identical nonzero rows the high-power limit is $\log_2(17/8)$ bits.

## Details

**1. Formula.** Use nats, $L=\log 2$, $h$ binary entropy, $m(t)=2\Phi(t)-1$ for standard normal cdf $\Phi$, $D(s)=L-h((1+s)/2)$ and $f=D\circ m$. Flip one output sign if necessary so the rows $h_i^\top$ have nonnegative inner product. Write
$$
(u,v)=Hx,\quad p=\|x\|^2,\quad q=m(u)m(v),\quad A=f(u)+f(v).
$$
For $H=0$ capacity is zero and every feasible law works, including the singleton at zero. With exactly one nonzero row $a^\top$, capacity is $f(\|a\|\sqrt P)$, uniquely attained at $\pm\sqrt P\,a/\|a\|$ with equal masses. Take this pair as the candidate set $S$ in this case. Indeed $f(\sqrt s)$ is strictly increasing and strictly concave, as proved below, so equality in the projection, Jensen and output entropy bounds forces this law. Its capacity derivative is positive.

For two nonzero rows use
$$
F_{b,\lambda}(x)=A-bq-\lambda p,\qquad
C=\min_{0\le b\le B,\ \ell\le\lambda\le 2L/P}
\left[\log\cosh b+\lambda P+\max_{p\le (2L+B)/\ell} F_{b,\lambda}(x)\right].
$$
Here are explicit, deliberately loose limits. Set
$$
g=\max_i\|h_i\|,\quad R=(1+m(g\sqrt{2P}))/2,\quad B=\operatorname{atanh}R,\quad
\epsilon=(1-R)/4,\quad T=4P/\epsilon,\quad
\delta=(1-m(g\sqrt T))/4.
$$
Take $w=t(h_1+h_2)$ with $t$ the first positive integer for which $2L-A(w)\le\delta/2$, and $\ell=\delta/(2p(w))$. Both projections grow to infinity, so this terminates.

**Duality.** An optimum exists by tightness and weak closedness of the moment ball (lower semicontinuity of power), since the output probabilities and conditional entropy are bounded continuous functions of input. Reflection averaging preserves conditional entropy and power and increases output entropy strictly unless the output was centrally symmetric. Thus every optimizer has zero sign means. With $r=E q$ its output probabilities are $(1+r y_1y_2)/4$, giving $I=EA-D(r)$. For arbitrary laws this expression is an upper bound. All optimizers have the same output by strict entropy concavity.

Take any supergradient $\lambda\ge0$ of the finite nondecreasing concave capacity function at $P$. Then an optimizer maximizes $I-\lambda E p$ over all finite-power laws and $\lambda(P-Ep)=0$, by the supporting line. Mix a symmetric optimizer infinitesimally with the uniform pair $\pm x$. Differentiating gives, for $b=D'(r)=\operatorname{atanh}r$,
$$
F_{b,\lambda}(x)\le E F_{b,\lambda}=:M.
$$
Equality holds throughout the optimizer's support by continuity, and likewise for every optimizer by the common output and complementary slackness. Conversely $D(s)\ge bs-\log\cosh b$ with equality exactly at $s=\tanh b$. This gives the dual upper bound for any $b\in\mathbb R$ and $\lambda\ge0$, with equality for the chosen pair using the unrestricted supremum. The outer objective is convex since the supremum is over affine functions of the two parameters and $\log\cosh$ is convex.

For clarity, $|r|<1$ since $|q|<1$ pointwise. We have $r\ge0$. For proportional rows this is pointwise. Otherwise write
$$
p=a u^2+c v^2-2d uv,\qquad d\ge0
$$
using $(HH^\top)^{-1}$. If $b<0$, flipping $v$ strictly improves $F$ at any $uv<0$, impossible for negative mean $q$. Markov's inequality at $2P$ gives $r\le R$. Also $\lambda P\le C\le2L$ by the supporting line at zero.

**Why power has a positive price even in rank one.** There is a maximizing point with $p\le T$ and $q\ge r-\epsilon$. Otherwise $E q\le r-\epsilon+2P/T<r$. At this point
$\operatorname{atanh}q\ge b-1/4$ by the derivative bound $1/(1-R^2)$ on $[-R,R]$ when $q<r$. The entropy of the product sign is at most joint conditional entropy at that input, so
$$
2L-A\ge h((1+q)/2)
=(1-q)\operatorname{atanh}q+\log(2/(1+q))
\ge (1-q)(b+1/4),
$$
using $-\log z\ge1-z$. Consequently $M\le2L-b-\delta$. Comparing with $F(w)\ge2L-\delta/2-b-\lambda p(w)$ gives $\lambda\ge\ell$. This forces full power. Throughout the displayed rectangle $F<0=F(0)$ outside the specified disk, proving the compact formula. Any minimizing pair must give equality in all dual bounds at the same optimal law, hence has the same $b$ and the same $\lambda$ by $\nabla(A-bq)=2\lambda x$ at a common nonzero support point. Uniqueness of the supergradient proves differentiability.

**2. Geometry and reconstruction.** For two nonzero rows let $S$ be the entire inner argmax at the minimizing pair. For one nonzero row use the pair above with $b=0$. For each $x\in S$ form the column
$$
z_x=(1,p,q,m(u),m(v))^\top,\qquad z_*=(1,P,\tanh b,0,0)^\top.
$$
Test subsets $J\subseteq S$ for $\sum_{x\in J}\pi_x z_x=z_*$ with every $\pi_x>0$. These are precisely the possible supports and weights by the equality conditions above. For a smallest constellation test increasing sizes through five, retaining only independent columns and solving the resulting linear systems. Dependence allows a nonzero null perturbation of both signs (first row ones) until some mass vanishes. For a symmetric law the last two rows vanish on orbit averages, leaving at most three orbits by the same argument. The origin counts once.

**Finiteness proof.** In rank one $S$ lies on the row line by $\lambda>0$. Restriction there is real analytic and tends to $-\infty$, so there are finitely many maxima on the compact search interval. In full rank put $k=2\lambda d$. If $k=0$, then $b=0$ since otherwise flipping $v$ excludes all $uv>0$ despite $r>0$. The objective separates into two analytic functions tending to $-\infty$ at infinity with finitely many maxima each.

For $k>0$ a maximizer with $uv\ne0$ must satisfy
$$
\operatorname{sgn}(uv)=\operatorname{sgn}\left(k-b\,\frac{m(u)}u\frac{m(v)}v\right).
$$
Indeed compare the two signs of $v$. A tie would make both stationary, forcing $kv=b m'(u)m(v)$, inconsistent with $m'(u)<m(u)/u$ for $u\ne0$. Thus the magnitudes determine the relative sign.

We need $f''(t)\le f'(t)/t$ for $t>0$. Put $e=m'$, $J=\operatorname{atanh}m$. The function $e(t)J'(t)=e(t)^2/(1-m(t)^2)$ strictly decreases for $t>0$, since its reciprocal is proportional to
$$
\exp(t^2)\Phi(t)\Phi(-t)
=\frac1{2\pi}\int_{[0,\infty)^2}\exp(-(x^2+y^2)/2)\cosh(t(x-y))\,dx\,dy
$$
by shifting the two Gaussian tails and symmetrizing. Hence $f'(t)/t=\int_0^1[e(t)/e(st)]e(st)J'(st)\,ds$ strictly decreases, proving the inequality and the scalar strict concavity used earlier.

For $k>0$, at every nonzero maximum **both diagonal Hessian entries are strictly negative** in $(u,v)$ coordinates. Indeed if $F_{uv}=k-b e(u)e(v)\ne0$, negative semidefiniteness forces this. If $F_{uv}=0$, then $b>0$, and the sign rule excludes $uv>0$. On an axis, say $v=0$, stationarity gives $ku=b m(u)e(0)$, again impossible for $u\ne0$. Thus by reflection write $(u,v)=(s,-t)$ with $s,t>0$. In these variables the interaction is $-kst+b m(s)m(t)$. Eliminating $2\lambda c$ by stationarity gives
$$
F_{tt}= f''(t)-f'(t)/t+
[k s-b m(s)e(t)]/t+b m(s)m''(t)<0
$$
since $k=b e(s)e(t)$ and $m''(t)=-t e(t)$. Interchange $s,t$ for the other entry.

If the compact set of accumulation points of $S$ contains a nonzero point, maximize the absolute value of a coordinate there with positive maximum, say $|u|$. Near that point $F_v=0$ is an analytic graph over $u$ by $F_{vv}<0$. On the graph $F-M$ has accumulating zeros, hence vanishes locally identically. This extends the accumulation set to larger $|u|$, a contradiction.

For completeness, infinitely many isolated maxima tending to zero are also impossible. In original coordinates $\nabla F$ is polynomial of degree at most two in $x$ and a Pfaffian chain of length eight, obtained for each linear argument $t=u,v$ by adjoining $e,m,z=e/(1-m^2),J$ in order. Their derivatives are $-te,e,-tz+2mz^2,z$, respectively, so chain degree is at most three. Around any finite selection of isolated maxima take disjoint closed balls with strictly lower boundary values. A sufficiently small linear tilt preserves an interior maximum in each ball. By Sard's theorem choose the tilt so its gradient target is a regular value of $\nabla F$. Khovanskii's bound (Lotz–Natarajan, Theorem 1.1, $n=2$, degrees $2,2$) then limits the selection to $2^{28}\cdot4\cdot9^8$. Thus only finitely many isolated points exist, and the only possible remaining point is zero. This coarse bound is unnecessary for the five-column test.

**3. Identical rows.** Now $q=m(u)^2$. Integrating the positive power series of $\operatorname{atanh}$ gives $D(s)=\sum_{j\ge1}s^{2j}/(2j(2j-1))\le Ls^2$ by continuity at one. Thus $I\le2Lr-D(r)\le\log\cosh(2L)=\log(17/8)$. Put mass $2/17$ at zero and split the rest equally at amplitude $\sqrt{17P/15}$ along the row in opposite directions. Then $r\to15/17=\tanh(2L)$ and $EA\to 30L/17$. The line meets only two open orthants. The zero input retains random signs even at arbitrarily high power.

## Verification

First attempt, with no prior filenames in this directory. The problem is open with `lean_status: pending` and no paired frozen statement, so this is an unverified mathematical claim against the written finite-dimensional criterion only. I rechecked singular rows, axis contacts, a possibly degenerate origin, and nonsymmetric optimal laws. For $H=I$ separability and strict concavity give the four equiprobable corners $(\pm\sqrt{P/2},\pm\sqrt{P/2})$. No numerics or independent review.

## Dead ends

Counting noiseless orthants misses the zero symbol in Claim 3. Analyticity alone in two variables allows entire maximizing circles, which motivated the Hessian argument. The characterization requires global optimization and exact tie comparisons. A closed-form partition of parameter space by support size and a sharp universal bound on the size of $S$ remain open here.

## References

- J. Singh, O. Dabeer and U. Madhow, [author report](https://web.ece.ucsb.edu/wcsl/Publications/Singh_Comm_Limits_Report.pdf), Theorem 1, Lemma 2, Theorem 2 and Appendix III. The report uses a numerical convexity check on part of the interval, hence the direct integral proof above.
- J. Mo and R. W. Heath Jr., [arXiv manuscript](https://arxiv.org/pdf/1410.7353), Propositions 2–4 and §VIII-B. Their complex model includes a zero-symbol discussion and SIMO cutting planes. Claim 3 corrects the problem file's real-channel summary.
- N. I. Bernardo et al., [accepted manuscript](https://weizmann.elsevierpure.com/files/111304910/ye_IEEETransCommun_CapacityBoundsForOneBitMIMO_AM2022.pdf), discussion of (3)–(7) on fixed versus optimized combining. S. Yang and R. Combes, [2024 abstract](https://arxiv.org/abs/2407.16242), large-receiver fading regime.
- M. Lotz and A. Natarajan, [2026 preprint](https://arxiv.org/pdf/2607.29267), Theorem 1.1 for regular real zeros on all of Euclidean space.
- Web searches included real 2x2 one-bit MIMO optimal support 2025–26, SIMO high-SNR identical gains and “17/8”, and Pfaffian capacity-achieving Gaussian inputs. I found no matching proof of finiteness for every optimizer or matching compact reconstruction in the checked sources. Finite-support existence, reflection and duality are standard. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
