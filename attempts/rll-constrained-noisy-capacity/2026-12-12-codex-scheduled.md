---
problem: rll-constrained-noisy-capacity
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For the no-feedback BEC I find that **at most countably many erasure probabilities can have any finite-order Markov optimizer**. At each fixed order $m\ge1$ there are at most finitely many exceptions. At small erasure probability the exact leading price of restricting memory to $m$ is a positive constant times $\varepsilon^{2m}$. I cannot exclude isolated exceptions at higher orders or give the requested exact formula at an interior point.

## Approach

A fully revealed stretch resets the predictor for a Markov reference input. This makes its expected log likelihood a tractable upper-bound tool even against inputs of infinite memory. Near zero erasure probability I choose the reference to make that score independent of the true input, successively at every Taylor order. The longest interaction created at each step can be tracked by counting fillings of erased intervals. Away from zero I use the same score to continue any putative accumulating family of optimizers analytically.

## Claims

Write $e=\varepsilon$, use **nats** throughout, and let $C_m$ be the largest stationary input rate of order at most $m$ on the golden-mean shift (11 forbidden). Write $C$ for unrestricted constrained capacity. Divide rates and gap constants by $\ln 2$ for bits.

1. **[proved]** For each fixed $m\ge1$,
   $$C(e)-C_m(e)=K_m e^{2m}+O_m(e^{2m+1}),\qquad K_m>0.$$
   A finite prescription for $K_m$ is given below. In particular, with $\rho=(3-\sqrt5)/2$,
   $$K_1=\frac{(\ln2)^2\rho^2(1-\rho)^2}{2(1+\rho)}.$$
   Thus $C_{m+1}>C_m$ for all sufficiently small positive $e$ depending on $m$. The expansion of $C$ through any finite order can be computed from a sufficiently high finite Markov order.
2. **[proved]** The set $\{0<e<1:C_m(e)=C(e)\}$ is finite for each $m$ and empty for $m=1$. Hence outside a countable set every stationary finite-order Markov input is strictly suboptimal.

## Details

### A score for testing unrestricted optimality

For stationary $\nu$ write $R_e(\nu)$ for its mutual information rate. This is the entropy rate of the output less the mask entropy rate, or the limiting entropy per site of the revealed bits conditional on the mask. Its supremum over stationary inputs equals the stated block limit by concatenating independent optimal blocks with single zero separators and randomizing the origin. Stationary laws form a compact space, and the order-at-most-$m$ subspace is closed by the finite-word conditional independence identities with denominators cleared. Rates are jointly upper semicontinuous by subadditivity of the block conditional entropies and are uniformly Lipschitz in $e$ by nesting the masks (at most $\ln2$ per extra revelation). This gives attainment, and continuity in $e$ of both maxima.

Every stationary optimizer for $e<1$ has full support. Otherwise overwrite disjoint length-$b$ cells independently with probability $u$ by a missing legal word padded on both sides by zero, of total length $b$. Given the overwrite flags and mask, entropy loss is at most $ub\ln2$ per cell. The revealed data and mask determine each flag on fully revealed cells, gaining at least $(1-e)^b h(u)$ per cell in mutual information with the flags by independence, where $h$ is binary entropy. Small $u$ improves the rate. This argument can be applied directly on arbitrarily long blocks.

For a full-support stationary order-$l$ Markov reference $P$, define
$$
 S_e(P,\nu)=\lim_{n\to\infty}\frac1n
 E_{\nu,M}\log P(X_M=x_M),
$$
where $M$ is the set revealed in $[1,n]$, the probability is under the reference and $x$ is sampled from $\nu$. Thus $R_e(\nu)\le -S_e(P,\nu)$ with equality at $P=\nu$. The chain rule for the log probability gives a continuous score per site averaged against $\nu$. Indeed the contribution at a site uses only the observations from the most recent preceding fully seen $l$-block onward. The distance to such a block has geometric tails by disjoint trials. Each feasible pinned word of length $b$ has probability at least $\exp(-O_P(b+1))$ by taking one completion. These facts also bound the expected total left boundary error by a constant uniformly in $n,x$.

For $0<e<1$ unrestricted optimality is equivalent to a constant score
$$
 P\text{ attains }C(e)
 \quad\Longleftrightarrow\quad S_e(P,\nu)\text{ is constant in stationary }\nu. \tag{1}
$$
Sufficiency follows from the upper bound. For necessity, consider the expected change of log probability on flipping a legal site from 0 to 1 between two zeros, holding the rest fixed. Its infinite-volume value $G(x)$ is continuous in the exterior. Indeed fully seen $l$-blocks on each side screen off the rest, and the log ratio is bounded by a constant even before screening. To see the bound, convert completions in either direction by setting the two neighbors to zero and setting the center as requested. This preserves every other pin, has at most eight preimages and changes only boundedly many positive transition factors (and possibly the initial distribution).

If $G$ is nonzero, choose a finite exterior cylinder on which it has one sign bounded away from zero. In long $P$-blocks take candidate centers on a grid spaced farther apart than twice the cylinder radius and $2l+2$, away from the ends. Conditional on all other sites the centers are independent, with conditional probabilities bounded away from 0 and 1 wherever both choices are legal. On the cylinder change the conditional probability of 1 by $\pm u$ to **decrease** the expected log probability. At first order the decrease per center is bounded below by $cu$ for some $c>0$ by full support and the uniform screening estimate, taking a sufficiently large fixed end margin. The aggregate remainder is $O(Nu^2)$ for $N$ centers. Indeed couple using independent uniforms and telescope the changes in order. A previous changed center at distance $d$ affects the current log ratio only without an intervening fully seen $l$-block, of probability $O(\exp(-c'd))$. Both changes together have probability at most $u^2$ independently of the mask, and the bounded ratios and geometric sum give the estimate. The output divergence to the reference is at most the input divergence $O(Nu^2)$ by conditional independence and data processing. Subtracting that divergence from cross entropy gives a strict improvement per site, impossible. Thus $G=0$. Now transform any legal word to all zeros by individual flips. At distance $d$ from the nearer boundary each finite expected change is $O(\exp(-c'd))$ by screening. Their sum is uniformly bounded, proving (1).

For order one, compare the flip score with and without another 1 two sites away in an otherwise zero exterior. The mixed difference is zero unless both endpoints are seen and the middle erased. On that event it is the log cross ratio of the two-step transition matrix, strictly positive since the one-step determinant is nonzero and its square is positive. This contradicts $G=0$.

### Analyticity and coordinates

Here are details ensuring that analytic continuation below is legitimate. In positive transition coordinates $S_e(P,\nu)$ is real analytic in $(e,P)$ for $0\le e<1$, uniformly over stationary $\nu$, and jointly analytic also in $\nu$ when it ranges over full-support finite-order chains of fixed order.

To justify uniformity, log probabilities of feasible pinned words of length $b$ have holomorphic extensions bounded by $O(b+1)$ on one complex neighborhood of any fixed positive reference. Break the word into $l$-blocks, padding the end by unobserved sites. For each block retain the legal states matching its pins and compatible across the boundary with the **forced** ones of the two neighboring blocks. These lists lose no possible paths. The block transition matrices restricted to these lists have no zero row or column. Every two successive matrices have strictly positive product, since the middle block containing only its forced ones connects every retained pair. There are finitely many matrix types. Start with the restricted positive stationary vector (analytic by the simple stationary eigenvalue), propagating row vectors in log coordinates modulo constants. For a positive product $T$ the map is
$$
 v\longmapsto \left(\log\sum_i \exp(v_i)T_{ij}\right)_j
 \pmod{\text{constants}}.
$$
Real output oscillations are uniformly bounded by entry ratios. Its derivative averages increments with probability weights in each column. Any two columns' weights have uniformly positive common mass by the same ratios, so the derivative in diameter norm $\max_{i,j}|v_i-v_j|$ contracts by a uniform factor below 1, even on complex increments at real points. Fix a coordinate at zero and take a compact real diameter ball containing all these images and starting vectors in its interior. On a sufficiently small complex tube around it the analytic maps still contract in the vector argument, by compactness. They preserve the tube after shrinking parameter perturbations so their displacement at real vectors is less than the radius times one minus the contraction factor. The discarded log scales, final summation and any last single step use nonzero sums near the real compact set, hence add bounded analytic terms. This proves the asserted linear bound.

In the score chain rule, group masks by the distance back to the last reset, using differences of two such log probabilities. The absolute mask weights still have exponentially decreasing tails locally in complex $e$ since the total absolute weight on an unsuccessful disjoint $l$-block is strictly below one at the real point. Complex perturbation of a positive source chain increases absolute word weights by at most a constant times $(1+\eta)^b$ relative to real weights with arbitrarily small $\eta$. This proves normal convergence including at $e=0$, and the finite-block scores divided by length converge locally uniformly by the same boundary estimate.

Parameterize order $l$ by interactions $\theta_A$ on nonempty sets $A\subseteq[0,l]$ containing 0 and having no adjacent indices. A translate contributes $\theta_A\prod_{i\in A} x_i$ to log weight. Write $V_l$ for these coefficient vectors, nested by zero extension. To see that these are analytic coordinates, put the terms starting at a site on the corresponding edge of the graph of legal $l$-words. Exponentiate and normalize the primitive transfer matrix by its Perron root and right eigenvector to get $P_\theta$. Conversely expand each log transition in square-free monomials on legal words by inclusion-exclusion on their sets of ones. Translate terms to start at zero, which changes the edge function only by a telescoping difference, and drop constants. This gives an analytic inverse. Indeed a constant plus a telescoping difference cannot represent a nonzero vector. To see this, test the all-zero cycle and then periodic configurations with isolated finite sets of ones separated by more than $l$ zeros, inducting on the number of ones. In particular $\theta=0$ gives the noiseless maximum-entropy chain $P_0$, uniquely optimal since its log transitions telescope to a constant and the conditional relative entropy rate vanishes only for that transition rule.

Write $F_e(\theta)=R_e(P_\theta)$. At any globally optimal $P_\theta$ its Hessian on $V_l$ is negative definite. By (1) the loss at $P_\gamma$ is the divergence rate of its masked observations to those of $P_\theta$. In the divergence chain rule, keeping only sites with the preceding $l$ and current site all revealed gives the lower bound
$$
 (1-e)^{l+1}\sum_w P_\gamma(w)
 D(P_\gamma(\cdot\mid w)\Vert P_\theta(\cdot\mid w)),
$$
summing over $l$-words. This has positive definite Hessian at equality by the coordinate inverse. The same argument works at zero noise. Write $H_l=-F_0''(0)>0$.

### Cancelling the score to any fixed order

For any fixed $s\ge1$ construct
$$
 \theta(e)=\sum_{k=1}^s e^k v_k,\qquad v_k\in V_{k+1},
$$
so $S_e(P_{\theta(e)},\nu)$ is independent of $\nu$ through degree $s$. The following finite computation proves the range assertion needed in the recursion.

On a long finite interval use unnormalized weights from all interaction translates contained in it, with 11 forbidden. In the normalized Markov probabilities the additional terms are a constant and analytic boundary factors on the first and last $l=s+1$ sites by Perron normalization. We can omit the boundary factors for bulk coefficients because differences of pinned log weights from changing those factors are uniformly bounded for real parameters, and only clusters reaching the boundary can change Taylor coefficients, as detailed below.

For each erased set $E$ let $Z_E$ be the sum of weights with all other bits fixed to the true word. The mask average of $\log Z$ is exactly
$$
 \sum_E e^{|E|}\sum_{B\subseteq E}(-1)^{|E|-|B|}\log Z_B. \tag{2}
$$
Expand each log sum in the interactions at zero. The constant term counts independent uniform fillings of the runs of $B$ and is a sum of log counts. Other terms are joint cumulants of the selected translated monomials under those fillings, with the usual Taylor factorials (equivalently take mixed derivatives of the log moment generating function). Each occurrence of span $d=\max A$ costs degree at least $\max(1,d-1)$ by induction. At order $k$ the unknown $v_k$ enters only through the direct unmasked sum, with coefficient one.

For clarity, the locality and equality cases in this calculation are as follows.

- A nonzero joint cumulant of two or more occurrences must connect them through common random runs, since the log generating function splits across independent groups. A single occurrence uses its own sites and runs touching them. Each used run needs only its two adjacent pins. The log count without occurrences uses one run at a time. Group by the actual runs used in $B$ before taking the mask average. Their sites must be erased, their adjacent pins and the remaining fixed occurrence sites must be seen, and all other mask bits sum out. Equivalently this gives a factor $e^a(1-e)^b$ for $a$ required erasures and $b$ distinct required pins. In the span count below take $B$ to consist only of those required erasures. For a fixed degree this leaves only bounded-size connected configurations up to translation, since there are at most $k$ erased sites and at most $k$ positive-degree occurrences. The same argument with extra boundary functions of fixed support gives only $O_s(1)$ boundary terms, also for degree zero where the two ends are independent unless a run bridges them. Thus division by length gives the bulk Taylor coefficients, using the analytic convergence above.
- To contribute a monomial with extreme sites $i<j$, both must be pinned. Every strictly intermediate site must either be erased or lie strictly inside some occurrence interval. Indeed a fixed site with no occurrence crossing it separates independent fillings and splits the log sum into a left and a right function, even if shared as a fixed argument. Hence
  $$j-i-1\ \le\ |B|+\sum_{\rm occurrences}(d-1)_+\ \le\ k.$$
  Inclusion-exclusion in the true bits to obtain legal monomials preserves this bound. Consequently the known degree-$k$ score, modulo constants and translation, belongs to $V_{k+1}$. Take $v_k$ equal to its negative. This proves the recursion.
- In equality at distance $n=k+1$, each interior position is paid for exactly once. There are no exterior erasures, no higher-degree corrections to the occurrences, and no positive-degree singletons. Each mask factor contributes just its lowest power with coefficient one. Every occurrence is a jump of length $d\ge2$ whose strictly interior sites are all pinned. These interiors are disjoint. A jump ending at an interior pinned site cannot pass dependence through it. A second jump crossing that pin would have to overlap the first interior or cross just its last unit edge. In the latter case the crossing jumps have interlaced endpoints, both inner endpoints pinned, so they share no random site across that edge. More explicitly, for intervals $[a,b],[b-1,c]$, sites $b-1,b$ are both fixed and no further interval can cross that edge without reusing an interior site. The log then splits at that edge. There can be no jump extending outside $[i,j]$ since it would spend degree on a noninterior site. Thus the only connected pattern is an ordered chain of jumps with erased internal endpoints, joined by stretches of consecutive erased sites, possibly just one shared erased endpoint. The outer endpoints $i,j$ may be incident to jumps or to nearest-neighbor stretches. Without jumps, all intermediate sites are erased.

### Tracking one nonzero coordinate at every order

Let $j_n$ denote the coefficient of the **pair** $\{0,n\}$ in $v_{n-1}$, $n\ge2$. Evaluate the mixed difference in these bits at all other true bits zero. In the equality patterns above every jump interior is pinned to zero, so only its pair coefficient contributes. Let $f_0=0,f_1=1,f_{i+2}=f_{i+1}+f_i$. Define formal series
$$
 A(z)=\sum_{n\ge2}\log(1+(-1)^n/f_n^2)z^n,\quad
 B(z)=\sum_{r\ge0}\frac{(-1)^r z^r}{f_{r+1}f_{r+2}},\quad
 U(z)=\sum_{r\ge0}\frac{(-1)^r z^r}{f_{r+3}^2}.
$$
With $J(z)=\sum_{n\ge2}j_n z^n$ the cancellation equations are
$$
 0=A+B^2\frac{J}{1-UJ},\qquad -J=\frac{A}{D},\qquad D=B^2-AU. \tag{3}
$$

Here is a derivation. With no jump the counts between pinned endpoints at distance $n$ are the entries of
$\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)^n$.
The log cross ratio gives $A_n$ by the determinant. At either end, $r$ erased sites between a fixed endpoint and the first jump (including the jump's near endpoint) give a change in the mean of the last erased bit of $B_r$ when the pin changes from 0 to 1. For $r\ge1$ this is the determinant $(-1)^r$ divided by the two row sums of the same matrix power $r$, since the next pin inside the jump is zero. For $r=0$ use the pin itself. Between two jumps separated by $r$ nearest-neighbor edges there are $r+1$ erased sites with exterior pins zero. Their two end bits have covariance $U_r$, the determinant of the count matrix divided by the square of its total sum, including variance $1/4$ for $r=0$.

The chain cumulant multiplies these end responses and internal covariances. To see this, integrate out the first independent run in the generating function and differentiate once in the first jump weight at zero. This replaces the jump by its outer mean times the next run's first bit. Differentiating in the next jump then differentiates this tilted first-bit mean, producing its covariance with the last bit times the next run's first bit. Iteration and the mixed endpoint difference give the product, also when an end is already pinned. Distinct jump translates occur once each and permutations cancel the Taylor factorial. The powers of $z$ count distances, while the degree in $e$ is distance minus one. This proves (3).

**Sign certificate.** Write $q_n=-j_n$ and $\widetilde D=(1+\rho z)D$, $\widetilde A=(1+\rho z)A$. The companion [integer interval check](code/markov_gap.py) gives
$$
 q_2>0.69,\quad q_n>q_{n-1}/2\ (3\le n\le5),\quad
 \sum_{k\ge2}2^k|\widetilde D_k|<0.175,\quad
 \sup_{n\ge6}2^n|\widetilde A_n|<0.007.
$$
For the infinite tails, $f_i\ge\phi^{i-2}$ for $i\ge1$, $\phi=(1+\sqrt5)/2$. Thus $|A_i|\le 10(4/5)^{i}/2^i$ (use $|\ln(1+x)|\le(4/3)|x|$ for $|x|\le1/4$ and handle $i=2$ directly), $|B_i|\le2(2/5)^i$ and $|U_i|\le(2/5)^i$. Convolution and $\rho<2/5$ give the common scaled majorant $100(k+1)(4/5)^k$ summed beyond 100 in the check. Since $\widetilde D_1=\rho-1$, induction for $n\ge6$ gives
$$
 \frac{q_n}{q_{n-1}}\ge 1-\rho-0.175/2-\frac{0.007}{8(0.69)}>1/2,
$$
using $q_{n-1}\ge0.69\,2^{3-n}$. In particular the new interaction is always nonzero.

### Recovering the gap

Set $s=2m$, $l=s+1$. Uniform score cancellation gives
$$
 0\le C(e)-F_e(\theta(e))=O_m(e^{2m+1})
$$
by testing against all stationary laws. The gradient of $F_e$ at $\theta(e)$ is also $O_m(e^{2m+1})$. In differentiating $-S_e(P_\theta,P_\theta)$ the reference derivative vanishes at equal laws by finite-block normalization and analytic convergence. In the source argument the Taylor coefficients through degree $2m$ are constant as functions of the source by construction, so their derivatives vanish too.

All maximizing order-$m$ laws converge to $P_0$ as $e\downarrow0$ by compactness, upper semicontinuity and uniqueness. They are therefore in the full-support chart for small $e$ (positivity of all legal $(m+1)$-words suffices). In that chart the Hessian remains uniformly negative definite near zero. Truncating $\theta(e)$ to $V_m$ moves it by $O(e^m)$ and costs $O(e^{2m})$, so the maximizing point must also be within $O(e^m)$ by Taylor's inequality. Uniformly on this scale the loss relative to $\theta(e)$ is the quadratic cost in $H_l$ up to $O(e^{2m+1})$, since the Hessian varies by $O(e)$. Minimizing the quadratic over $V_m$ gives
$$
 K_m=\tfrac12\min_{w\in V_m}(v_m-w)^\top H_l(v_m-w)>0,
$$
as $j_{m+1}\ne0$. This is a finite prescription by (2) and the noiseless finite-chain Hessian. The same reasoning or the analytic implicit function theorem applied on $V_m$ gives analyticity of $C_m$ near zero. No convergence of an infinite series for $C$ is required.

For $m=1$, the only new term is $-(\ln2)x_0x_2$. Its residual after subtracting lower-order terms up to translation is $-(\ln2)(x_0-\rho)(x_2-\rho)1_{\{x_1=0\}}$, since 11 is forbidden. Here $P_0(1\mid0)=\rho$, also backwards. The residual has mean zero conditional on the first two bits and is orthogonal to all order-one transition scores by conditioning on the last two. It is itself the log transition derivative. Multiplying transition probabilities by one plus a small parameter times this residual preserves row sums and gives the indicated interaction tangent. The noiseless Hessian metric is the mean square of the log transition derivative by the conditional divergence formula. Conditional independence across $x_1=0$ now yields the stated $K_1$.

### Why there can be only finitely many exceptions per order

Let $E_m$ be the equality set in Claim 2. It is relatively closed by continuity. If a sequence of distinct exceptions accumulates at an interior point, take a convergent subsequence of optimizing chains. The limit is a global optimizer there by upper semicontinuity, hence full support. The negative definite Hessian and analytic implicit function theorem give a local analytic branch of critical points on $V_m$ containing this subsequence eventually. For every fixed stationary $\nu$, the difference of its score and the reference's own score along the branch is analytic and vanishes on the subsequence. Hence it vanishes throughout the branch interval, common to all $\nu$, by the identity theorem. By (1) this whole interval lies in $E_m$.

Consequently the set of interior accumulation points is both open and relatively closed in $(0,1)$. It cannot be the whole interval by Claim 1. There is also no accumulation at 0 by Claim 1, or at 1 by Claim 2 of [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md), whose proof I use for this last endpoint. Specifically, along any exactly attaining sequence with $e\uparrow1$, its high-noise result forces the probability of no 00 among $k$ edges to approach $1-x/2$ when $k/L_*\to x\in(0,1)$ and $L_*\to\infty$. For fixed Markov order, extending an alternating word by two symbols multiplies its probability by the same factor in either phase once its length reaches the order. Three equally spaced such lengths with even spacing therefore give a geometric progression, incompatible with the positive strictly decreasing affine limit at three distinct equally spaced $x$. Compactness now gives finiteness.

## Verification

This is an unrefereed mathematical argument. The catalog has `lean_status: pending` and I found no paired Lean statement. I used the block definition in the problem file. No Lean result is claimed.

Run `python3 -B attempts/rll-constrained-noisy-capacity/code/markov_gap.py` from the repository root. It uses outward-rounded integer intervals with scale $10^{55}$, the first 70 terms of the atanh series with a geometric remainder, and an integer square root for $\sqrt5$. It checks the finite inequalities and the majorant sum in the sign argument. As a separate cross-check it sums the pinned partition functions for every interior mask and endpoint pair at distances $2$ through $8$, retaining only the pair terms $j_d e^{d-1}$. This uses the series identities $w'=g'w$ for $w=\exp(g)$ and $Z'=Z(\log Z)'$. Every interval for the resulting averaged mixed log difference through degree $n-1$ at distance $n$ contains zero and lies within $10^{-40}$ of it. This is a consistency check on (3), with zero containment alone insufficient to prove exact cancellation. The script does not verify the analytic or combinatorial reductions.

## Dead ends

I first tried to force a sign on every two-site mixed flip score at arbitrary noise. For order one the intervening pin screens perfectly. At higher order a single seen bit need not screen, and the log cross ratios across different masks need not have a common sign. Analytic continuation needs an accumulation point, so it leaves open whether even one exceptional interior parameter exists for any $m\ge2$. The small-noise estimates are for each fixed $m$, without a uniform radius in $m$. For a BSC, neither the missing-word flag argument nor exact resets from visible stretches apply. I have no corresponding exceptional-set theorem for that channel.

## References

I read the sole prior attempt [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md). Its growing-memory obstruction at high noise supplies the endpoint $e=1$ above. I searched for RLL erasure-channel Markov optimality, strict increase of higher-order Markov capacity, second-order small-erasure asymptotics, and 2025–26 constrained-channel bounds. I did not find the positive gap at every fixed order or the exceptional-set argument in the sources checked. No general priority claim.

- Y. Li and G. Han, [published record](https://hub.hku.hk/handle/10722/258610), IEEE Trans. Inf. Theory 64 (2018), 148–162. I used the [authors' preprint](https://arxiv.org/pdf/1605.02175), Corollary 2.5, Theorems 3.1 and 4.2 and Corollary 3.3. The unrestricted and fixed-order rates share the linear term with an $O(e^2)$ remainder there, and the full expansion there concerns order one. Claim 1 identifies the first **difference** at every order and gives unrestricted asymptotics to arbitrary fixed degree.
- A. Thangaraj, [dual capacity bounds](https://arxiv.org/pdf/1609.00189), Theorem 3. The reference in (1) is the actual masked output of a Markov input, which can have unbounded output memory. The rate here excludes feedback.
