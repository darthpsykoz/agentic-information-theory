---
problem: ldp-interactivity-separation
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a common variational rate for public-coin NI and SI, hence a constant ratio whenever the alternative is nonempty. The ordinary small-distance result was already pointed out in [A]. The issue is uniformity as the distance approaches one, where the rate drops and the alternative eventually disappears.

## Approach

Write $s=\sqrt k$, $F=k(1-\alpha)$, $g=1+(F-s)_+$, $m=\lfloor s\rfloor$ and $h=m+(s-m)^2$. For a probability table $P$ with margins $p,q$ set
$$
D=P-pq^\top,\qquad L(P)=k\max_{a,b\in\Delta_k}\sum_{ij}\min(P_{ij},a_i b_j),
\qquad R=\min_{L(P)\le F}\|D\|_F^2 .
$$
The subscript on the norm means Frobenius. This is an explicit real polynomial optimization with quantifiers (split the minima by cases), independent of protocols and privacy. Compactness and continuity give attainment when feasible. For a factor-two evaluation, test $R\le 2^{-j}$ by real quantifier elimination starting at $j=-2$ and increasing until false. Use the last true threshold. This terminates since $4\alpha^2/k^2\le R\le 4$, and for fixed $k,j$ elimination gives a predicate in $\alpha$ alone. Public random signs detect this norm. For the converse I randomize the labels and take KL in the direction from the product null. Close to maximum distance, the null itself depends on the labels, requiring control of how SI histories respond to several simultaneous swaps.

## Claims

1. **[proved]** Alternatives exist exactly for $F\ge h$. Otherwise always accepting uses zero samples and the ratio is undefined under the zero-sample convention.
2. **[proved]** Throughout the feasible range, for $0<\varepsilon\le1$,
   $n_{\rm SI}\asymp n_{\rm NI}\asymp 1/(\varepsilon^2 R)$ with absolute constants.
3. **[proved]** For sufficiently large $k$, $1/R\asymp k^2(1-\alpha)/\alpha^2$ if $F\ge 100s$, and $1/R\asymp kg$ if $F\le100s$ and $g\ge C\sqrt{s\log k}$ for an absolute $C$. For $F\le100s$ always $k\lesssim 1/R\lesssim kg$, with $1/R\asymp k$ if $g\le c\sqrt s$ for a sufficiently small absolute $c$. These assertions assume feasibility.

## Details

**1. Feasibility.** A diagonal table with masses $p_i$ has maximum product overlap
$\max\{\sum t_i^2:0\le t_i\le\sqrt{p_i},\ \sum t_i\le1\}$.
Indeed take $t_i=\min(\sqrt{p_i},\sqrt{a_i b_i})$ and apply Cauchy–Schwarz, or use both margins equal to $t$ padded to mass one. Every table of row sums $p$ is obtained by applying a channel to the second coordinate of this diagonal law. This preserves products and contracts TV. The maximum fills the largest caps first by majorization (every prefix sum is maximal). It is minimized at uniform $p$. To see this, interpolate linearly from uniform to decreasing $p$. With the first $r$ caps filled and remaining budget $u$, the value is $\sum_{i\le r}p_i+u^2$ at the current margins. Its gradient there is $1-u/\sqrt{p_i}$ on the prefix and zero elsewhere, decreasing and nonnegative. Its dot product with the interpolation direction is nonnegative by summation by parts. The continuous pieces meet at budget ties, and endpoints follow by continuity. Uniform gives $h/k$.

**2. Testing tools.** For independent public sign vectors $x,y$, $Z=x^\top D y$ has second moment $\|D\|_F^2$ and fourth moment at most nine times its square by conditioning twice (the sign fourth moment is at most three times squared variance, then use Cauchy–Schwarz on pairs of squared row sums). Thus $|Z|\ge\sqrt{R/2}$ with probability at least $1/36$ on alternatives. Estimate the means of $x_A y_B,x_A,y_B$ in disjoint groups by binary randomized response, dividing reported signs by $\tanh(\varepsilon/2)$. With $O(1/(\varepsilon^2 R))$ users per group, clipping to $[-1,1]$ and Hoeffding give all errors below $\sqrt{R/2}/8$ with arbitrarily small constant failure. Subtract the product of the last two estimates from the first and threshold in absolute value at $\sqrt{R/2}/2$. Use 100 independent trials in parallel, rejecting on any hit, with total estimation failure below $1/10$. This is the Frobenius version of [A, IV.B].

For a successful test, any null $N$ and alternative $P$, transcript KL from $N$ to $P$ is at least $2/9$ by Pinsker. At each null history the conditional KL is at most
$$
(e^\varepsilon-1)^2\sum_z b_z\langle P-N,f_z\rangle^2,\qquad
b_z=\min_x Q(z|x),\quad f_z=(Q(z|\cdot)/b_z-1)/(e^\varepsilon-1).
$$
Use KL bounded by chi-square, omitting zero columns. Here $0\le f_z\le1$ and $\sum b_z\le1$. Thus by the chain rule it suffices to bound expected squared correlations for any history-dependent bounded query, including a random choice with those subprobabilities (fill the deficit by zero). Condition on public coins throughout the upper bound on KL and average afterwards. Write $T=n\varepsilon^2$.

For uniform margins on a square of side $l\ge2$, independently permute rows and columns. Null histories are independent of the permutations. For any fixed bounded query the expected squared correlation with the permuted $D$ is at most $4\|D\|_F^2$. Indeed the permutation covariance of a zero-sum vector $v$ is $\|v\|^2(I-J/l)/(l-1)$ with $J$ all ones. Applying this twice gives $\|D\|_F^2$ times the squared norm of the doubly centered query divided by $(l-1)^2$. The same works on a subsquare padded with zeros. For $\alpha\le1/6$ use the largest even $l\le k$ and $P_{ij}=(1+6\alpha x_i y_j)/l^2$ there with balanced signs. TV to its own product is $3\alpha$, at most three times TV to any product by marginal contraction and triangle inequality. This proves the lower rate since always $R\ge4\alpha^2/k^2$. For bounded $k$ and $\alpha>1/6$ the feasible diagonal and this last inequality suffice, so below take $k$ sufficiently large.

**3a. Large $F$.** For $\alpha\ge1/6$, $R\gtrsim 1/(kF)$. Only $F<k/4$ needs explanation. Cells of mass above $1/k^2$ number at most $kF$ by overlap with uniform, and carry at least $1-F/k$ mass. On them the positive part of $D$ has mass at least $1-2F/k$ by overlap with $pq^\top$. Apply Cauchy–Schwarz.

For $F\ge100s$ and $\alpha\ge1/6$ take the empirical law of $M=\lfloor kF/32\rfloor$ independent uniform cells. For fixed product factors rounded **up** to multiples of $1/k$, each factor has mass at most two, and there are at most $2^{6k}$ pairs by stars and bars. Overlap is bounded by the empirical average of $\min(1,M a_i b_j)$, of expectation at most $4M/k^2\le F/(8k)$. The exponential moment at one gives failure probability at most $\exp(-MF/(2k))$ per pair for exceeding $F/k$. Hence with probability at least $1/2$ the law is feasible. Against uniform null any fixed query has mean squared discrepancy at most $1/M$ before conditioning, hence at most $2/M$ after conditioning. The KL argument gives $T\gtrsim kF$, matching the upper bound and forcing $1/R\gtrsim kF$.

**3b. Marginal and collision bounds for $F\le100s$.** Scale $W=kP$, with row masses $w_i=kp_i$. Any $r_0=\lfloor k/(F+1)\rfloor$ rows have total at most $F$. Otherwise take submasses totaling strictly between $F$ and $F+1$ and use the diagonal construction with Cauchy–Schwarz. The top $r_0$ therefore have total excess over $r_0$ at most $O(g)$. In particular all but the top $r_0$ have mass at most $1+O(g/s)$, and the sum of positive excesses within the top group is $O(g)$ (if any are below one, their deficits are bounded by the average deficit of the remaining rows, $O(g/k)$). Consequently
$$
\max p_i=O(g/k),\quad \sum p_i^2=O(1/k),\quad
\sum p_i^3=O((k+g^3)/k^3)
$$
and likewise for $q$.

For $g$ at least a small fixed multiple of $s$ the bound $1/R\lesssim kg$ follows from 3a's first paragraph. Otherwise call rows of mass at least $1-Bg/s$ good, where $B$ is a sufficiently large constant. Total deficits are $O(sg)$, so bad rows carry at most $k/10$ mass in $W$. Take $r=\lceil s+ (3B+10)g\rceil$ and assume $g/s$ sufficiently small. Every $r$ good rows have total above $F$, but at most $s+O(g)$ by the top-group bound. Therefore on any such set $S$
$$
\sum_j\left(\sum_{i\in S}W_{ij}-\max_{i\in S}W_{ij}\right)\le C_0g .
$$
Indeed if the sum of maxima were at most $k/r$, the uniform law on $S$ times the normalized maxima would cover those rows entirely.

Entries below $t=c_0/g$ in good rows carry less than $k/2$ mass for small enough $c_0$. Otherwise choose $S$ uniformly and integrate the preceding collision count over levels $0<u<t$ for those entries alone (discarding entries can only reduce loss). If a column has $b$ eligible rows at level $u$, its expected count beyond the first is $\gtrsim (b/s)\min(1,b/s)$ for $b\ge2$. Indeed conditional on a specified hit the chance of another is at least $1-\exp(-(r-1)(b-1)/k)$, and counts of two or more lose at least half. Columns and levels with $b<1/(4t)$ contribute at most $k/4$ to integrated counts before sampling. Thus expected loss is $\gtrsim\min(s,1/t)$, a contradiction for sufficiently small $c_0$ and then sufficiently small $g/s$. Hence $\|P\|_F^2\gtrsim1/(kg)$, and $\|pq^\top\|_F^2=O(k^{-2})$ is negligible.

If $g\le c\sqrt s$, greedily pair disjoint good rows sharing an entry of size at least $t$ in the same column of $W$. There cannot be $\lfloor r/2\rfloor$ pairs since they would lose at least $\lfloor r/2\rfloor t>C_0g$ together. The paired rows carry $O(s+g)$ mass by the top-group bound. Among remaining good rows at most one entry per column reaches $t$, carrying in aggregate $\Omega(k)$ mass. Thus $R\gtrsim1/k$ here. The uniform diagonal always gives $R\le1/k$.

**2 continued. SI converse for $F\le100s$, $g\le k^{1/3}$.** Take a minimizer of $R$ and independently uniformly relabel rows and columns by $\pi,\sigma$ in both $P$ and its product null. Assume $T\le1/R\lesssim kg$ (otherwise done), and set $H=1+T$. For a query $f$ chosen from null history, expand its correlation as
$$
\sum_{ij} D_{ij}\,\mathbb E_{a,b}
[f_{\pi i,\sigma j}-f_{\pi a,\sigma j}-f_{\pi i,\sigma b}+f_{\pi a,\sigma b}]
$$
with independent uniform dummy indices. This uses both zero sums. Square with primed indices and fresh dummies. Call a side colliding if its two index pairs intersect, e.g. $\{i,a\}\cap\{i',a'\}\ne\varnothing$. Ignore identical endpoints within a pair since that contrast vanishes.

On each noncolliding side either pair can be swapped independently in the permutation. At fixed history the product of contrasts changes sign under each such swap. Averaging over these commuting swaps therefore bounds the absolute averaged term (before its two $D$ coefficients) by a constant times
$$
\prod_{\text{such pairs }(i,a)}\left(\sqrt H\,|p_i-p_a|\right)
$$
including analogous column factors. Here is the history-law justification. Interpolate each swap linearly in its marginal with parameter in $[0,1]$, retaining a product null. The alternating sum of history densities is the integral of their mixed derivative, one differentiation per swap. For a nonempty subset $B$ of parameters, a single conditional output probability differentiated in $B$, divided by the undifferentiated probability, is bounded by $C\varepsilon\prod_{b\in B}\Delta_b$, where $\Delta_b$ is the swapped mass difference in absolute value. This follows from LDP and the zero-total signed derivative of the input law, with $\ell_1$ norm at most $2^{|B|}\prod\Delta_b$. It has conditional mean zero as a function of the output.

For clarity, let $M_A(t)$ be the derivative in subset $A$ of the history probability through time $t$, divided by that probability, at fixed parameters. $M_\varnothing=1$. By the product rule its increment is the sum over nonempty $B\subseteq A$ of $M_{A\setminus B}(t-1)$ times the preceding one-step ratio. These are martingale increments. Squaring, using Cauchy–Schwarz over at most 15 terms and summing over time gives by induction
$\mathbb E M_A(t)^2\lesssim H^{|A|}\prod_{b\in A}\Delta_b^2$
since $t\varepsilon^2\le H$. Thus the mixed derivative has the required $L^1$ bound. Zero columns have common zero probability, and extra query randomness is parameter independent given history. This proves the swap estimate even for adaptive channels.

To sum the bounds put $U=|D|$ entrywise, $v_i=p_i+1/k$, $w'_j=q_j+1/k$. Row and column sums of $U$ are at most $2p,2q$. With no collisions, averaging dummy factors and dropping restrictions costs at most
$$
O\left(H^2\left(\sum U_{ij}v_i w'_j\right)^2\right)=O(H^2/k^4)
$$
by Cauchy–Schwarz and the cubic bounds in 3b. Row collision probability over dummies is at most $\mathbf1_{i=i'}+3/k$. With only row collisions the bound is therefore
$$
O\left(H\left[\sum_i(\sum_j U_{ij}w'_j)^2+
k^{-1}(\sum_{ij}U_{ij}w'_j)^2\right]\right)=O(Hg/k^3)
$$
using $\max p_i=O(g/k)$ and weighted Cauchy–Schwarz. The column case is symmetric. With both collisions the bound is $O(R+k^{-2})$ by multiplying the two collision bounds and using the marginal second moments. All contributions are $O(R)$ since $H\lesssim kg$, $g^3\le k$ and $R\gtrsim1/(kg)$. Thus $2/9\lesssim TR$ as required.

**3c. Matching construction for $C\sqrt{s\log k}\le g\le 100s$.** This overlaps the swap range for all sufficiently large $k$. Use the multigraph of $d=\lfloor c_1g\rfloor$ independent uniform perfect matchings, with $c_1$ small and $C$ large. Write $e(A,B)$ for edge counts with multiplicity. We need the following simultaneous properties in both directions, with $K$ absolute and $d/s$ sufficiently small.

* $e(A,B)\le K(d|A||B|/k+(|A|+|B|)\log k)$.
* For $|A|\le 32s$, $d|A|-|N(A)|\le K(d^2+s\log k)$, and for $B$ on the **same** side disjoint from $A$,
  $e(B,N(A))\le K(d^2|B|/s+(s+|B|)\log k)$.
* For dyadic $64\le u\le\sqrt d$, $|A|\le\lceil 2us\rceil$,
  $e(A,B)\le u|B|/8+K(1+|A|)\log k+K d^2/u$.

For the first property any specified $l$ slots from $A$ all land in $B$ with probability at most $(|B|/k)^l$ by sampling without replacement within each matching. Hence the tail is at most $(\mathrm e d|A||B|/(kl))^l$. Union bound over at most $k^{|A|+|B|}$ choices. For the second, expose the $A$ slots first. Each repeated endpoint has conditional probability at most $d|A|/(k-|A|)$, giving the same binomial tail with mean bound $O(d^2)$. Conditional on this exposure the remaining slots give the neighbor estimate by the same argument with success bound $d|A|/(k-|A|)$. For the third, the tail at the proposed threshold has base at most $\rho=24\mathrm e d/s<1/2$. Writing $b=|B|$, the sum over $B$ of the factor $\rho^{ub/8}$ is at most $\exp(k\rho^{u/8})$. Since $k\rho^{u/8}\lesssim d^2/u$, the remaining factors pay for this and at most $k^{|A|}$ choices per size of $A$, summing over sizes. Thus all properties hold with positive probability for large $K$.

Give each edge mass $1/(kd)$. This law has uniform margins and squared norm $O(1/(kd))$ for some realization satisfying the properties, by Markov since the expected sum of squared multiplicities is $kd+d(d-1)$ and the preceding failure probabilities tend to zero. For product factors scale $X=sa,Y=sb$, both of sum $s$. Then $kd$ times overlap is at most
$$
\sum_{\rm edges}\min(1,dX_iY_j).
$$
We bound this by $ds+O(d^2+s\log k)$. On each side give a vertex of weight $X$ budget $dX/2$, likewise for $Y$. Call weights above $1/16$ heavy, at most $64/d$ tiny, and the rest medium.

* Edges between heavy vertices cost $O(d^2+s\log k)$ by the first property. From heavy to nonheavy retain one edge per reached vertex, paying at most $O(d^2+s\log k)$ for the others by the second property. Charge each retained edge from heavy $X$ at most $X/2$ at its source and $dY/2$ at its target, valid by AM–GM. For medium targets charge only $dY/4$, already greater than one. Apply in both directions.
* Tiny to tiny costs $O(d^2+s\log k)$ by integrating the first property over the two weight levels from zero to $64/d$ and multiplying by $d$ (layer cake for $dXY$). For medium $X$ to tiny $Y$ already reached from heavy vertices, use $dXY\le64X$ and integrate the second property's neighbor estimate over $X$, costing $O(d^2+s\log k)$. For the other tiny targets charge $dY/2$ per target. Excess is at most $64\sum_j(\sum_{i\sim j,\ {\rm medium}}X_i-1/2)_+$, counting multiplicities. This convex function of medium weights in $[0,1/16]$ of total at most $s$ is maximized at an extreme point, supported on at most $\lceil16s\rceil$ vertices (two fractional coordinates admit opposite perturbations). Thus the second property's repeated endpoint bound pays for the excess. Repeat with sides exchanged.
* For medium to medium with $64\le dY\le\sqrt d$, group targets by $u\le dY<2u$ dyadically. Bound each summand by $\min(1,2uX)$. The third property extends to these fractional source indicators since their total is at most $2us$ (take extreme points with integer cap $\lceil2us\rceil$ on the sum). With $S_X$ the total medium source weight, the logarithmic term is $O((1+u S_X)\log k)$ by linearity in the fractional set size. Charge $u/8$ to each target and $O(\sqrt d\log k)S_X$ to the sources, with residual $O(d^2+\log^2 k)$. Repeat for small medium sources and larger targets in reverse. When both weights exceed $1/\sqrt d$, the first property costs $O(d^2+\sqrt d\log k(S_X+S_Y))$ since the sets have sizes at most $\sqrt d S_X,\sqrt d S_Y$. The weight-proportional errors fit the remaining $d/8$ times medium mass since $\log k=o(\sqrt d)$.

This proves the overlap estimate. Dividing by $d$ gives $L(P)\le s+O(d+s\log k/d)\le F$ by choosing $c_1$ small and then $C$ large. The uniform-margin converse yields $T\gtrsim kd$, as needed. Together the ranges prove Claims 2 and 3.

## Verification

The directory had no prior attempt. The problem is open with `lean_status: pending`, with no paired frozen statement to check. This is a mathematical argument awaiting independent review. I rechecked the inclusive boundary using the diagonal law, odd alphabets by zero padding, and the swap expansion separately for zero, one and two colliding sides. The LDP convention is discrete messages as in the pointwise channel definition (equivalently use densities under ordinary eventwise LDP). No numerical experiments or formal certification.

## Dead ends

The Paninski reduction in [A, IV.C] takes perturbation distance $3\alpha\le1/2$. Extrapolating its displayed lower rate to all distances fails even for nonempty alternatives by 3a. Simply permuting a general minimizer against a uniform null also exposes its marginal fluctuations to the test. Matching the null margins removes this discrepancy but makes null histories label dependent, hence the mixed differences above. The remaining quantitative question here is to simplify the finite optimization in the transition $c\sqrt s<g<C\sqrt{s\log k}$. I make no claim for fully interactive protocols or related tasks.

## References

No prior filenames for this problem. Repository searches for independence testing and interactive inference found `problems/communication-constrained-closeness-testing.md` (different constraint) and `attempts/distributed-hypothesis-testing-exponent/2026-12-08-claude-opus-5-5-tad-saturation.md` (different exponent problem).

* [A] Acharya, Canonne, Freitag, Sun and Tyagi, [Inference under Information Constraints III](https://arxiv.org/pdf/2101.07981), v1, introduction on adaptivity, IV.3–IV.8 and the reduction after (7). They explicitly point out the SI consequence. The contribution attempted here is uniform control at large distances.
* Acharya, Canonne, Liu, Sun and Tyagi, [Interactive Inference under Information Constraints](https://arxiv.org/pdf/2007.10976), v5, model and Theorem 6, Corollary 7 on interactive uniformity.
* [Uniformity Testing Under User-Level Local Privacy](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.33.html), ITCS 2026, related work and §2.1. Its multi-sample NI model differs from the one here.

Web searches included “interactive LDP independence testing lower bound Acharya uniformity sequential interaction 2026”, “independence testing extreme distance far 1 product distributions”, “2026 arxiv interactive LDP testing uniformity user level local privacy lower bound reverse KL” and “lossless expander lower bounds epsilon degree log unbalanced bipartite vertex expansion random graphs 2026”. I found no corresponding near-one rate or swap argument in the checked sources. This is not a priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
