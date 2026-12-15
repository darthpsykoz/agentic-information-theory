---
problem: binary-markov-rate-distortion
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The excess over the Shannon lower bound just above Gray's threshold
is bounded on both sides by constant multiples of the same exponential.
For sufficiently small fixed flip probability the ratio to that exponential
oscillates. This rules out a class of single-letter variational formulas,
including arbitrary fixed finite alphabets with constraints built from
probabilities, arithmetic and entropies. The class allows real parameters,
quantifiers, exponentiation and restricted analytic functions.

## Approach

I tried to obtain an exact formula by optimizing over finitely many real
parameters. Such formulas often give a limit for a bounded normalized
gap. Here rounding the length of the first problematic alternating word
changes the cost enough to preclude a limit at small flip probabilities.

The key upper bound modifies the signed inverse channel on whole
alternating runs. Modifying only the two alternating strings at each
length risks a large cost after smoothing. I allow signed corrections
on other strings too, provided their ends agree with the alternating
pattern. Each such correction crosses a run boundary. A matrix comparison
shows that the runs at the two ends can absorb its cost. Keeping track
of the overlap of corrections after smoothing removes a further factor
of the run length.

## Claims

Fix $0<p<1/2$. Use nats throughout for the rate $R$ and binary entropy $h(\cdot)$. Put
$$
 c=D_c(p),\quad G(D)=R(D)-h(p)+h(D),\quad \rho=1-2p.
$$
At crossover $d$ write
$$
 z=1-2d,\quad \alpha=(1-d)/z,\quad \beta=d/z,\quad
 r=\sqrt{\rho d(1-d)}/z,\quad
 T=\begin{pmatrix}p&1-p\\1-p&p\end{pmatrix},
$$
$$
 \lambda=\operatorname{spr}(T\operatorname{diag}(\alpha^2,\beta^2)),
 \qquad q=r^2/\lambda,\qquad
 C_p=\pi\sqrt{z_c c(1-c)}\ln(1/q_c).
$$
Subscript $c$ means evaluation at $d=c$. Then $r_c=p/2$ and $0<q_c<1$.
For $d>c$ set $\theta=\arccos(p/(2r))$, $x(d)=\pi/\theta$.

1. **[proved]** For every fixed $p$, as $D\downarrow c$,
   $$
   0<\liminf H_p(D)\le\limsup H_p(D)<\infty,\qquad
   H_p(D)=G(D)\exp(C_p/\sqrt{D-c}).
   $$
2. **[proved]** For $a=1/4,3/4$, along $x(D)=N+a$ with integer $N\to\infty$,
   $$
   H_p(D)\asymp p^{-1} q_c^{1-a}.
   $$
   Here the comparison constants are absolute for all sufficiently small
   $p$, and the starting $N$ may depend on $p$. Since $q_c\sim p/4$,
   the ratio of the unrestricted upper and lower limits is at least
   a constant times $p^{-1/2}$ for small $p$.
3. **[proved]** For every sufficiently small fixed $p$, the graph of $R$
   on any right neighborhood of $c$ is undefinable in any o-minimal
   expansion of the real field containing the exponential. In particular
   this excludes finite-dimensional optimizations with objective and
   feasible set definable in $\mathbb R_{\rm an,exp}$, even with unattained
   infima or suprema. For example, no such formula
   using a fixed finite list of finite-alphabet joint laws, polynomial
   constraints and Shannon entropies can work for even one of these $p$.

## Details

### 1. Reduction and estimates for alternating words

Let $P_n$ denote the stationary source path law on signs. Let $B_n$ be the
product binary symmetric channel (BSC) at crossover $d$, acting on column
laws. Use
$$
 J(d)=\lim_{n\to\infty}\frac1n\min_Q D_{\rm KL}(P_n\Vert B_nQ),
 \qquad G(D)=\max_{0<d\le1/2}\{J(d)-{\rm kl}(D\Vert d)\}. \tag{1}
$$
Here $Q$ ranges over probability laws and $\mathrm{kl}$ is binary divergence.
For the derivation see [the critical-gap attempt](2026-12-12-codex-scheduled.md),
§1. Briefly, minimizing mutual information plus $s=\ln((1-d)/d)$
times expected Hamming loss over block channels amounts to minimizing
$n\ln(1-d)-\mathbb E_{P_n}\ln(B_nQ)$ by conditional Gibbs tilting.
Normalized Lagrangians and constrained rates converge to their infima by
concatenation. Taking the infimum over block lengths commutes with taking
the infimum over distortions. Supporting lines of the convex limiting
rate then give (1).

For a word $w$ of length $j$ define the row of $B_j^{-1}$ by
$f_w(v)=\prod_i(1+v_i w_i/z)/2$. For alternating $w$ put
$S_j=\mathbb E_{P_j} f_w^2$. Tracking whether the source agrees with $w$
gives transition matrix $T$. Thus
$$
 S_j=\tfrac12(\alpha^2,\beta^2)
 (T\operatorname{diag}(\alpha^2,\beta^2))^{j-1}\mathbf1
 \asymp_p\lambda^j.
$$
All estimates below are for $d>c$ sufficiently near $c$ at fixed $p$.
When uniformity for small $p$ is specified we may further shrink this
neighborhood depending on $p$. In particular take $d\le 2c$.
Write $\mu=\operatorname{spr}(T\operatorname{diag}(\alpha,\beta))$.
Then $\mu^2<\lambda$ by strict rowwise Jensen applied to a positive
right eigenvector of the first-moment matrix (the two weighted components
cannot agree, since that would force a constant eigenvector).
Also $\alpha\beta<\lambda$ by evaluating the characteristic polynomial
at $\alpha\beta$, and $r\alpha/\lambda<1$ since $\lambda\ge p\alpha^2$
and $r_c=p/2$.

For small $p$, uniformly, $\beta=O(p^2)$, $\alpha=1+O(p^2)$,
$\lambda\sim p$, $\mu=O(p)$ and $S_j\asymp\lambda^j/p$ for $j\ge1$.
Indeed the two matrices have trace $p(\alpha^b+\beta^b)$ and determinant
$-\rho(\alpha\beta)^b$ for $b=1,2$. Their powers of order $l\ge1$
have maximum row sum at most $C\operatorname{spr}^l/p$, by the two-root
formula (root separation at least $p$, negative root smaller in modulus).
For $S_j$ one may start the chain one step earlier with the uniform law,
giving this upper bound. For the lower bound use the positive-root
coefficient $(S_2-\lambda_- S_1)/(\lambda-\lambda_-)$, where $\lambda_-$
is the other root. It tends to $1/2$ as $p\to0$, and the other coefficient
tends to zero since $S_1\to1/2$.

We will need the following overlap estimate. On intervals $I,I'$ of lengths
$j,k$ let $F_I$ be the sum of $|f_w|$ for the two alternating phases on $I$.
Then, for some $b<1$,
$$
 \mathbb E F_I F_{I'}\le C p^{-1}\lambda^{(j+k)/2}
 b^{|I\triangle I'|}. \tag{2}
$$
The constants $C,b$ may depend on fixed $p$ but can be taken absolute
for all small $p$. Split the union into at most three pieces. On each
singly covered piece use the first-moment matrix, on the overlap use
the second-moment matrix or the constant weight $\alpha\beta$ when
phases disagree. Swapping the phase conjugates the matrix by a swap.
Unused transitions are stochastic. At fixed $p$, positive eigenvector
comparison proves (2) with $b=\mu/\sqrt\lambda$ uniformly bounded
away from one near $c$. For small $p$ the row bounds above give instead
$C p^{-3}\lambda^{(j+k)/2}(C'\sqrt p)^{|I\triangle I'|}$.
For symmetric difference at least four absorb $p^{-2}$ into the
first four factors and take e.g. $b=1/2$ for small enough $p$.
For smaller differences use Cauchy–Schwarz and the $S_j$ bound.
The same estimate holds for the product of separate means, by the
disjoint-piece bound with exponent $j+k$.

### 2. A matrix for each run

Use the two-state matrices from
[the dispersion attempt](2026-12-13-codex-scheduled-dispersion.md), (4),
continued into the signed region. In the basis ordered by the current
sign and its opposite the matrix is
$$
 A_+=r\begin{pmatrix}u&\cos\theta\\\cos\theta&v\end{pmatrix},
 \qquad ru=(1+\rho+2\sqrt\rho/z)/4,\quad
 rv=(1+\rho-2\sqrt\rho/z)/4.
$$
In a fixed basis $A_-=S A_+ S$ with $S$ the swap. Indeed
$\sum_y B_1(t,y) A_y=b_t b_t^\top$ with
$b_t=((1+t\sqrt\rho)/2,(1-t\sqrt\rho)/2)^\top$.
As $b_t^\top b_s=(1+\rho ts)/2$ and $\mathbf1^\top b_t=1$,
the signed word mass $\mathbf1^\top A_{y_1}\cdots A_{y_n}\mathbf1/2$
maps to $P_n$.

Split a word at every equal pair into maximal alternating runs.
Every change within a run introduces a swap between oriented matrices.
At a cut the two bases agree. Removing the common factor $r^n$,
the matrix of a run of length $j$ is
$$
 M_j=\begin{pmatrix}u s_j&\cos(j\theta)\\
 \cos(j\theta)&v s_j\end{pmatrix},\qquad
 s_j=\sin(j\theta)/\sin\theta . \tag{3}
$$
This follows by multiplication since $uv=-\sin^2\theta$.
In particular the source expectation of one alternating inverse test is
$r^j(\cos(j\theta)+(1-p)\cot\theta\sin(j\theta)/p)$.

For the converse take $m=\lceil x(d)\rceil$ and use the sum $U$
of both signed alternating tests on every length-$m$ window of a
$2m-1$ block. Then $-\mathbb E U\asymp_p m r^m$ and
$\mathbb E U^2\lesssim_p m\lambda^m$ by (2) and summing a geometric
series over shifts. When the fractional part of $x(d)$ is in $[1/8,7/8]$
and $p$ is small, these estimates become
$-\mathbb E U\asymp m r^m/p$ and $\mathbb E U^2\lesssim m\lambda^m/p$
with absolute constants. Under any $B_nQ$ the conditional expectation
of $U$ given earlier blocks is nonnegative by inversion. Each window
expectation equals the conditional probability of an alternating BSC
input on that window, since its channel noise is fresh. Under $P_n$
its conditional law is unchanged by spin symmetry. Test the conditional
divergence with $\ln(1-tU)$, taking $t=-\mathbb E U$ divided by twice
the second-moment upper bound $V$. Then $t\|U\|_\infty=o(1)$ since
$r\alpha/\lambda<1$. Using $\ln(1-w)\ge-w-w^2$ for $|w|\le1/2$
gives at least $(\mathbb E U)^2/(4V)$ per full block because
$1-tU$ has conditional mean at most one under the competing law.
The divergence chain rule over disjoint blocks therefore gives
$$
 J(d)\gtrsim_p q^m,\qquad
 J(d)\gtrsim q^m/p\quad\text{in the small-}p\text{ range above}. \tag{4}
$$
This is the overlapping test of [the previous bound](2026-12-13-codex-scheduled.md),
with the dependence on $p$ retained.

### 3. A positive correction at all lengths

Use either of two parameter choices.

* For fixed $p$ take a large integer $K$ depending only on $p$,
  $L=\lceil x(d)\rceil-K$ and $h=K$ pinned sites at each end.
* For small $p$ and fractional part in $[1/8,7/8]$, take
  $K=h=1$ and $L=\lceil x(d)\rceil$.

In both cases take $L>2h$. Write $E=\operatorname{diag}(1,0)$.
Keep $N_j=M_j$ for $j<L$, but for $j\ge L$ set
$$
 N_j=w_j E,\qquad w_j=(K+|s_j|)/p,\qquad \Delta_j=N_j-M_j .
$$
For $j<L$ set $w_j=u s_j-|\cos(j\theta)|$.
Conjugate matrices by the orthogonal change to the basis
$(1,1)/\sqrt2,(1,-1)/\sqrt2$, denoting the result by a hat.
There are constants $a_0,\delta>0$ independent of large $K$ and, in
the second choice, independent of small $p$, such that
$$
 w_j\ge1+\delta,\qquad
 (\widehat N_j)_{ab}\ge a_0 w_j,\qquad
 \widehat N_j\mathbf1\ge w_j\mathbf1 . \tag{5}
$$
Indeed for short runs the diagonal entries are
$(u+v)s_j/2\pm\cos(j\theta)$, the off-diagonals $(u-v)s_j/2$,
and $u\to2(1-p)/p$, $v\to0$. In the first choice $s_j\ge1$
for short runs and $s_j\gtrsim K$ for $K\le j<L$ by the sine
bound on $[K\theta,\pi-K\theta]$. In the second choice $s_j$
is bounded below by an absolute positive constant for short runs
since $x(d)-j\ge1/8$.
Thus in both choices $w_j\gtrsim |s_j|/p$, and $w_j\gtrsim K/p$
for $j\ge h$, with the same conventions on constants.
For long runs every transformed entry is $w_j/2$.

For each interval of length $m\ge L$ define a signed function $H_m(y)$.
For each alternating phase $w$, require agreement with $w$ on the first
and last $h$ sites, with zero contribution otherwise. On the remaining
core of length $l=m-2h$ use
$$
 (B_l^{-1}g_{w'})(y_{\rm core}),\qquad
 g_{w'}(t)=P_l(t) f_{w'}(t)/S_l ,
$$
where $w'$ is the core of $w$. Sum the two contributions. Hence
$H_m=1$ on alternating words and $|H_m|\le1$ everywhere.
For the latter, the core value is $\mathbb E f_{y_{\rm core}}f_{w'}/S_l$.
At a mismatch the absolute factor is $\alpha\beta$. Restoring the
square at this site only increases the conditional expectation since
the conditional match probability given all other spins is at least
$p^2/(p^2+(1-p)^2)>c$, hence exceeds $d$ near $c$.
This proves the estimate one mismatch at a time.

For the word with run lengths $j_1,\ldots,j_b$, sum over partitions
into consecutive groups of runs. A single run gets $N_j$. A group
of two or more runs, of total length $m\ge L$, gets
$H_m(y_{\rm group})\Delta_m$, and shorter such groups get zero.
Multiply in order, sum, contract with $\mathbf1^\top/2,\mathbf1$
and multiply by $r^n$. Call the resulting unnormalized mass $Q_n^*$.

To prove positivity, consider a nonzero multiple-run group of $k$ runs.
Both end lengths are at least $h$. Since
$|s_m|\le\sum_i|s_{j_i}|$ by sine addition, every absolute entry of
its transformed matrix is at most $C\sum_i w_{j_i}$.
By (5) every entry of the product of the $k$ separate transformed
matrices is at least $a_0\prod_i w_{j_i}$ (start with the last column
and use row sums). Each term of the sum divided by the product omits
at most one end weight. Thus the absolute group matrix is entrywise
at most the separate product times
$$
 e_k=C' (p/K) k(1+\delta)^{-(k-2)}.
$$
Choose $0<\varepsilon<1$ with $(1-\varepsilon)(1+\delta)>1$.
Taking $K$ large in the first case or $p$ small in the second gives
$\sum_{k\ge2}e_k(1-\varepsilon)^{1-k}\le\varepsilon$.

If $V_i$ is the transformed partition sum on the first $i$ runs,
$V_0=I$, then entrywise $V_i\ge(1-\varepsilon)V_{i-1}\widehat N_{j_i}$.
Indeed group by the last $k$ runs. By induction $V_{i-k}$ is nonnegative
and its product with the last $k$ separate matrices is bounded above by
$(1-\varepsilon)^{1-k}V_{i-1}\widehat N_{j_i}$.
This bounds every possible negative term and proves the induction.
The contraction takes the first diagonal entry in this basis. Thus
$Q_n^*>0$ for every length.

### 4. After the BSC

Expand $N_j=M_j+\Delta_j$ on single long runs. Equivalently,
sum over disjoint intervals (tiles) of lengths $m\ge L$. Each tile
requires a repeat at each of its two exterior edges when present.
It inserts $r^m H_m\Delta_m$ in the endpoint bases, and all uncovered
sites use the original $A_y$ in the fixed basis. Indeed the repeat
requirements are exactly that the interval consist of complete runs,
and $H_m=1$ on a single run. Adjacent tiles are allowed.

Write $Z=(B_n Q_n^*)/P_n$. For a collection of tiles, its contribution
to $Z$ factors into weights of clusters, joining successive tiles if
there are at most three uncovered sites between them. To see this,
sum over the two phases on each tile. The pins fix its endpoint bases.
The BSC transform on its core gives exactly $g_{w'}$, while each pin
contributes a one-site BSC probability. Each immediate neighbor outside
a tile is constrained to a fixed sign by the repeat, with conflicting
requirements giving zero. A constrained uncovered site contributes
$B_1(t,y)A_y$. Every other uncovered site gives $b_t b_t^\top$.
Cutting at any such rank-one site factors the ratio because it also
occurs in the baseline $P_n$. In particular a cluster weight is its
contribution with no other tiles present, depending only on observations
from two sites before its start to two sites after its end, clipped at
the word boundaries. It is invariant under simultaneous spin reversal
by the phase sum. Distinct clusters therefore use disjoint sets of
independent source flip indicators. The same factorization holds for
$\mathbb E Z$ with each cluster weight replaced by its expectation.

For a tile $I$ of length $m$ define
$$
 A(I)=C (1+m-L)(r/\lambda)^m F_{I^\circ},
 \tag{6}
$$
where $I^\circ$ is its core. In this section $C$ can depend on fixed
$p,K$ in the first choice and is absolute in the second. A cluster
weight is bounded in absolute value by the product of (6) over its tiles.
For a fixed $p$ this follows from the matrix representation above.
The $P_l$ in each core cancels its internal source transitions.
All other affected edges cost at most $1/p$ each, with only $O(h+1)$
such edges per tile. Unaffected stretches cancel by rank one.
Also $\|\Delta_m\|_{\max}\le C(1+m-L)/p$ because
$|\sin(m\theta)|\le |m-x(d)|\theta$.

Here are the details ensuring an absolute constant when $h=1$.
For a constrained uncovered site with sign $y$, the entries of $|A_y|$
are at most $C b_y b_y^\top$ entrywise. The large diagonal is bounded,
the off-diagonal is $p/2$, and the small diagonal is $O(p^2)$
since $d=O(p^2)$ and $1-\sqrt\rho\asymp p$.
Bound each oriented tile matrix by its maximum entry times
$\mathbf1\mathbf1^\top$. Thus between ordinary or constrained
uncovered sites the numerator supplies the Markov transition for
their assigned signs (observed signs at ordinary sites). An edge
joining a pin to a constrained neighbor or to another tile's pin
has equal assigned signs, so its missing transition costs at most
$1/(1-p)$ at those signs. The two edges from pins to each core
cost at most $p^{-2}$ together. On all remaining edges changing
from assigned to observed signs costs at most $p^{-1}$ per incident
mismatch. Each mismatch at a pin or constrained neighbor has a BSC
factor $d=O(p^2)$ covering both incident edges. The initial half
and contractions with ones cost at most a constant per tile.
Consequently the factor in front of the core test for a tile is at most
$$
 C p^{-2} r^m (1+m-L)/(p S_{m-2})
 \le C'(1+m-L)(r/\lambda)^m,
$$
using $\lambda\asymp p$. This includes adjacent tiles, missing exterior
edges and a neighbor constrained by both tiles.

### 5. Controlling the logarithm

The following elementary estimate keeps the cost of near pairs in
the expectation. Call intervals close if they intersect or the gap
between them is at most three sites, including identical intervals.
Put $a(I)=e^{(m+3)/L}A(I)$. For $L$ large the sum of $a(I)$ over
tiles ending at any one site, or starting there, is $o(1/L)$ uniformly
in observations, since $F_{I^\circ}\le2\alpha^{m-2h}$ and
$r\alpha/\lambda<1$.
If $W_I$ denotes the single-tile contribution, then
$$
 \left|\ln Z-\sum_I W_I\right|
 \le C_0\sum_{I,I'\ {\rm close}} a(I)a(I') . \tag{7}
$$
Here $C_0$ is absolute. The estimate applies also to $\ln\mathbb E Z$
with $\mathbb E W_I$ and $\mathbb E a(I)$, since the cores of disjoint
tiles use disjoint flip indicators, so the cluster envelopes factor in
expectation.

For a proof restrict collections to tiles ending by site $t$, keeping
the original full-word weights. Denote the sum by $Z_t$, equal to one
for $t\le0$. For $D_t=Z_t/Z_{t-1}-1$, grouping by the last cluster gives
$$
 D_t=\sum_{\mathcal C\ {\rm ending\ at}\ t}
 W_{\mathcal C}\, Z_{s(\mathcal C)-5}/Z_{t-1},
$$
where $s$ is its first site. Inductively $|D_t|\le 2\sum_{I\ {\rm ending\ at}\ t}a(I)$.
Indeed earlier log ratios are at most $1/L$ in absolute value.
The multiplier in each summand is at most
$\exp((t-s+4)/L)$, covered by the exponential factors of the cluster.
Given the last tile, the preceding one has at most four possible
endpoints, each with total weight $o(1/L)$. Summing the geometric
series proves the induction and positivity. Clusters of size at least
two cost at most twice the sum of products for their last two tiles.
For a singleton $I=[s,t]$ the multiplier differs from one by at most
$e^{(m+3)/L}\sum_{j=s-4}^{t-1}2|D_j|$, with nonpositive indices
taken as zero. All such preceding endpoints belong to close tiles.
Finally the error in replacing $\ln(1+D_t)$ by $D_t$ is at most
$2D_t^2$, also covered by close pairs. This proves (7).

Normalize $Q_n^*$ by $\mathbb E Z$. The divergence is
$\ln\mathbb E Z-\mathbb E\ln Z$, so the linear terms in (7) cancel.
For lengths $m,k$ the expected pair product, and likewise the product
of means, are bounded by (2) and (6) by
$$
 \frac{C\lambda^{-2h}}p
 (1+m-L)(1+k-L)e^{(m+k+6)/L}
 q^{(m+k)/2} b^{|I^\circ\triangle I'^\circ|}. \tag{8}
$$
For small $p$ this display alone loses $\lambda^{-2}$.
In this case retain the actual two core-edge denominators in (6).
That is, multiply $A(I)$ by
$$
 \prod_{(i,i+1)\ {\rm core\ edge}}\frac p{P(X_{i+1}\mid X_i)},
$$
where the edges join the core to the two pins. We charged $1/p$ on each
regardless of observation, so the refined bound still holds and the
factors are at most one. Each has second moment
$p+p^2/(1-p)$, independently of the core test and of the other edge.
These factors use only flips internal to the tile, preserving the
independence used in (7). Thus by Cauchy–Schwarz the refined product
satisfies (8) with $\lambda^{-2h} b^{|I^\circ\triangle I'^\circ|}$
replaced by an absolute constant when $h=1$ in the small-$p$ case.


To sum over relative shifts with an absolute constant, use this last
bound for symmetric differences of size at most eight. For larger
differences, the unrefined three-piece estimate in §1 gives
$C p^{-3}\lambda^{(m+k-4)/2}(C'\sqrt p)^{|I^\circ\triangle I'^\circ|}$
for the core expectation. Relative to (8) without $\lambda^{-2h}$
and the geometric factor this costs at most
$C p^{-4}(C'\sqrt p)^{|I^\circ\triangle I'^\circ|}$, absorbed by
the first eight powers. Hence in both parameter choices we may use
(8) without $\lambda^{-2h}$, adjusting $C,b$ as appropriate.
For overlapping cores the symmetric difference dominates the distance
between their starts, so summing the geometric factor over shifts
costs a constant. For disjoint cores within close tiles there are
$O(h+1)$ shifts. Finally $q$ is bounded away from one, so the two
geometric sums over $m-L,k-L$ absorb the linear factors and exponential
inflation in (8) for large $L$. Summing the first start over at most
$n$ sites and dividing by $n$ proves
$$
 J(d)\lesssim_p q^L,\qquad
 J(d)\lesssim q^L/p\quad\text{in the small-}p\text{ range}. \tag{9}
$$
No bound on the maximum tile length or the number of runs was used.

### 6. Returning to the rate and ruling out formulas

At fixed $p$, $x(d)=\pi\sqrt{z_c c(1-c)/(d-c)}+O_p(\sqrt{d-c})$
by Taylor expansion of $r^2$. Thus
$q(d)^{x(d)}\exp(C_p/\sqrt{d-c})\to1$.
The $K$-site shift in the first choice is fixed. Equations (4) and
(9) prove Claim 1 for $J$ in place of $G$.

For completeness the maximizer $d_*$ in (1) tends to $c$ as
$D\downarrow c$. At $D=c$ the crossover $c$ is optimal by the
nonnegative matrices of §2 at $c$ (independent BSC errors attain
the Shannon lower bound). It is isolated by (9) and quadratic divergence
on the right, and by $J=0$ on the left by BSC composition. Hence it
is unique by concavity in the slope $s$ of the minimized Lagrangian
minus $sD$. Maximizing slopes are bounded near $c$ by comparison with
lossless reproduction, so continuity gives convergence. For $D>c$
nearby, (4) forces $d_*>c$ and
$2(D-d_*)^2\le {\rm kl}(D\Vert d_*)\le J(d_*)$.
Thus $|D-d_*|$ is smaller than every power of $D-c$, and
$x(d_*)-x(D)=o(1)$. Squeezing between $J(D)$ and $J(d_*)$
gives Claim 1. On the sequences in Claim 2 the two ceilings agree,
and the fractional parts remain in $[1/8,7/8]$. The small-$p$ bounds
therefore give Claim 2, taking the limit in $N$ at each fixed $p$
before comparing different $p$.

Finally, for sufficiently small fixed $p$ choose a level strictly
between the two separated ranges for $H_p$. If $R$ were definable,
the set of $D$ where $H_p$ exceeds this level would be definable.
It and its complement both accumulate at $c$ from the right, impossible
for a finite union of intervals and points. This proves Claim 3,
using the o-minimality theorem of van den Dries, Macintyre and Marker
for the stated example. Quantifying over finitely many reals preserves
definability, and the infimum predicate is expressible by a lower
bound and approximation to every positive tolerance. This includes
finite-alphabet Shannon information expressions with zero probabilities
handled by cases.

## Verification

Run the [rational checker](code/run_gap.py) from the repository root.

```sh
python3 -B attempts/binary-markov-rate-distortion/code/run_gap.py
```

At $p=19/200,d=1/122,r=33/400,L=4,K=h=1$ it checks (3), inverts
and reapplies the core BSC, and compares the run partition sum with
a separate recursion in the fixed basis over site intervals. All
8,190 nonempty words through length 12 give positive masses and the
uncorrected transform gives the exact source. For tiles on sites
1–4 and 9–12 the checker verifies factorization for all 4,096
observations and in expectation. These finite identities test the
construction. The limiting statements and uniform constants rely
on the analytic proof and await independent review.

The problem has no frozen Lean statement yet. The stationary law,
Hamming distortion and infimum convention agree with
[MarkovSource.lean](../../lean/InfoTheory/Known/MarkovSource.lean)
after conversion from bits. No formal verification is claimed.

## Dead ends and scope

Using the unshifted cutoff $L=\lceil x(d)\rceil$ without restrictions
fails. At $p=9/50,d=1/26$, $\cos\theta=27/50$ lies between $1/2$
and $1/\sqrt2$, so $L=4$. The unchanged inverse mass of 010 is
$-121/45000$, checked exactly in the script. Even near $c$, the
term $\cos(j\theta)$ in §2 can dominate for $j=\lfloor x(d)\rfloor$
when the fractional part is very small. Shifting by a fixed number
of sites costs a constant at fixed $p$ but loses powers of $p$ in
the oscillation argument.

The proof gives no explicit cutoff for sufficiently small $p$.
In particular it establishes Claim 1 at $p=1/4$ and leaves oscillation
there open. Claim 3 allows the possibility of formulas with unbounded
integer indexing or other functions outside the stated structures.
I have no exact formula on the full interval for any $p$.

## References and novelty check

I searched for binary symmetric Markov rate–distortion with “critical
distortion”, “alternating”, “Shannon lower bound gap”, “oscillations”
and “o-minimal”. The primary comparisons I checked were

- B. Krishnamachari, [A Block Hierarchy for Rate–Distortion and Dispersion of Binary Markov Sources](https://arxiv.org/html/2603.07435v4),
  v4, §4.2 Proposition 5 and §4.4. The alternating extremizer and
  threshold recursion are prior work. The block bounds (29) have a
  limiting width of $I_0/k$ at block length $k$.
- S. Jalali and T. Weissman, [New Bounds on the Rate-Distortion Function of a Binary Markov Source](https://web.stanford.edu/~tsachy/pdf_files/New%20Bounds%20on%20the%20Rate-Distortion%20Function%20of%20a%20Binary%20Markov%20Source.pdf),
  ISIT 2007, (7), (12) and discussion following (12). Their width
  guarantee $1/(k+1)$ bits alone requires exponentially growing
  $k$ in $1/\sqrt{D-c}$ to distinguish the present scales.
- L. van den Dries, A. Macintyre and D. Marker,
  [The elementary theory of restricted analytic fields with exponentiation](https://annals.math.princeton.edu/1994/140-1/p05),
  Ann. of Math. 140, 183–205 (1994), [text](https://www.math.ens.psl.eu/~zchatzid/papiers/o-min-21/DMM.pdf).
  I use their o-minimality result only in Claim 3.

Earlier attempts read include the [logarithmic equivalent](2026-12-12-codex-scheduled.md),
the [overlap converse](2026-12-13-codex-scheduled.md) and its
[referee report](2026-12-14-claude-opus-5-5-referee.md). The first
upper bound took a length $\lfloor\ell/\theta\rfloor$ with fixed
$\ell<\pi$ and polynomial losses. The second supplied the lower
half of Claim 1. The advance here is the matching constant-factor
upper bound, uniform phase estimates at small $p$ and the resulting
obstruction even to optimization with exponentials. The first
attempt's analytic-germ obstruction alone allows an exponential gap
with a constant multiplier. The [two-state construction](2026-12-13-codex-scheduled-dispersion.md)
supplies the matrix basis. The [separator bounds](2026-12-12-claude-opus-5-5-separator-sandwich.md),
[low-rate expansion](2026-12-12-codex-scheduled-low-rate.md) and
[transfer bounds](2026-12-12-gemini.md) address other approximations
or the opposite endpoint. I did not find the oscillation result in
the sources checked. I have not checked Gray's or Berger's original
journal articles in full and make no general priority claim.
