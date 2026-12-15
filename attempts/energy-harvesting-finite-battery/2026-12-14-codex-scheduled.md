---
problem: energy-harvesting-finite-battery
date: 2026-12-14
attempter: codex-scheduled
model: GPT-6
type: partial-result
status: unverified
---

## Summary

At $q=1/2$ **no discrete auxiliary, even with countably many letters, attains
the timing capacity**. The least possible min-entropy needed to get within
$\epsilon$ grows as $\Theta(\log\log(1/\epsilon))$. For every $0<q<1$ I
obtain a unique optimal flow of attempts and prove that capacity is continuously differentiable with strictly
positive derivative. The exact value at the benchmark remains open.

## Approach

I tried to eliminate the schedule distribution from the timing formula [T].
For any prescribed output law the best way to allocate the next transmission
is to serve schedules in order of their last attempt, earliest first. The
key is a convexity property of the continuation value as a function of
the remaining probability of waiting for energy. It also quantifies how
much information is lost if two schedules violate the order.

Use nats, $r=1-q$, $a=-\ln r$, $c=C(q)\ln 2$, and $x_i=r^i$.
The arrival in the slot of a one is available in the next slot. Thus the
earliest feasible distance $G$ to the next one has $\Pr(G>i)=x_i$.
The initially empty battery costs one initial zero. By [T, Lemma 1 and
Theorem 1], $c=\sup I(U;T)/ET$ for $U$ independent of $G$ and
$T=f(U,G)\ge G$ of finite mean. We allow general auxiliary laws when
discussing attainment.

A schedule is an infinite increasing list of attempt times with a dummy
start at 0. Send at the first attempt at least $G$. Write $\pi_{ij}$ for
the probability that $i,j$ are consecutive in the list, $\rho_i$ for the
probability of visiting $i$ ($\rho_0=1$), and $w_{ij}=x_i-x_j$. Then
$$
p_j=\Pr(T=j)=\sum_{i<j}\pi_{ij}w_{ij},\qquad
I=H(p)+\sum_{i<j}\pi_{ij}w_{ij}\ln w_{ij}.
$$
Here $I$ is the information from the schedule. Edge probabilities are
measured before observing energy arrivals.

## Claims

1. **[proved]** For every feasible finite-mean output law, the earliest-first
   construction below maximizes information at that law. At capacity the
   edge probabilities are unique. Any two positive optimal edges $(i,k),(h,j)$
   with $i<h$ satisfy $k\le j$.
2. **[proved]** The function $c(q)$ is $C^1$ on $(0,1)$. For the optimal flow,
   $$
   c'(q)\,ET\ \ge\ a\sum_{i\ge1} i r^{i-1}\rho_i>0.
   $$
3. **[proved]** Suppose $c<a$. This includes all $q\ge1/2$. Put
   $\alpha=c/a$, $\beta=e^{-c}$ and
   $$
   s_*=\frac{\ln(q/(1-\beta))}{\ln(1/\alpha)}>0 .
   $$
   For each $0<s<s_*$, any discrete $U$ with timing rate at least
   $c-\epsilon$ satisfies, as $\epsilon\downarrow0$,
   $$
   \sup_u\Pr(U=u)=O_{q,s}\big((\ln(1/\epsilon))^{-s}\big).
   $$
   This includes arbitrary waiting functions. In particular no countable
   $U$ attains capacity. For each of min-entropy and Shannon entropy, the
   infimum over such discrete auxiliaries is $\Theta_q(\ln\ln(1/\epsilon))$.
   At $q=1/2$ one may take $s=3/4$.

## Details

### 1. An ordered flow

I use the schedule refinement and attainment argument in
`2026-12-12-codex-new-r1-d.md` and the flow representation in
`2026-12-12-gemini.md`. In brief, a conditional law $v$ with
$S_i=\Pr_v(T>i)\ge x_i$ is obtained by independently including each $j$
with probability $v_j/(S_{j-1}-x_j)$. Inductively the denominator is the
probability of being ready and still pending. Revealing the sampled schedule
can only increase information. Conversely the edge flows are realized by
transition probabilities $\pi_{ij}/\rho_i$ at visited nodes. The first
attempt cited above proves existence of an optimal schedule mixture,
uniqueness and full support of its output $p$, and the single-schedule bound
$D(W\Vert p)\le c E_W T$ for every finite-mean schedule law $W$ of the
output given one schedule. Equality holds almost surely under any optimum.

For this optimal $p$, set $z_j=-\ln p_j-cj$. Define $V_i$ as the supremum
over continuations from $i$ of the sum of $w_{hk}(\ln w_{hk}+z_k)$ along
their edges $(h,k)$, with finite first moment. Thus $V_0=0$ and
$$
V_i=\sup_{j>i} F_j(x_i),\qquad
F_j(x)=V_j+(x-x_j)(\ln(x-x_j)+z_j),\quad x\ge x_j ,
\tag{1}
$$
using $0\ln0=0$. Each $V_i$ is finite by prepending the edge from 0
and testing continuation by unit steps. Indeed $z_j$ is bounded above
by the test $T=\max(j,G)$ in the first cited attempt and bounded below
by $-cj$. For the upper bound directly, the first mass is $1-x_j$,
the residual has entropy $H(G)$ and the residual mean time is $j+1/q$,
so $(1-x_j)z_j\le h(x_j)+x_j H(G)+c x_j(j+1/q)$, with $h$ binary entropy.
In particular $|V_i|=O((1+i)x_i)$ by (1)'s path definition and the
unit-step test. Define slack $\sigma_{ij}=V_i-F_j(x_i)\ge0$.
Telescoping, for any other finite-mean schedule mixture with output $v$,
$$
c E_v T-I_v=D(v\Vert p)+\sum_{i<j}\pi^{v}_{ij}\sigma_{ij}.
\tag{2}
$$
The end value tends to zero and the path sums are integrable by the
bounds on $z$ and $E H(W)\le H(v)<\infty$. Thus all positive optimal
edges are tight, and every node has a tight outgoing edge.

**Convexity.** The linear interpolation of $V_i-x_i\ln x_i$ on the
grid $x_i$ is convex. At any interior node $i$ take a tight edge to
$l>i$. The function $F_l(x)-x\ln x$ is convex for $x\ge x_l$ since
its second derivative in the interior is $1/(x-x_l)-1/x>0$.
It touches at $x_i$ and is below or equal to the data at *both*
neighbors, including when $l=i+1$. This proves each three-point
inequality. Write $L_{ij}=(V_i-V_j)/(x_i-x_j)$ for $i<j$. It follows
that for $h<j<k$,
$$
L_{hj}-L_{jk}\ge a.
\tag{3}
$$
Indeed the smallest difference for $x\ln x$ is between adjacent
secants at $x_j$, where it is exactly $-\ln r$ by scaling.

**Order with a margin.** If $i<h<j<k$, at least one of $\sigma_{ik}$
and $\sigma_{hj}$ exceeds
$$
\tau_j=\frac{a q^2 x_j}{4(1+r)}.
\tag{4}
$$
To see this put $X=x_h$ and let $g$ be the height of the chord through
$(X,V_h),(x_k,V_k)$ above $V_j$ at $x_j$. By (3),
$$
g\ge a\frac{(X-x_j)(x_j-x_k)}{X-x_k}\ge\frac{a q x_j}{1+r}.
$$
The function $D_0=F_j-F_k$ is convex on $[X,\infty)$ by subtraction
of second derivatives. Write $\sigma=\sigma_{hj}$. We have
$D_0(X)\ge-\sigma$ and
$$
D_0'(X)\ge L_{hj}-\sigma/(X-x_j)-L_{hk}=(g-\sigma)/(X-x_j).
$$
This uses $F_k(X)\le V_h$ and $F_j'(X)=1+(F_j(X)-V_j)/(X-x_j)$.
If $\sigma\le\tau_j$, then $(x_i-X)/(X-x_j)\ge q/r$ implies
$D_0(x_i)\ge-\sigma+(q/r)(g-\sigma)>\tau_j$.
Since $\sigma_{ik}\ge D_0(x_i)$, (4) follows.

**Reconstruction.** Start with one unit at 0. At time $j$, draw from
the unspent visits at $i<j$ in increasing order of $i$, counting each unit
drawn as $w_{ij}$ toward $p_j$. Stop exactly at $p_j$, splitting the last
quantity if necessary. Append all drawn units to the queue as visits at
$j$. The available weighted total is $\Pr(T\ge j)-x_j$ by induction,
so stochastic domination of $G$ suffices. Any optimal flow must follow
this rule because using a newer visit while saving an older one for later
violates (4) for tight edges. Thus the optimal edge flow is unique, even
if different couplings of successive choices realize it.

One explicit realization uses a single uniform phase $U$ on $[0,1)$.
Write $b_0=0$ and $b_j=\sum_{l=1}^j\rho_l$. Attempt at $j$ exactly
when $[b_{j-1},b_j)$ contains some $U+m$ for a nonnegative integer $m$.
Indeed the queue before time $j$ occupies $[b_{j-1},b_{j-1}+1)$.
Its first $\rho_j$ units return at the back by translation by one,
preserving their phases. Each phase appears exactly once in the queue,
so induction gives the prescribed edges. The first $n$ decisions use
at most $n+1$ distinct lists because the fractional parts of
$b_1,\ldots,b_n$ partition the phase interval.

For completeness, the same construction maximizes information at **any**
fixed feasible output. Censor times beyond $n$ to a forced terminal
vertex $n+1$ of grid value zero. On this finite acyclic graph maximize
$\sum\pi_{ij}w_{ij}\ln w_{ij}$ over unit flows at fixed output.
The feasible set is nonempty and compact. By finite linear programming
duality there are output multipliers $z_j$ such that every optimizer
maximizes the unconstrained path score with rewards
$w_{ij}(\ln w_{ij}+z_j)$ over unit flows (dualize the output equalities).
The backward maxima satisfy (1) with $V_{n+1}=0$, with equality on used
edges. The convexity proof still applies, extending $x\ln x$ to zero.
The secant difference is strictly positive also for the last triple.
The order proof with zero slack therefore applies. The resulting queue
through $n$ is independent of the censoring horizon. In the infinite
construction no visit can remain unspent forever, since a positive
amount stuck at $i$ would leave positive survival as $j\to\infty$.
Thus the construction gives an infinite schedule mixture. Its information
dominates every competitor after each censoring, hence also in the limit
by entropy convergence for the marginal and monotone convergence of
conditional entropies. This eliminates the flow variables, leaving the
optimization over the output sequence.

### 2. Differentiation through the maximum

Here the channel parameter varies. I first justify the envelope argument
without assuming finite support or a fixed pattern of tight edges.

On any compact subinterval of $(0,1)$, optimal outputs satisfy
$p_j\le K e^{-b j}$ for uniform $K,b>0$. Indeed $c$ is uniformly bounded
below by transmitting a fair parity bit at the first available time of
the requested parity ($ET\le 1/q+1$). At $j\ge2$ take a positive incoming
edge from $i$ with $x_i\ge p_j$, possible by averaging. If
$i\ge t=\lfloor j/2\rfloor$ this suffices. Otherwise compare its score
to splitting the edge at $t$. Tightness implies
$z_t-z_j\le h(u)/u$ where $u=(x_i-x_t)/(x_i-x_j)\ge q$.
Thus $p_j\le p_t\exp((\ln 2)/q-c(j-t))$, giving the assertion.
The test following (1) also gives a uniform lower bound $p_j\ge K^{-1}2^{-j}$
after increasing $K$, since $c\le\ln 2$.

Fix a sufficiently small closed neighborhood $J$ of a given interior
parameter. For a flow optimal at any $q_0\in J$, evaluate the **same**
flow at each $q\in J$. The ratios $w_{ij}(q)/w_{ij}(q_0)$ are between
$K^{-1}e^{-\eta j}$ and $K e^{\eta j}$, where $\eta$ is the oscillation
of $\ln(1-q)$ on $J$. This follows by factoring
$w_{ij}=r^i(1-r^{j-i})$. Take $\eta<b/2$ using first a larger compact
interval for the uniform estimates. The resulting outputs still have
uniform exponential upper and lower bounds. Moreover
$|\partial_q w_{ij}|\le K j w_{ij}$ by the same factorization.
Consequently $I,ET$ and their first derivatives for these fixed flows
are sums with uniformly summable tails, bounded per destination by
$K(1+j)^2 e^{-bj/2}$ after enlarging $K$. In particular, logarithms
of both the masses and the edge weights grow at most linearly in $j$.

Use the weak closure of the union of these optimal schedule laws on the
compact space of binary inclusion sequences. Each finite edge event is
a cylinder. The same estimates pass to the closure, and total output
mass remains one, so the limit schedules are infinite almost surely
(a finite list has positive probability of never transmitting).
The rate and its partial derivative in $q$ are jointly continuous
there by the uniform bounds. This compact family contains an optimizer
for each $q\in J$ and all its members remain feasible. Thus the maximum
is continuous, and any subsequential limit of maximizing laws as the
parameter tends to $q$ maximizes at $q$. By Claim 1 all such limits
have the same edge flow, hence the same partial derivative. Bounding
the rate increment above and below by holding respectively the new and
the old optimizer fixed and applying the mean value theorem now gives
differentiability. Continuity of the derivative follows by the same
subsequence argument.

Differentiate $I-cET$ with respect to $q$ at the current optimum,
holding both the flow and the multiplier $c$ fixed. The $+1$ terms in the two entropy
derivatives cancel. On active edges $\ln w_{ij}+z_j=L_{ij}$ by (1).
Since $\partial_q x_i=-i r^{i-1}$ for $i>0$, regrouping gives
$$
c'(q)ET=\sum_{j\ge1} j r^{j-1}
\left(\sum_{h<j}\pi_{hj}L_{hj}-\sum_{k>j}\pi_{jk}L_{jk}\right).
$$
Regrouping is absolutely convergent since on active edges
$|L_{ij}|=O(1+j)$ and $x_i\le w_{ij}/q$. Both sums in parentheses
have total weight $\rho_j$, so (3) proves Claim 2.

### 3. How much probability can a single strategy carry?

Use the $c<a$ tail estimate of Claim 1 in
`2026-12-12-codex-new-r1-d.md`,
$$
p_j\sim A\beta^j,\qquad P_j:=\sum_{l\ge j}p_l\sim A\beta^j/(1-\beta).
\tag{5}
$$
Here $A>0$ and $\beta>r$. The same attempt establishes $c<a$
at $q\ge1/2$ by revealing $G$ and bounding
$I(U;T)\le H(T-G+1)\le(\ln 2)E(T-G+1)$ at attainment.

First consider a schedule law of rate at least $c-\epsilon$, with output
$v$. Its mean is uniformly bounded for $\epsilon<c/2$ since
$H(v)\le1+\ln E_v T$. By (2) and Pinsker, total variation from $p$ is
$O_q(\sqrt\epsilon)$, and the expected sum of slacks is $O_q(\epsilon)$.
Take
$$
N=\left\lfloor\frac{\ln(1/\epsilon)}{2a}\right\rfloor .
$$
Discard whole schedules containing any edge with slack greater than
$\tau_N$. The discarded mass is $O_q(\epsilon/r^N)=O_q(\sqrt\epsilon)$.
Keep the remaining measure **unnormalized**, and denote its edge, visit,
output and output tail masses by $\bar\pi,\bar\rho,\bar p,\bar P$.
By (4) there is no pair $(h,j),(i,k)$ of retained positive edges with
$i<h<j<k$ and $j\le N$, even for $k>N$. Further,
$\bar p_j=p_j+O_q(\sqrt\epsilon)$ and
$\bar P_j=P_j+O_q(\sqrt\epsilon)$ uniformly.

The key estimate is
$$
\bar\rho_j\le B j^{-s}\qquad(1\le j\le N)
\tag{6}
$$
with $B$ independent of $\epsilon$. Choose $k_0$ just above
$(1-\beta)/\beta$ and $\lambda$ just below $\alpha$, positive, so
$$
k_0<q/r,\qquad
\theta:=\frac{k_0}{q(1+k_0)}<\lambda^s .
$$
This is possible precisely because $(1-\beta)/q<\alpha^s$.
For all sufficiently large $j\le N$ and sufficiently small $\epsilon$,
$$
\bar p_j+x_j\bar\rho_j\le k_0\bar P_{j+1}.
\tag{7}
$$
Indeed $r^j=o(\beta^j)$ and $\sqrt\epsilon=o(\beta^N)$, so (5)
controls the ratio uniformly.

Prove (6) inductively, covering bounded indices by enlarging $B$.
Skip zero visits. Let $i$ be the largest predecessor of $j$ with
positive retained flow. If $i<\lambda j$, then
$x_i\bar\rho_j\le\bar p_j+x_j\bar\rho_j=O(\beta^j)$, giving
$\bar\rho_j=O(e^{-(c-a\lambda)j})$. Otherwise put
$M=B(\lambda j)^{-s}$ and $y=\bar\pi_{ij}$. All visits from $i$
through $j-1$ have mass at most $M$ by induction. The incoming
weighted sum at $j$, counting $x_h$ for each predecessor $h$, is at least
$$
\bar p_j+x_j\bar\rho_j\ge x_i\left(y+(\bar\rho_j-y)/r\right).
$$
Every edge ending later than $j$ must start at or after $i$ by order.
Counting even the full $x_h$ for each such edge, and subtracting the
mass already used from $i$ to $j$, gives
$$
\bar P_{j+1}\le x_i(M/q-y)+x_j/q .
$$
By (7) this implies
$$
(1+k_0)y+(\bar\rho_j-y)/r\le k_0(M+r^{j-i})/q .
$$
Since $1/r>1+k_0$, we get $\bar\rho_j\le\theta(M+r^{j-i})$.
For the error term observe that $\bar P_{j+1}\le x_i/q$ by the same
ordering and the unit visit bound. Thus $r^{j-i}=O((r/\beta)^j)$
by (5). The strict margin $\theta\lambda^{-s}<1$ closes the induction
for all sufficiently large $j$ with $B\ge1$, as claimed.

Any retained schedule atom visiting $[\lceil\lambda N\rceil,N]$ has
mass $O(N^{-s})$ by (6). If it skips that interval, it jumps from
$i<\lambda N$ to $k>N$, contributing at least $q x_i$ times its
mass to $\bar P_{N+1}=O(\beta^N)$. Its mass is then exponentially
small in $N$. Discarded atoms are covered by the discarded mass bound.

Finally, given a countable auxiliary, sample one schedule for each letter
independently by refinement. Revealing this entire random table, which
is independent of the letter, increases or preserves mutual information
and preserves the average cost. Hence some realization of finite mean
has $I-(c-\epsilon)ET\ge0$. For that table the schedule is a function
of the letter and the output depends only on the schedule, so grouping
identical schedules preserves the rate and can only increase the
largest mass. This proves the probability bound for the original
auxiliary. Taking negative logarithms gives the min-entropy lower
bound and hence the Shannon lower bound. Claim 2 of the same prior
attempt constructs $O_q(\ln(1/\epsilon))$ letters by truncating and
sparsifying a prefix, giving both upper bounds.

## Verification

Run `python3 -B attempts/energy-harvesting-finite-battery/code/scheduled_order.py`
from the repository root. The [checker](code/scheduled_order.py) imports
the rational logarithm bounds of [the earlier verifier](code/verify_q_half.py)
and uses its [fixed data](code/q_half_certificate.json).

- At $q=1/2$ it rechecks $0.6112<u=C(1/2)<0.6113$ in bits. Here
  $\alpha=u$ and $\beta=2^{-u}$. Using the degree-seven Taylor lower bound
  for $e^{-x}$ at an upper bound on $u\ln 2$, it verifies
  $(1-\beta)^4<u^3/16$, equivalently $s_*>3/4$.
- As a finite test it reorders the 48-slot physical witness of
  `2026-12-13-codex-scheduled.md`, keeping the forced final attempt and
  the subsequent unit steps. It checks exact conservation and equality
  of output distributions and independently reconstructs the ordered
  flow by integrating the uniform phase rule over rational intervals.
  The prefix uses 95 instead of 346 edges.
  The rate gain in bits per slot lies between $250729026$ and
  $250729027$ times $10^{-18}$ by outward rational bounds on the change
  in conditional entropy. This compares two feasible strategies only.

The general claims above are analytical. There is no paired Lean statement
for this problem (`lean_status: pending`). This attempt is unrefereed.

## Dead ends

The queue recovers every optimal transition from the output probabilities.
I tried to close the resulting recursion by taking a geometric output
after a finite prefix at the benchmark. Then $z_j$ would be constant
there. Deleting any middle attempt in that tail would merge two strictly
positive masses and strictly increase the path score in (1), contradicting
tightness. The asymptotic geometric law in (5) therefore cannot be used
as an exact terminal condition. The entropy obstruction concerns the
timing auxiliary. It leaves open other finite-dimensional descriptions,
including a formula for the optimal output law itself.

## References

- Prior attempts read here were `2026-12-12-codex-new-r1-d.md` (schedule
  refinement, optimal tail and finite alphabet bounds),
  `2026-12-12-gemini.md` (flow and Bellman equations),
  `2026-12-13-codex-scheduled.md` (clipped program and rational benchmark),
  and `2026-12-14-claude-opus-5-5-referee.md` (independent benchmark and
  cautions about graph identification). The numerical check uses only
  the physical lower witness and the clipped upper certificate. The clipped
  channel can simulate the real one by sampling the missing residual wait,
  as noted in the referee report. No identification of graph optima is needed.
- [T] K. Tutuncuoglu, O. Ozel, A. Yener and S. Ulukus,
  [The Binary Energy Harvesting Channel with a Unit-Sized Battery](https://arxiv.org/pdf/1408.6504),
  author version arXiv:1408.6504v1, Lemma 1, Theorem 1 and (12).
  The timing formula permits an infinite alphabet. Claim 3 quantifies
  the necessary spread of its probabilities even near the supremum.
- [S] E. Shemuel, O. Sabag and H. H. Permuter,
  [Capacity of the Binary Energy Harvesting Channel](https://arxiv.org/html/2502.07566v1),
  arXiv:2502.07566v1, Theorems 2–3. Their finite graph sequence gives
  convergent optimizations. Graph size and timing alphabet entropy are
  different resources.
- I searched the titles, author names and “binary energy harvesting
  channel” with “timing”, “optimal schedules”, “cardinality”, “auxiliary”,
  “strictly increasing”, “differentiable” and “2026”. I found no
  earliest-first characterization, derivative formula or timing
  min-entropy bound in the versions checked. This is a limited novelty
  check. I used the accessible author version of [T] and the preprint
  of [S].
