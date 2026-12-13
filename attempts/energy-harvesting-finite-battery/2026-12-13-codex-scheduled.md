---
problem: energy-harvesting-finite-battery
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The unit-battery binary channel has a finite, strictly optimistic approximation obtained by
forcing the battery full after $N$ consecutive zero outputs. This is the upper $Q$-graph
optimization of Shemuel, Sabag and Permuter, and its error is at most
$O_q(N(1-q)^{N+1})$. Exact rational certificates place $C(1/2)$ between
$0.611284902657$ and $0.611284906501$ bits per slot. A feasible policy on the preprint's own
20-node lower graph attains more than $0.611114659298$, above the reported upper endpoint.

## Approach

I started from the timing capacity formula [T] and the optimal-schedule results in
`2026-12-12-codex-new-r1-d.md` and `2026-12-12-gemini.md`. I tried to turn the preprint’s
graph truncation into an exact finite formula at the benchmark. In timing coordinates, the
graph truncation clips the waiting time for the first energy unit. Optimizing the terminal
part gives a finite concave program, and comparing the real and clipped waiting times bounds
its excess rate. The strict excess also rules out exact capacity from any finite truncation
in this family.

## Claims

1. **[proved]** Fix $0<q<1$ and $N\ge1$. Write $r=1-q$, $m=N+1$, and
   $c=C(q)\ln 2$. The upper $Q$-graph optimum of [S, Theorem 3] in nats per slot is the
   timing capacity $b_N$ with availability time $G_m=\min(G,m)$,
   where $\Pr(G>t)=r^t$. It is the unique positive zero of the finite program below.
2. **[proved]** With $\epsilon=r^m$, the approximation satisfies
   $$
   0<b_N-c\le
   \frac{\epsilon}{1-\epsilon}
   \left[\ln 2+q\left(1-\ln\epsilon+\ln(1/q)\right)\right].
   $$
   Thus a single upper-graph optimization gives a certified interval of exponential
   width in $N$ for each fixed $q$.
3. **[proved]** At $q=1/2$ the certified bounds in bits per slot are
   $$
   0.611284902657<C(1/2)<0.611284906501.
   $$
   At the same $q$, the optimized value of the 20-node lower graph in [S, Theorem 2]
   exceeds $0.611114659298$. This contradicts the upper endpoint $0.610945$ printed in
   [S, Table I]. The assertions use finite certificates and outward-rounded
   evaluations of logarithms.

## Details

### 1. Finite optimization and the upper graph

Use nats throughout the proof. In the strict-causality model the arrival at a slot
that transmits a one can be used at the following slot. Immediately after a one, the
earliest distance to the next feasible one is consequently $G$ on
$\{1,2,\ldots\}$. The independent arrival process restarts at the slot of the preceding
one. Starting from an empty battery adds one initial forced zero to this timing
description. The renewal capacity formula [T, Lemma 1 and Theorem 1] is
$\sup I(U;T)/\mathbb E T$, with $U$ independent of $G$ and $T=f(U,G)\ge G$. The same
renewal argument applies to $G_m$ because the cap restarts after each one.

We can use a random schedule independent of $G_m$ and send at its first time at least
$G_m$. For completeness, if an arbitrary conditional output law $w_t$ has survival
$S_t=\sum_{j>t}w_j\ge\Pr(G_m>t)$, independently include $t$ in a schedule with
probability $w_t/(S_{t-1}-\Pr(G_m>t))$ when the denominator is positive. The ready
and still pending probability at $t$ is that denominator by induction. A zero
denominator carries no output mass. Adding the sampled schedule to the auxiliary
preserves the output law and can only increase information. Schedules of finite
mean suffice for positive rates in the renewal formula.

A schedule here is specified by its set $S\subseteq[1,N]$ of early attempts and
its first later attempt $J\ge m$. Use $Z=T$ when a one is sent by $N$ and
$Z=*$ otherwise. For an edge between consecutive attempts $i<j\le N$ with $0$
adjoined, the $Z=j$ probability is $r^i-r^j$. The $Z=*$ probability is $r^i$
when $i$ is the last early attempt, including $i=0$ if there are none. Put
$\ell(j)=j$, $\ell(*)=m$, and $s=\Pr(Z=*)$. For any $x>0$, maximizing
$I((S,J);T)-x\mathbb E T$ over the choice of $J$ for a fixed law of $S$ gives
$$
I(S;Z)-x\mathbb E\ell(Z)-s\ln(1-e^{-x}).
\tag{1}
$$
Indeed, conditional on $Z=*$ the output is $J$, determined by the auxiliary,
and the extra time is $J-m$. The maximum of $H(J\mid Z=*)-x\mathbb E[J-m\mid Z=*]$
is $-\ln(1-e^{-x})$ by relative entropy to the geometric distribution on the
nonnegative integers. Independently sampling $J-m$ from that law attains the
maximum. Finite truncations of this geometric auxiliary also approach (1).

Maximize (1) over schedule-prefix laws. Equivalently maximize over unit path
flows on the directed acyclic graph of early attempts $0,\ldots,N$ and a
terminal vertex $*$. Here the edge flow is the probability the schedule traverses
the edge, before any randomness in $G_m$ is applied. Markovizing a path with
transition probabilities proportional to outgoing edge flows realizes any such
flow, by induction on the vertices. The marginal probabilities of $Z$ and
$H(Z\mid S)$ use only these edge flows. The former are linear and the latter
is the weighted sum of the terms $-w\ln w$ for the conditional edge masses
$w=r^i-r^j$ or $w=r^i$ at the terminal edge. Hence (1) is a continuous
concave objective on a finite compact polytope. Its maximized value is continuous
in $x>0$ and strictly decreases, since the cost of every timing output is at
least one. It tends to $+\infty$ at zero, since one can take $s=1$, and is
negative for $x>\ln 2$ by the entropy bound
$H(T)\le (\ln 2)\mathbb E T$ from the geometric reference $2^{-t}$. Its zero
is the desired clipped timing rate.

To identify this rate with [S, Theorem 3], use their $Q$-node for elapsed
zeros. Before node $N$, their auxiliary is the time since the last attempted
one, and their decision is to attempt or wait. At slot $t\le N$, condition
on survival to $t$ and on the entire proposed schedule. A proposed attempt
then succeeds with probability $1-r^{t-i}$ where $i$ was the last attempted
time. A wait produces zero. Thus the per-slot conditional mutual information
depends on the schedule through the last attempt and current decision. The
chain rule for the zero string followed by a one, or its censored version
through $N$, sums these per-slot terms with weights $\Pr(T\ge t)$. At each
prefix time one can reproduce the joint law of last attempt and current
decision by setting the graph transition probability to the corresponding
conditional frequency. Induction is valid because survival and the next
last-attempt time depend only on that pair. Conversely a graph policy in
the prefix defines a law of proposed schedules by sampling its decisions
along the all-zero branch.

At the upper graph's terminal node the battery is always full, exactly as
for $G_m$. Let $\theta$ be the stationary conditional probability of sending
one there. With a positive reset frequency, each excursion from $Q=0$ visits
the prefix slots with weights $\Pr(T\ge t)$ per excursion and visits the
terminal node an expected $s/\theta$ times. The latter identity is balance
of inflow to that node and exits by a one. Its information contribution per
excursion is $s h(\theta)/\theta$, where $h$ is binary entropy in nats, since
the current transmit decision determines the output there. A constant
geometric hazard $\theta$ at the terminal node matches both the visit cost
and the information term. This is an allowed graph policy and its timing
description has $J-m$ independent of the prefix. The converse construction
therefore also matches the graph's stationary rate. A stationary distribution
with no resets has zero rate, as it is supported on the terminal node with
output zero. This proves the identification for $N\ge1$.

For an upper certificate in (1), choose a strictly positive reference law
$u$ on $\{1,\ldots,N,*\}$. Replacing $I(S;Z)$ by the mean of
$D(P(Z\mid S)\Vert u)$ adds $D(P_Z\Vert u)\ge0$. The maximum of the
resulting linear objective is computed by a backward longest-path
recursion. Set $\beta=e^{-x}$. From vertex $i$, an edge to $j\le N$ has score
$(r^i-r^j)[\ln((r^i-r^j)/u_j)+j\ln\beta]$, and stopping at $*$ has score
$$
r^i\left[\ln\frac{r^i}{u_*(1-\beta)}+m\ln\beta\right].
\tag{2}
$$
A negative value at vertex zero proves $b_N<x$.

### 2. Exponential error and strict inequality

For any finite-mean clipped strategy $T'=f(U,G_m)$, set $T=\max(T',G)$
on the original channel. This is feasible causally. Before slot $m$ it
runs the original early decisions, and at and after $m$ it can compute the
planned time for $G_m=m$ even when it is still waiting for energy. If
$T'>m$ and no energy is available at $T'$, it sends as soon as it arrives.
We have
$$
\mathbb E T-\mathbb E T'\le \mathbb E (G-m)_+=\epsilon/q,
\qquad \mathbb E T'\ge(1-\epsilon)/q.
$$
Let $B=1_{\{T\ne T'\}}$. Its probability is at most $\epsilon$. On $B=1$,
$T=G$ and $T'\in[m,G-1]$. Thus
$$
\begin{aligned}
H(T'\mid T)
 &\le H(B)+\mathbb E[1_{\{B=1\}}\ln(G-m)]\\
 &\le \epsilon(1-\ln\epsilon)+\epsilon\ln(1/q).
\end{aligned}
$$
Here $h(p)\le p(1-\ln p)$, which is increasing for $p\in[0,1]$.
The second term uses the geometric residual law of $G-m$ given $G>m$
and Jensen's inequality. Since
$I(U;T')\le I(U;T)+H(T'\mid T)$ and $I(U;T)\le c\mathbb E T$,
dividing by $\mathbb E T'$ and using $c\le\ln 2$ gives the upper estimate.

For strictness take an attaining physical schedule mixture, whose existence
at finite mean is proved in Claim 1 of `2026-12-12-codex-new-r1-d.md`.
Censor its output at $N$ and use its prefix mixture in (1) with $x=c$.
The physical output has the same censored law, but its tail has a positive
conditional entropy given its schedule whenever $Z=*$. Indeed the
conditional law given any infinite schedule after its last prefix attempt
has infinitely many positive masses, since $G$ has unbounded support.
The marginal information and cost after censoring can be written as
$$
I(S_{\rm full};Z)-c\mathbb E\ell(Z)
+s\big(H(T\mid Z=*)-c\mathbb E[T-m\mid Z=*]\big)
-sH(T\mid S_{\rm full},Z=*).
$$
Here $I(S_{\rm full};Z)=I(S;Z)$. The geometric bound replaces the middle
tail term by its maximum in (1) and the last entropy penalty disappears.
Consequently (1) at $c$ is strictly positive, while the physical objective
is zero. This gives $b_N>c$.

### 3. Rational certificates at the benchmark

A finite schedule ends with a forced attempt at slot $L$. Its observed
output is the successful attempt time $j\le L$, or the symbol “failure”
with probability $r^L$ for every schedule. Its cost is $j$ or $L$,
respectively. This gives the lower graph of [S, Theorem 2] with $N=L-1$
because the graph resets at the first one or after $L$ zeros. At a
forced attempt the battery is empty before harvesting the next arrival,
whether the attempt succeeds or fails. Thus every reset restores the
Bernoulli battery law. The chain rule through $L$, with the same
last-attempt state and slot hazard as above, shows that the prefix flow's
mutual information per expected slot equals its stationary graph rate.

The verifier first uses this construction with $L=20$. It then uses a
different flow with $L=48$ for the physical timing channel. In the
second construction, keep attempting in every slot following the
forced attempt until a one is sent. On failure the true timing output
has an additional independent geometric wait of mean $1/q$. Since all
schedules have failure probability $r^L$ and the same law beyond failure,
this changes the expected cost by $r^L/q$ and leaves the mutual information
unchanged. For both lower calculations the failure entropy cancels from
the marginal and average conditional entropies.

The upper certificate uses $N=35$. The data specify the rational $u_j$,
$u_*$, and $\beta$ in (2). Every edge score is rounded upward before
taking the backward maximum. The maximum remains strictly negative.
For the lower bounds, every conditional entropy contribution is rounded
upward and every marginal entropy contribution downward.
The natural logarithm intervals use exact rational range reduction by
powers of two followed by the first 28 terms of
$\ln y=2\sum_{k\ge0}z^{2k+1}/(2k+1)$, $z=(y-1)/(y+1)$, $1\le y\le2$.
The omitted sum is between zero and
$2z^{57}/[57(1-z^2)]$. The code rounds each final logarithm interval outward
to a multiple of $2^{-80}$. The certificate generation used floating-point
candidate search initialized by the earlier schedule-flow approach.
Verification uses only the frozen rational candidates.

The contradiction concerns the numerical bracket in the preprint.
In particular, its displayed upper endpoint is smaller than a feasible
value in its lower optimization with the same node count. The cause of the
discrepancy in the original numerical run remains unknown.

## Verification

Run `python3 attempts/energy-harvesting-finite-battery/code/verify_q_half.py`.
The script checks flow balance, probability normalization, and the directions
of the rational bounds, and evaluates all 666 edges of the dual recursion.
Its inputs are in [q_half_certificate.json](code/q_half_certificate.json).
I checked the strict-causality offset and the terminal-state graph
identification against [T] and [S] and independently evaluated the 20-node
witness by summing its stationary per-slot conditional information terms. The problem has `lean_status: pending`
and no paired frozen Lean statement. These are analytical proofs and exact
finite arithmetic checks with repository status `unverified`.

## Dead ends

Forcing a battery refill after a long enough string of zeros seemed a
candidate for exact finite closure. For every finite cutoff, however,
the physical channel pays a positive conditional entropy cost for
timing outcomes beyond the cutoff. The clipped channel eliminates that
cost and can choose a geometric output tail, which gives the strict
inequality in Claim 2. This leaves the requested exact value even at
$q=1/2$ open.

## References

- Prior attempts read in full include `2026-12-12-codex-new-r1-d.md` (attaining
  schedule mixtures and the finite-alphabet obstruction) and
  `2026-12-12-gemini.md` (Markov schedule flows and the floating-point
  discrepancy at $q=1/2$). The latter provides the prior discrepancy
  observation. The present certificate establishes it in exact arithmetic
  and supplies a feasible policy on the 20-node lower graph itself.
- [T] K. Tutuncuoglu, O. Ozel, A. Yener, and S. Ulukus, *The Binary Energy
  Harvesting Channel With a Unit-Sized Battery*, IEEE Trans. Inf. Theory
  63(7), 4240–4256 (2017). Consulted Lemma 1, Theorem 1, and the channel
  timing convention in the openly accessible author version. [Journal
  record](https://doi.org/10.1109/TIT.2017.2690997) · [Author
  version](https://arxiv.org/pdf/1408.6504v1)
- [S] E. Shemuel, O. Sabag, and H. H. Permuter, *Capacity of the Binary
  Energy Harvesting Channel*, arXiv:2502.07566v1 (2025). Consulted (2)–(4),
  Theorems 2–3, Table I, and Remark 2. The latter's explicit gap bound
  is the maximum of $h_2(p)/(1+Np)$, of order $(\ln N)/N$. Claim 2 instead
  brackets capacity using the same upper optimization alone, with
  exponential accuracy at fixed $q$. The preprint's code link displayed
  an empty repository when checked. [Preprint](https://arxiv.org/html/2502.07566v1)
  · [Code link](https://github.com/Eli-BGU/Energy-Harvesting-CVX)
- I searched the paper title, author names, the arXiv identifier, and
  combinations of “binary energy harvesting,” “boosted,” “exponential,”
  “timing truncation,” and “correction.” The versions located did not
  contain an exact certificate for this row or an exponential error
  bound for this upper graph.
