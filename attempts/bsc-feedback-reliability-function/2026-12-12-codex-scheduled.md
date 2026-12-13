---
problem: bsc-feedback-reliability-function
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For any fixed number of at least three messages on a BSC with noiseless feedback,
I compute the optimal asymptotic error prefactor under the requirement
that each question separate the two likeliest messages. At five messages
and crossover $1/9$ the prefactor is between $3.616647$ and $3.616682$.
For unrestricted encoders I give a computable interval whose endpoint
ratio is $(M-2)/2$ for $M\ge4$. The positive-rate problem stays open.

## Approach

I tried to match the straight-line converse by splitting the sum of
geometric means of triples. A split triple has exactly the required
one-step multiplier. Five or more labels force a loss. The main issue
is whether the accumulated loss actually prices the optimal final error,
since the same error can occur in many triple subproblems.

For a tree of bounded cost the only triples that can retain mass
together share a common pair. Separating the two leaders rules out
even that overlap. A rank rule gives a controlled continuation
of a finite tree. Its proof uses two different smooth approximations
to weighted products of order statistics.

## Claims

Write $q=1-p$, $0<p<1/2$, $z=p/q$, $a=z^{1/3}$,
$L=q(a+a^2)$, $B=2\sqrt{pq}<L<1$ and $c=(1+a+a^{-1})/3$.
Start from $M$ equal masses $1/M$. At a node $v$ they are
$w_i=q^{|v|}z^{d_i}/M$, where $d_i$ is the mismatch count.
Use $G_T=(\prod_{i\in T}w_i)^{1/3}$ for a triple of distinct labels.
Let $S=\sum_T G_T$ and $U=\sum_{T\text{ unsplit}}G_T$ at the current
question. For a tree $f$ put
$$
 A_t(f)=L^{-t}\sum_{|v|=t}S(v),\qquad
 D_M=\lim_{t\to\infty}\min_f A_t(f).
$$

Use $P^{\rm sep}$ and $D_M^{\rm sep}$ for the optima with the separation
requirement. At each node any ordering among ties may be chosen to
satisfy the requirement. The decoder is unrestricted. Write $P^*$ for
the unrestricted optimum.

1. **[proved]** At each fixed $M\ge3$,
   $$
     \lim_n L^{-n} P^{\rm sep}(p,n,M)=cD_M^{\rm sep}.
   $$
   Moreover for $M\ge4$,
   $$
     \frac{2cD_M}{M-2}\le\liminf_n L^{-n}P^*(p,n,M)
     \le\limsup_n L^{-n}P^*(p,n,M)\le cD_M\le cD_M^{\rm sep}.
   $$
   Both cost limits are attained on infinite trees in their respective
   classes, with objective
   $$
      \frac{\binom M3}{M}+
      (L^{-1}-1)\sum_{t\ge0} L^{-t}\sum_{|v|=t}U(v).
   $$
   The initial term suffices for $M=3,4$. It is strictly too small for
   $M\ge5$.
2. **[proved]** Both costs are uniformly computable from $M$ and rational
   $p$ by two converging bounds. At each fixed $p$ they grow at most
   polynomially in $M$. The construction also gives
   $P^{\rm sep}(p,n,M)\le C_p M^{K_p} L^n$ at every horizon.
3. **[proved]** For $p=1/9$,
   $3.616647\le cD_5\le cD_5^{\rm sep}\le3.616682$.
   In particular the unrestricted normalized liminf is at least
   $2.411098$ and the limsup at most $3.616682$.

## Details

### The three-label suffix

For masses on any subset, let $V_r$ be its minimum unnormalized error
after $r$ further uses. Here and below initial masses for suffixes come
from a common factor times integer powers of $z$. Use descending mass
order, or equivalently ascending score order, with arbitrary fixed
tie-breaking. For three labels the following facts will be useful:
$$
 \lim_{r\to\infty}L^{-r}V_r(w_1,w_2,w_3)=cG_{123},\qquad
 0\le V_r(w_1,w_2,w_3)-V_r(w_1,w_2)\le C L^r G_{123}. \tag{1}
$$
Here $C$ depends only on $p$. A pair is optimally separated at every
step by the binary testing argument of `2026-12-02-codex-cat-reliability.md`.
Using $\min(u,v)\le\sqrt{uv}$ or $\min(u,v)\le u^{1/3}v^{2/3}$
at the leaves gives the two pair upper bounds $B^r\sqrt{w_1w_2}$
and $L^r w_1^{1/3}w_2^{2/3}$.

The singleton exchange in `2026-12-07-codex-scheduled.md` makes isolation
of the leader optimal on a triple. Tilt paths by $G_{123}$ divided by
its starting value and $L$ per step. The isolated score increments
with probability $u=1/(1+a)>1/2$, the other two with probability $1-u$.
For gaps $x=d_2-d_1$, $b=d_3-d_2$, the leaf error divided by the triple
mean is $a^x(a^{-b}+a^{2b})$. From $b=0,1$ this stays bounded by $2/a$
and converges in expectation to $c$ by the stationary law and return
argument in `2026-12-03-codex-attack-feedback-bsc.md`, Section 2.
Indeed, positive $x$ walks down with probability $u$ until hitting zero.
An isolated increment at zero sends $(0,0)$ to $(0,1)$ and $(0,b)$
to $(1,b-1)$ for $b>0$. Thus from any fixed integer gaps the chain
reaches the two lanes almost surely, then reaches $(0,0)$ almost surely.
The reward is bounded for that fixed start since $b\le\max(1,b_0)$.
This proves the limit.

Until $b$ first hits zero, the original top pair is always separated
and remains a top pair, choosing ties in its favor. Stop there or at
the horizon. At a hit, the remaining triple error is at most
$(2/a)L^{r-t}G_{123}$ by the bounded reward. At a terminal nonhit,
the extra error above the pair is $w_3\le G_{123}$ in current masses.
The pair can continue optimally after a hit. Summing these differences
under the stopped tilt proves (1), with $C=2/a$. Restriction to a
subset gives the lower inequality.

### The cost identity and the overlap obstruction

The child sum of $G_T$ is $L G_T$ for a split triple and $G_T$ otherwise.
Consequently
$$
 A_{t+1}-A_t=(L^{-1}-1)L^{-t}\sum_{|v|=t}U(v). \tag{2}
$$
The finite minima increase. Taking a diagonal subsequence of minimizing
trees stabilizing at each finite depth shows their limit is attained
as $\lim_t A_t$ on an infinite tree. We prove finiteness below.
With three or four labels one can always split all triples, and with
at least five some positive initial charge is unavoidable.

Here is the key overlap estimate. For four distinct labels put
$$
 H_{i|jkl}=(G_{ijk}G_{ijl}G_{ikl})^{1/3}.
$$
On **any** infinite tree with bounded $A_t$,
$$
 L^{-t}\sum_{|v|=t}H_{i|jkl}(v)\longrightarrow0. \tag{3}
$$

To prove it, write $g_T(v)=L^{-|v|}G_T(v)$. Define $\mu_T(v)$ as the
limit of sums of $g_T$ over deeper levels below $v$. These sums increase
and are bounded. The limits add over the two children and define finite
measures on infinite output paths. Put $\mu=\sum_T\mu_T$ and use its
normalization as probability measure. The ratios $g_T(v)/\mu(v)$ along
the sampled path are bounded submartingales, by the child sum identity
and $g_T\le\mu_T$. They converge almost surely.

Where a ratio has positive limit, that triple is eventually always split.
Indeed the sum over unsplit nodes of $g_T(v)$ is finite by (2), hence
the sum of the ratios at unsplit visits is integrable. If all three
ratios in $H$ have positive limits, they must also eventually agree
on which child increments just one member. Otherwise the ratio of two
of the $g_T$'s changes by a factor $a$ or $1/a$ infinitely often, precluding
a positive finite limit. On the four labels the only possible eventual
split is then $i$ alone against $j,k,l$. This follows by requiring the
same number, one or two, on a given side for all three triples.

On such paths, after some depth $s$, the increments of $i$ must have
limiting frequency $u$ almost surely. To justify this despite the
path-dependent qualification, fix $s$ and a node there. Along extensions
that keep isolating $i$, the $g_{ijk}$ masses relative to their value at
that node are exactly the probabilities of the successive increment
bits under independent Bernoulli$(u)$ trials. There is at most one such
extension for each bit string. On endpoints with $g_{ijk}/\mu\ge1/h$,
the $\mu$ mass is at most $h$ times that $g_{ijk}$ mass. For every
fixed positive frequency deviation the resulting binomial tails are
summable. Apply Borel–Cantelli, then take countably many $s,h$ and
deviations tending to zero. But $u>1/2$ now forces
$g_{jkl}/g_{ijk}=z^{(d_l-d_i)/3}\to\infty$, impossible since
$g_{jkl}/\mu\le1$. Thus the product of the three limiting ratios
vanishes almost surely. Bounded convergence gives (3).

There is a stronger conclusion on a separating tree. Almost surely
**at most one** triple ratio has positive limit. Indeed, think of the
individual cube roots of the masses in decreasing order $x_1,\ldots,x_M$,
temporarily including the common normalization $(L^{-t}/\mu(v))^{1/3}$.
All triple products are bounded by one. If two different triples have
positive limits, then $x_1x_2x_4$ stays bounded below. By (3)'s almost
sure conclusion, $x_1x_3x_4\to0$, since the other two factors in
$H_{1|234}$ are at least as large. Thus $x_3/x_2\to0$ and the two
surviving triples must eventually both contain the top pair. In particular
their intersection is that fixed pair. The two other members of the
triples must be on the same side eventually, by agreement on the
one-increment child. Since the pair is separated, exactly one pair
member increments per use, and the two outsiders increment on the
two-increment child. Its frequency is $1-u<1/2$, by the same binomial
argument as above, with the branch defined by the split of one fixed
triple. Their scores therefore eventually lie below the average score
of the pair, contradicting its leading position. Bounded convergence
now gives
$$
 \lim_t L^{-t}\sum_{|v|=t}(S-\max_T G_T)=0 \tag{4}
$$
in the separating class.

### A continuation rule with two contraction estimates

For $M\ge4$ always put ranks congruent to 1 or 4 modulo 5 on side
$A$, the rest on the other side. This separates the leaders and
isolates the leader within the first three. At each node let
$$
 H=w_1^{1/3}(w_2w_3w_4)^{2/9},\qquad
 J=(w_1w_2)^{1/3}(w_3w_4)^{1/6}.
$$
These are the largest $H_{i|jkl}$ and $\sqrt{G_{123}G_{124}}$,
respectively, in sorted order. Each unsplit triple has mean at most
$H$. Indeed the earliest possible triples on the two sides are
$146$ and $235$, and the cumulative exponents through each rank for
either product are bounded by those of $H$. This comparison follows
by summation by parts against decreasing log masses.

For either product $X=H,J$ let $\beta$ denote its four exponents.
Use the smooth function
$$
 F_X(w)=\left(\sum_{i_1,\ldots,i_4\ {\rm distinct}}
         \left(\prod_{j=1}^4 w_{i_j}^{\beta_j}\right)^\eta\right)^{1/\eta},
 \qquad X\le F_X\le M^{4/\eta}X .
$$
There are computable $\eta>0$ and $\rho<1$ depending only on $p$
such that the child sum of $F_X$ is at most $\rho L F_X$.

To see this, sample an ordered tuple with probability proportional to
its summand. Let $Y$ be the sum of exponents assigned to side $A$ and
$h_i$ the expected exponent assigned to rank $i$. The $h_i$ decrease
weakly by pairing assignments that exchange two ranks, since larger
masses favor larger exponents. Their sum is one, $h_1\le1/3$ and
$\sum_{i>3}h_i\ge1/6$. The vector is a mixture of uniforms on the
first $k$ ranks, with coefficients $k(h_k-h_{k+1})$ and $h_{M+1}=0$.
For $k=1,2,3$ the fraction in $A$ is at least $1/3$, and for $k\ge4$
it is at least $3/8$. At least $1/6$ of the mixture has $k\ge4$.
Also among ranks $2,\ldots,k$ the fraction is at most $2/5$ for
$k\ge2$. Both counts follow by checking through $k=10$ and adding
five ranks at a time. Applying the same mixture argument to the tail
starting at rank 2 gives
$$
 1/3+1/144\le m=\mathbb E Y\le h_1+(2/5)(1-h_1)\le3/5 .
$$
For $D=\ln(1/z)$ the two child ratios are
$q(\mathbb E e^{-\eta D Y})^{1/\eta}$ and the analogous expression
for $1-Y$. Their sum is at most
$$
 q e^{\eta D^2/8}(z^m+z^{1-m}).
$$
Indeed the second derivative of the log moment generating function
is a tilted variance, at most $1/4$ on $[0,1]$. At $\eta=0$ the
displayed bound is strictly less than $L$ uniformly on the stated
interval, by strict convexity and symmetry. Halve $\eta$ from one
until both endpoint bounds are certified below $L$, taking any
certified upper ratio $\rho<1$. For an effective search one may
dovetail strict interval comparisons.

Thus the future increase in normalized cost under this continuation
from arbitrary masses is at most
$$
 K F_H(w),\qquad K=(L^{-1}-1)\binom M3/(1-\rho). \tag{5}
$$
This follows by summing (2) with $U\le\binom M3 H$. In particular
both infinite-tree minima are finite. The second contraction gives
$$
 L^{-t}\sum_{|v|=t}J(v)\le\rho^t F_J(w). \tag{6}
$$

### Error of the continuation

We prove that the rank continuation from any fixed starting scores
has normalized error tending to $c\lim_t A_t$ with the corresponding
starting masses. This step is needed because (2) alone counts triples,
not decoding errors.

At a node put $R_r(w)=V_r(w_1,w_2,w_3)$ on the sorted top triple.
If we keep the same labels at the two children, their $R_{r-1}$
values sum to $R_r$ by optimal leader isolation. Reselecting the top
triple at each child increases this sum by an amount $\Delta_r\ge0$
by coordinatewise monotonicity. For $r\ge1$,
$$
 0\le\Delta_r\le C' L^{r-1} J(w). \tag{7}
$$
Indeed a strict change requires $d_3=d_4$ by integrality, so
$J=G_{123}$. If $d_2<d_3$, the sorted top two values of a child
are unchanged by reselection. Subtract their pair value and apply
(1) to bound the increase by $C L^{r-1}G_{123}$ per child, since
each sorted mass can only decrease from its parent value. If
$d_2=d_3$, use (1) and the pair bound with exponents $1/3,2/3$ on
the reselected triple. The parent has $w_2=w_3$, so the total per
child is at most $(1+C)L^{r-1}G_{123}$. This proves (7).

Telescope the child comparisons down to depth $n$. The normalized
error equals
$$
 L^{-n}R_n(w)+\sum_{t<n}L^{-n}\sum_{|v|=t}\Delta_{n-t}(v)
 +L^{-n}\sum_{|v|=n}\sum_{i\ge4}w_i(v).
$$
The last term is at most $M\rho^n F_J(w)$ since $w_4\le J$.
The term indexed by $t$ is at most $C'\rho^t F_J(w)/L$.
Pass to the limit by dominated convergence. By (1) the first term
tends to $cG_{123}$ and the other limits telescope to give
$c\lim_t L^{-t}\sum_{|v|=t}\max_T G_T(v)$.
This equals $c\lim_t A_t$ because every other triple mean is at
most $G_{124}\le J$ and (6) applies. The same estimates at uniform
masses give the polynomial bound in Claim 2, for example with
$K_p=4/\eta+1$, using (1) to bound the first term. At $M=3$ use
(1) directly.

### Passage to the two optima

In either class a fixed finite prefix followed by this continuation
has limiting normalized error equal to $c$ times its infinite cost,
by summing over the finitely many prefix leaves. Extend a minimizing
infinite tree's prefix of length $t$ in this way. By (5) the cost
increase beyond $A_t$ is at most
$K L^{-t}\sum_{|v|=t} F_H(v)$, which tends to zero by (3), summing
over the finitely many labeled quadruples. This proves both limsup
bounds. It also proves computability. At depth $t$ minimize $A_t$
for a lower bound, and minimize $A_t+K L^{-t}\sum F_H$ for an upper
bound over the same finite set of trees. The gap tends to zero
by comparison with the minimizing infinite tree. The two finite
minima admit arbitrarily accurate rational enclosures, since only
positive masses and computable constants enter and ties in rank
can be decided by integer scores. Stop when the outward gap meets
the requested accuracy.

For the converse take optimal finite encoders on a subsequence
attaining the normalized liminf and stabilize their finite prefixes
diagonally. The limiting tree belongs to the same class. At each
fixed depth $t$, restrict each suffix to its top triple, which
cannot increase unnormalized error. By (1) the liminf is at least
$c L^{-t}\sum\max_T G_T$, so the limiting tree has bounded $A_t$.
For separating trees (4) gives the desired lower bound as $t$
increases.

For unrestricted trees with $M\ge4$, restrict instead to the top
four labels at each prefix. The four-message exchange in
`2026-12-12-codex-serial-r1.md`, Claim 1, proves optimality of
$14|23$ for these arbitrary masses. This is precisely our continuation
at four labels, with zero unsplit cost. Hence the four-label limiting
error is $c$ times the sum of its four triple means. The sum includes
$G_{123}+G_{124}$, at least $2/(M-2)$ times $\sum_{j=3}^M G_{12j}$.
All triples outside this last sum are at most $G_{134}\le H$.
Their aggregate contribution vanishes by (3). Sending $t$ to infinity
proves the remaining lower bound.

## Verification

For Claim 3 run
`python3 attempts/bsc-feedback-reliability-function/code/triple_feedback.py`.
It uses only integers and rational arithmetic. At $p=1/9$, $a=1/2$,
$L=2/3$, $c=7/6$ and $A_0=2$.

For the lower bound the program minimizes the next 300 levels of
charges in (2), allowing all partitions and dropping all further
charges once the scores have spread by more than 22. Dropping
nonnegative terms relaxes the optimization. In scores shifted to
minimum zero, a node costs
$\sum_{T\text{ unsplit}}2^{-\sum_{i\in T}d_i}/10$.
A child's future cost is multiplied by $(4/3)8^{-b}$, where $b$
is the minimum score just before shifting that child. Thus after
$r$ iterations the numerator scale $10\cdot2^{66}6^r$ suffices.
Complementing a partition interchanges children, so only 16 masks
are needed. As a separate check through depth six, minimizing the
terminal sum directly over all 32 masks in absolute scores gives the
same values as the charge recursion without truncation.

For the upper bound take $13|245$ at every step, an admissible
separating policy. The program sums its exact charges through depth
319 by propagating output counts. Its only unsplit triple $245$
has mean at most the geometric mean of all five masses, by comparing
cumulative exponents. The latter mean has child multiplier
$q(z^{2/5}+z^{3/5})$. Thus the remaining charge is at most
$\gamma^{320}/(10(1-\gamma))$ where
$\gamma=(4/3)(r^2+r^3)$ and $r=659754/10^6$ satisfies
$r^5>1/8$, $\gamma<1$. The program rounds the final bounds for
$cD_5,cD_5^{\rm sep}$ outward to millionths. The certificate bounds
the two costs. It does not assume the tested rank rule is optimal.

The analytic arguments have not been independently reviewed or
formalized in Lean. The computation verifies the stated finite bounds
conditional on the proved reductions.

## Dead ends

A one-step factor $L$ for the sum of triple means would start at
order $M^2$ and give the positive-rate line $-\log_2 L-2R$.
Equation (2) rules this out already at five equal masses.
The smoothing proof does yield $E_f(p,R)\ge-\log_2 L-K_p R$
but the large slope loss does not close the gap or establish an
improvement on the best positive-rate coding bounds.

I also tried to add the lower bounds on triples $12j$ at a prefix
by subtracting repeated copies of the pair error. At a leaf,
$e(W)=\sum_i W_i-\max_i W_i$ satisfies
$e(W)\ge\sum_{j\ge3}e_{12j}(W)-(M-3)e_{12}(W)$, since the maximum
increases by at most the sum of the individual increases. The
subtracted quantity uses the actual pair encoder. Replacing it by
the much smaller optimal pair error has the wrong sign. In fact a
repeated $12|345$ split lets $G_{123},G_{124},G_{125}$ follow the
same tilt for arbitrarily many steps. This illustrates the local
obstruction to (4) without separation. It does not show that such
a prefix is optimal.

The frozen Lean proposition asks for a halting threshold algorithm
for the liminf at $M=\lceil 2^{nR}\rceil$ for rational $p,R$.
The diagonal and bounded-convergence arguments here fix $M$ and
give no such effective tail at positive rate. The unrestricted
prefactor for $M\ge5$, including whether it always equals $cD_M$,
remains open.

## References and novelty check

I read the problem, its paired Lean definition and all nine earlier
attempts. The finite optimization and pair comparison come from
`2026-12-02-codex-cat-reliability.md`. The small-noise and rubber
coding approaches in `2026-12-02-codex-open-entropy.md` and
`2026-12-03-codex-wave-feedback-reliability.md` treat different
limits. The three-message input to (1) uses
`2026-12-03-codex-attack-feedback-bsc.md` and
`2026-12-07-codex-scheduled.md`.
`2026-12-06-claude-opus-5-5-exact-small-m.md` reports finite optimal
ratios including five messages. `2026-12-08-codex-scheduled.md`
introduced the four-label triple tilt. `2026-12-12-codex-serial-r1.md`
established unrestricted four-message optimality.
`2026-12-08-claude-opus-5-5-overlap-universality.md` verified the
$13|245$ rule through 28 uses and ruled out a universal rank rule
at six labels. Separation alone allows choices depending on gaps
and horizon.

- M. V. Burnashev, “On the reliability function for a BSC with
  noiseless feedback at zero rate,” *Probl. Inf. Transm.*, 58,
  203–216, 2022. I checked the [author version](https://arxiv.org/html/2210.06751v1),
  Section 1, equations (2)–(13) and Theorem 2. The common fixed-message
  limsup exponent is prior work. I use no finite lower constant
  from (11).
- B. Nakiboğlu and L. Zheng, [“Upper bounds to error probability
  with feedback”](https://users.metu.edu.tr/bnakib/aux/c/Upper_bounds_to_error_probability_with_feedback_improved.pdf),
  ISIT 2009. I checked the introduction and iterative likelihood-mass
  assignment in Section IV. The continuation here fixes the ranks
  modulo five for every crossover.

Searches included “BSC fixed length feedback reliability exponent
2026 low rates”, “binary symmetric channel with feedback optimal
strategy five messages”, and “feedback prefactor binary symmetric
channel fixed number messages zero rate exact asymptotics”.
I found no matching all-$M$ prefactor optimization under separation
or unrestricted comparison in these sources. The additional results
here concern multiplicative constants at the known exponent. I make
no claim of priority beyond the sources checked.
