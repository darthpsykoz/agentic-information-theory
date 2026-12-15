---
problem: adaptive-group-testing-linear-regime
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: GPT-6
type: partial-result
status: unverified
---

## Summary

I obtain the exact unrestricted optimum **for every population size** on
$[R,U]=[1-1/\sqrt2,(3-\sqrt5)/2]$, including a characterization of
optimal queries. This answers the homogeneous global pairwise optimality
question as restated by Čižikovienė and Skorniakov, §3. I also improve
the lower bound at $p=1/4$. Neither result determines the full rate
function or resolves the entropy-gap question for all small $p$.

## Approach

I audited the arbitrary-tree converses in
[the first scheduled attempt](2026-12-12-codex-scheduled.md) and
[its extension](2026-12-13-codex-scheduled.md). Their linear lower bound
misses a bounded oscillatory term. Keeping account of fresh items and
independent known-positive pairs makes this term harmonic under making
and resolving pairs. A single independent positive triple needs its own
correction because testing three fresh items can be exactly optimal at
the left endpoint. For arbitrary overlapping states I keep the original
lower bound as a fallback. This separation avoids adding a parity term
to a posterior on which “fresh item” has no useful approximate meaning.

## Claims

1. **[proved]** Put $q=1-p$, $c=(2-q^2)/(1+q)$ and $K=(1-c)/(1+q)$.
   The pairwise procedure is optimal over all adaptive zero-error
   procedures for every $n$ if and only if $R\le p\le U$. In that
   interval
   $$T_n^*(p)=nc+K(1-(-q)^n).$$
   After removal of deterministic queries and known zeros, every
   optimal procedure in the open interval consists of testing two
   fresh items, testing an endpoint of any outstanding positive pair,
   or testing the last fresh item when it is the only unresolved item.
   Both pair operations are allowed whenever feasible. At $U$ testing
   any one fresh item is also allowed. At $R$ there is just one extra
   option, testing three fresh items when those three are all that
   remain. If positive, test one of the three, then continue by the
   ordinary rules. All schedules so described are optimal.
2. **[proved]** For every $n\ge1$,
   $$T_n^*(1/4)/n\ \ge\ h_2(1/4)+4715/10^6.$$
   This increases the additive lower bound in the first scheduled
   attempt by $2215/10^6$.
3. **[proved]** The two scheduled attempts' unrestricted asymptotic
   conclusions survive the audit, in particular $c^*(p)=c$ throughout
   $[.2645,U]$ and $c^*(p)>h_2(p)$ throughout $[.2,U]$.

All claims concern the i.i.d. model. Claims 1 and 2 use only the
scalar inequalities proved by the accompanying integer interval
certificate and the arguments below. No external optimality theorem
is assumed. All finite decimals in inequalities denote rationals.

## Details

### Common arbitrary-state lower bound

Prune deterministic tests and omit known zeros. Each informative split
strictly reduces support cardinality in both children, so induction
terminates. Conditioning on private randomness suffices by full support
and the finite number of inputs. An optimal randomized tree must be
optimal for almost every seed. The remaining posterior is product
Bernoulli conditioned on an increasing set. A coordinate can always be
one when it can be zero, even after fixing any other coordinates.
Thus the chance of zero is at most $q$, and a query of $k$ items is
negative with probability $y\le q^k$. At a leaf every remaining item
is one.

A singleton may be marked, and a pair (or, in Claim 2, a triple)
may be marked if known positive. Marks must be disjoint. The reference
set is the whole singleton cube or the nonzero words on the larger
block. Give a mark value $b-me$, where $e$ is the posterior probability
over its entire complement that its conditional support is a proper
subset of the reference set. Write $(B,M),(D,N),(C,O)$ for the
successive base and penalty parameters. Let $V$ maximize total mark
value, with empty collection allowed. Take positive marks only. A
missed mark can be retained at unchanged expected value since its
complement determines the outcome and removed coordinates are known.

With posterior entropy $H$ in bits and remaining zero count $Z$, define
$$P=H-t\mathbb E Z+V,\quad g(x)=1-h_2(x),\quad
  L_k(x)=g(x)+ktx,\quad g'(x)=\log_2(x/(1-x)).$$
The expected entropy drop is $h_2(y)$ and the expected zero-count drop
is $ky$. Hence it suffices to pay the expected mark loss from $L_k(y)$.
The leaf value vanishes since penalties exceed bases. Induction then
bounds the remaining expected tests below by $P$. We can always propose
a particular successor collection, dropping negative values.

For $k\ge11$ keep touched marks on positive answers, dropping them
on negative answers. Intersecting a mark in $j$ items costs at most
$bq^k+m q^{k-j}$. The penalty can increase only if the queried
complement is all zero. A whole positive block cannot be tested
informatively. There are at most $k$ touched marks, $j\le1$ except
for triples where $j\le2$. The resulting geometric bounds decrease
from 11 onward since $12q/11<1$ here.

### Claim 1, the fallback on arbitrary histories

Use only singletons and pairs. Put $u=q/(1+q)$,
$B=c-1+g(q)+tq$, $D=g(u)+tu+(1-u)B$. Use these parameters, with
either adjacent choice at a shared endpoint. The final two columns
are tangent points.

| $p$ | $t$ | $M$ | $N$ | $r$ | $z$ |
|---|---|---|---|---|---|
| $[R,.31]$ | .008 | .21 | $.211+.65(p-.2928)$ | .54 | $x$ |
| $[.31,.33]$ | .024 | .46 | .35 | .60 | $x$ |
| $[.33,.36]$ | 0 | .46 | .35 | .60 | $x$ |
| $[.36,.376]$ | 0 | .46 | .35 | .60 | .38 |
| $[.376,U]$ | 0 | .46 | .35 | $q$ | .38 |

Here $x=q^2(N-D)/(N-Dq^2)$. The certificate checks $0<B<D<.07$,
$B>tq$, $N>D$ and $M>B$. Write $\ell_r(y)=g(r)+g'(r)(y-r)$.
The following details specify the checks in functions **basic** and
**pair** of [the verifier](code/verify_group_audit.py).

* For a marked singleton tested alone, $y=q(1-e)$. Drop it, using
  $M\ge q(g'(r)+t)$ and $\ell_r(q)+tq\ge B$. For $r=q$ the latter
  is $c\le1$, valid exactly up through $U$ on this interval.
* For one endpoint of a marked pair, propose the other as a singleton
  on a positive answer. The proper fibres force just the first, just
  the second, or both, with respective masses $a_1,a_2,a_{12}$.
  Then $y=u(1-e)+qa_2$ and the successor contributes
  $(1-y)B-M(pa_2+a_{12})$ in expectation. The tangent at $u$
  works because, writing $J=B-t-g'(u)$, the surplus is at least
  $Ne-M(pa_2+a_{12})-J(y-u)$ and
  $J>0$, $N\ge(q-u)J+pM$, $N+uJ\ge M$.
* For two singleton marks, propose the pair on a positive answer.
  Given the complement, the support is full, OR-only, or forces
  at least one item. Write $s_0,f_0$ for the last two probabilities,
  so $y=q^2(1-s_0-f_0)$. The old penalties sum to at least
  $M(2us_0+f_0)$ and the new mark gives $(1-y)D-Nf_0$.
  The entropy identity
  $2h_2(p)=h_2(q^2)+(1-q^2)h_2(u)+ph_2(p)$ follows by revealing
  the pair OR, its first bit if positive, then any unresolved bit.
  This gives $L_2(q^2)+(1-q^2)D=2B$. The tangent at $q^2$ suffices
  because $A=q^2(D-2t-g'(q^2))$ satisfies
  $A+2uM\ge0$ and $A+M-N\ge0$.
* With only one singleton marked and an unmarked partner, replace
  $g$ by $\ell_z$ in
  $L_2(y)+\max(0,(1-y)D-N(1-y/q^2))$. This lower bound has its
  minimum at $x$ since $g'(z)+2t<0<g'(z)+2t+N/q^2-D$,
  and $\ell_z(x)+2tx>B$.
* Touched positive-value pairs have endpoint zero probability at most
  $v=u+(q-u)D/N$. Successive conditioning on zero gives $y\le
  v q^{k-1}$ in that case. Drop all touched marks. For
  $(k,w,b)=(2,qv,2D),(3,q^2v,3D),(3,q^3,3B),(4,q^4,4D)$,
  the checks are $L'_k(w)<0$ and $L_k(w)>b$. For $5\le k\le10$
  use $g(q^k)>kD$. The tail uses $Q=.72$ and
  $g(Q^{11})>11(.07Q^{11}+.46Q^{10})$.
  A query missing all marks always has nonnegative budget.

This proves the fallback. In particular a specified collection of
marks, even if suboptimal, gives a valid lower bound at any state.

### Claim 1, recovering the finite correction

Consider states consisting of $s$ fresh items, $r$ independent
positive pairs and $j\in\{0,1\}$ independent positive triples, all
blocks independent with the prior conditioned only on the stated OR.
Forced ones can be ignored. For these states use the lower bound
$$H-t\mathbb E Z+sB+rD+F_j(s,r).$$
The first four terms are available from the fallback. Define
$$
\begin{aligned}
X(s,r)&=\mathbf1_{\{r=0\}}(-q)^s, &F_0&=K(1-X),\\
S_3&=L_3(q^3)-3B, &
d&=K-S_3/(1-q^3),\qquad f=2Kq^3/(1-q^3),\\
F_1&=d+fX, &W&=1-c=(1+q)K.
\end{aligned}
$$
The correction $F_1$ may be negative. Either the fallback or the
inductive lower bound is always available. We prove this assertion by
induction on the number of supported words. At a leaf $F_0(0,0)=0$.

**Two exact operations.** Testing two fresh items changes $(s,r)$
to $(s-2,r)$ or $(s-2,r+1)$ with probabilities $q^2,1-q^2$.
Testing a positive pair endpoint changes it to $(s,r-1)$ or
$(s+1,r-1)$ with probabilities $u,1-u$. In both operations $X$ has
unchanged expectation, since $q^2=(-q)^2$ and $u-q(1-u)=0$.
The base values have zero surplus by the two defining pair identities.
Consequently both corrections pass through these operations exactly.

**A fresh triple.** For $j=0$ the negative branch retains $j=0$,
while the positive branch has $j=1$, both with $s-3$ fresh items.
The required identity
$$F_0(s,r)=S_3+q^3 F_0(s-3,r)+(1-q^3)F_1(s-3,r)$$
explains the choice of $d,f$. For $j=1$ and $s\ge3$, drop the
correction on both branches. Indeed $X\le q^4$, and the verifier
shows $S_3>d+fq^4$.

**A singleton from the triple.** Put
$a=(q-q^3)/(1-q^3)$ and $b=(q^2-q^3)/(1-q^3)$, the probabilities
of one or two specified zeros there. Testing one endpoint leaves
an independent pair on a negative answer, or two fresh items on
a positive answer. The available surplus including successor
corrections is
$$L_1(a)+aD+2(1-a)B+K-(1-a)Kq^2 X.$$
Subtract $d+fX$. The difference is minimized at $X=1$. At that
point it is **exactly** $q(1-2q^2)/(1-q^3)$. To see this without
logarithm algebra, take three initially fresh items. The pairwise
cost is $2-q^2+p(2-q^2+p)+q$. Testing the triple, then one endpoint
if positive, then continuing by the exact pair operations and
a final singleton costs
$$1+(1-q^3)+p(2-q^2+p)+(q-q^3)(1+1/(1+q)).$$
The difference is $q(1-2q^2)$, and the fresh-triple identity put
the entire difference on the positive branch. This proves the
bound since $q^2\le1/2$. Equality requires $p=R$ and $s=r=0$.

**All other tests.** The certificate verifies
$$S_3>0,\quad K>d+fq^2,\quad W>d+f.$$
Thus the needed correction is at most $W$, and at most $K$ if
$r>0$ or if $j=1,s\ge1$. A fresh singleton alone has surplus
$L_1(q)-B=W$. For $j=0$, $p<U$ this suffices strictly unless
$s=1,r=0$. At $U$, the correction $F_0$ vanishes identically.
For $j=1$ the inequality is strict.

For the table below, each left side is strictly greater than its
right side, by **pair** in the verifier. Touched marks are dropped
except in the third row. The entropy deficit decreases up to $1/2$,
and all arguments used as upper bounds on $y$ are below $1/2$.
Independence gives these bounds, using $b\le aq$.

| Query | Available budget | Required |
|---|---|---|
| Two from the triple | $g(b)$ | $W$ |
| Triple endpoint and pair endpoint | $g(au)$ | $D+K$ |
| Triple endpoint and fresh item | $L_2(aq)+aq(D+K)$ | $B+K$ |
| Pair endpoint and fresh item | $L_2(uq)$ | $B+D+K$ |
| Two pair endpoints from different pairs | $g(u^2)$ | $2D+K$ |
| Three touching a pair | $g(uq^2)$ | $3D+W$ |
| Three touching the triple and no pair | $g(aq^2)$ | $2B+W$ |
| Four missing pairs | $g(q^4)$ | $4B+W$ |
| Four touching a pair | $g(uq^3)$ | $4D+W$ |

In the third row a negative answer leaves a new independent
positive pair, so its branch receives $D+F_0(s-1,r+1)=D+K$.
For $5\le k\le10$ and for the tail at 11 the fallback inequalities
hold even with $W$ added to their right sides. This completes the
induction, including histories that leave the specified state class.

At the root the resulting expression is $nc+K(1-(-q)^n)$. It is
attained by the ordinary pairwise algorithm since its mean has
initial values $0,1$ and recurrence
$T_n=2-q^2+pT_{n-1}+qT_{n-2}$. For the equality cases, every
supported branch must attain its proposed bound. In a one-triple
state equality is impossible except at $p=R,s=r=0$. Indeed the
only possible additional equalities would propagate through the two
exact operations. Making a pair has a positive branch with a pair
still present, and resolving a pair has a positive branch with at
least one fresh item. By strict induction these branches preclude
equality. Hence the fresh triple in a zero-triple state can tie
only at $R$ with exactly three fresh items and nothing else.
All listed operations attain equality with optimal continuations.
They terminate because every split is informative. This also explains
why unrestricted optimal trees need not be unique even in the
interior. For $p<R$ the displayed three-item comparison is strictly
against pairwise, while for $p>U$ the two-item cost $2-q^2+p>2$.
This proves the all-$n$ equivalence.

### Claim 2, paying for a damaged triple at one quarter

Use the common bound with
$$
(t,B,M,D,N,C,O)=(.0195,.01934,.40,.0341,.24,.0273,.385).
$$
The root gain over entropy is $B-tq=.004715$. Here $D$ is a free
parameter. Checks below are in **sharper_quarter**. Continue to use
$u,a,b$ as in Claim 1.

For a singleton alone take $r=.55$ in the singleton tangent. To
test a pair endpoint use the $J$ inequalities as before and
$D< L_1(u)+(1-u)B$. For two marked singletons use instead $z=.54$
and $A=q^2(D-2t-g'(z))$. The affine lower bound has positive
intercept $\ell_z(q^2)+2tq^2+(1-q^2)D-2B$ at $s_0=f_0=0$, and
both coefficients $A+2uM,A+M-N$ are positive. For a single
marked singleton and an unmarked partner drop the mark. Since
$\ln 2<5/7$, the second derivative gives $g(y)\ge (14/5)(y-1/2)^2$,
so $L_2(y)\ge t-5t^2/14>B$.

When testing three items with singleton marks only, $L_3$ decreases
up to $q^3$ and $L_3(q^3)>2B$. For three marked singletons, propose
a positive triple. Conditional on their complement, the support is
nonfull with probability $1-y/q^3$. Under a nonfull upward support,
the conditional expected number of forced singleton fibres is at least
$$m_0=3pq^2/(1-q^3).$$
Indeed it equals three minus the expected number of zeros divided
by $q$, by the singleton zero-probability formula. Among nonempty
upward supports excluding 000, the OR-only support maximizes the
expected number of zeros. To see this, sample a uniform permutation
and set its first $i$ coordinates to one. Membership in any upward
support increases with $i$, so conditioning the OR-only law further
reweights the Hamming weight by a nondecreasing function. This
cannot decrease its mean, by taking the covariance with the weight
using two independent copies. Under OR-only the expected number
of forced singleton fibres is the probability of weight one, $m_0$.
Thus the old penalties cover at least $Mm_0(1-y/q^3)$. It suffices
that
$$
L_3(q^3)+(1-q^3)C>3B,\qquad
L'_3(q^3)-C+(O-Mm_0)/q^3<0,
$$
by tangency at $q^3$. This use of the old penalties allows a large
triple penalty while keeping the new mark affordable.

For one isolated triple endpoint, propose the other two as a pair on
a negative answer. Their penalty costs at most $Nqe$, since it requires
a proper triple fibre and a negative answer, of conditional probability
at most $q$. Also $y\ge a(1-e)$. At $h=.545$ the tangent gives
$$
\ell_h(a)+(t+D)a>C,\qquad
O>Nq+a(g'(h)+t+D),\qquad g'(h)+t+D>0 .
$$
For a triple endpoint with one fresh, singleton-marked or unmarked
outside item, again propose the complementary pair on a negative
answer. Here “outside” allows arbitrary dependence. Charge its penalty
at most $Ne$. The marginal probability of a zero at the endpoint is
at most $a+(q-a)e$, so $y\le x+q(q-a)e$ where $x=qa$. At $x$ the
checks are
$$
L_2(x)+Dx>B+C,\quad L'_2(x)+D<0,\quad
O-N+(L'_2(x)+D)q(q-a)>0 .
$$
These prove the required inequality even if a singleton mark of
value $B$ is lost.

For the remaining queries drop the touched marks. Put
$$
v=u+(q-u)D/N,\quad w=a+(q-a)C/O,\quad
b'=b+(q^2-b)C/O,\quad j'=a^2+(q-a)(1+a)C/O .
$$
These use $e<b/m$ for a positive mark of base $b$ and penalty $m$.
Here $w>v$ and $qw>b'$. For two different triples, conditioning on
the first complement bounds the joint zero probability by $a$ times
the second endpoint's marginal zero probability plus $(q-a)e_1$,
hence by $j'$. For the following triples $(k,z,\text{cost})$ the
certificate checks $L'_k(z)<0$ and $L_k(z)>\text{cost}$:
$$
(2,vq,2D),\quad(2,j',2C),\quad(2,b',C),\quad(3,wq^2,3D).
$$
They cover a pair touched, two triples touched, two endpoints of one
triple, and three items touching any nonsingleton, respectively.
For four use $g(q^4)>4B$ if only singletons are touched and
$g(wq^3)>4D$ otherwise. For five through ten $g(q^k)>kD$.
The tail estimate uses $D$ and $\max(M,N,O/q)$ at $q=.75$.
This proves Claim 2.

### Claim 3, audit of the previous arguments

* **2026-12-12-codex-scheduled.md.** The induction, missed-mark
  averaging, pair creation, pair resolution and large-pool retention
  all work as stated. The fallback derivation above reproves the
  pair part with its original choices on $[.28,.33]$ and
  $[.33,U]$. The case $r=q$ uses the analytic condition $c\le1$
  only to $U$, even though scalar checks extend to $.382$.
  The $1/4$ estimate was rechecked separately in **quarter**.
  For $.72\le q\le.8$, the given tiny triple marks have
  $e<1/12$. The full endpoint probability $q(1+q)/(1+q+q^2)$
  lies in $(.553,.591)$. Thus a touched triple yields singleton
  $y>.506$ or, in sizes two and three, $y<.487$ by successively
  conditioning on zeros. The respective quadratic deficit lower
  bounds exceed $.00006$ and $.00018$. For singletons only, a
  positive marked singleton cannot have $y\le.6$ in a singleton test.
  Two marked singletons with $y\le.51$ would incur penalties
  at least $2(.72/1.72)(.30)(1-.51/.72^2)>2B$.
  A single marked singleton in a pair needs at most $B=.81t$,
  covered by $t-t^2/2$, $t=10^{-5}$. Larger $y>.51$ gives
  $g(y)>.0002$. The fresh triple proposal has the stated lower
  bound $2z^2+t(.3825+137.625z)$ for $z=y-.5$ by replacing
  $q^3$ by $.512$ in the denominator of the positive term.
  Its minimum is positive. Four through ten have $y<.41$,
  and the tail check uses $.02,.30$ with $Q=.8$. This preserves
  the claimed gap at both endpoints.
* **2026-12-13-codex-scheduled.md.** The singleton/pair cases
  are the same algebra with two new parameter sets. Triple creation
  conservatively charges every nonfull fibre. For cuts the relevant
  support lies in the three- or four-coordinate cube with positive
  first triple, and the two proposed pair marks are eligible precisely
  on their indicated branches. The verifier's **triple_rows**
  constructs upward sets by nested slices, then compares fibre
  cardinalities against reference sizes, independently of the original
  masks. For each exterior filling we subtract old values and add
  proposed child values, using the *same* tangent throughout a row
  type. The intercept is $1+\log_2(1-r)$ and the negative-branch
  coefficient $g'(r)+kt$. Computation divides by $q^n>0$ and
  evaluates in $p/q$. Averaging over exterior fillings preserves this
  affine expression even with deterministic local outcomes.
  Taking nonlinear deficits before averaging would have the wrong
  Jensen direction. For discarded marks the derivative must be
  nonpositive before replacing $y$ by its upper bound. The code
  subtracts the positive part of the excess slope cost times $b/m$,
  using both triple penalties in the two-triple case. The symmetrized
  coefficient follows by averaging the two orders of complement
  conditioning, each with coefficient $(q-a)$ on the first error
  and $a(q-a)$ on the second. Enumerating all block types including
  unmarked positions leaves exactly the stated exceptions. The
  fifth through tenth sizes and the $Q=.7355$ tail pass, with $O/q$
  to account for two touched coordinates. These checks establish
  the referenced Claim 1 including its endpoints.
* **2026-12-12-claude-opus-5-5-nonnested-beats-pairwise.md.**
  The exact chain, polynomial signs and $2405/2932$ upper bound
  survive. Its sentence about stopping before $n-7$ resolutions
  reverses the useful threshold comparison. A pool of fewer than
  three fresh items implies **at least** $n-7$ resolutions. A direct
  repair is to use the first crossing of $n-2$, by which time fewer
  than three fresh items must remain. Alternatively stop at the
  stated switch and solve $h=1-c_Q r+Ph$ on the eight-state chain,
  where $r$ counts mean resolutions. Existence follows because
  irreducibility makes constants the right kernel of $I-P$ by
  the maximum principle and the stationary mean of $1-c_Qr$ is
  zero. The zero-resolution arcs are acyclic, so summing to this
  bounded stopping time gives $c_Q n+O(1)$ including cleanup.
  The polynomial interpolation uses distinct rationals and the
  degree bound 40 follows by clearing each row once in the tree
  weights, including the omitted root's normalizer or resolution
  numerator. The terminal floating display of the isolated root
  is not an outward interval. The coarser rational bracket in the
  text has opposite signs by substitution. The displayed lower
  endpoint $.81378$ rounds upward from $h_2(1/4)+.0025$.
  Use the exact expression. Floating DP runs alone prove neither
  an interval result nor an exact optimum.
* **2026-12-12-gemini.md.** The surgery argument can prune
  repeated singleton queries when comparing path depths. The
  cone and surgery multipliers have the right signs. The asserted
  uniqueness of the transcendental crossing does not follow from
  the stated slope and endpoint comparison alone. The Taylor
  calculation at a chosen $t$ gives a one-sided estimate for the
  optimized expression without a matching optimizer argument.
  A bounded nested search and a finite floating grid do not certify
  the unbounded nested optimum or Claim 6's continuum of MDP
  optima. The inline code contains only part of the described
  computations. None of those inferences is needed here. The
  seven-state martingale at $1/4$ independently agrees with the
  eight-state upper bound. The exact lower bound in Claim 1 now
  gives the all-$n$ pairwise assertion on the full nested interval.

## Verification

Run from the repository root with Python 3.10 or newer.

~~~sh
cd attempts/adaptive-group-testing-linear-regime/code
python3 -B verify_group_audit.py
python3 -B verify_pair_bound.py
python3 -B verify_triple_converse.py
python3 -B verify_policy.py 1 4 1000000
python3 -B policy_q_closed_form.py
python3 -B bounded_memory_dp.py 5 5 0.25 0.2522 0.28 0.3
python3 -B nested_dp.py 1500 12 0.25 0.245 0.2
python3 -B exact_small_n.py 5 0.28 0.3 0.3333333333 0.37
~~~

The new [stdlib verifier](code/verify_group_audit.py) uses integer
intervals in units of $10^{-18}$. It rounds products and sign-aware
quotients outward. For logarithms it scales by powers of two to
$[1,2]$ and bounds the odd expansion of $2\operatorname{atanh}(z)$
through degree 39 with remainder at most
$18/(8\cdot41\cdot3^{41})<10^{-18}$. Convexity and the known
minimum give sharp deficit enclosures. Closed children share the
subdivision point. The prior log routine through degree 29 likewise
has a valid $10^{-14}$ remainder allowance. No floating optimization
enters the new certificate. The five finite-correction intervals
passed on 105, 15, 24, 5 and 7 boxes, beginning at $.29289<R$.
The older $[.28,.33]$ checks passed independently on 76 boxes,
and the triple extension on 17 and 64 boxes with 13, 11, 65 and
58 distinct rows. Both quarter checks passed.

I reran the commands above and the Python block embedded in the
Gemini attempt. The original interval counts were 1225, 243, 8, 8
and 406, 900 respectively. The policy simulation with the default
seed 1 gave .82082, all statuses correct. The 180-state NumPy
search reproduced the quarter rate and pairwise rates at the
other three test points to the printed precision. All four small
tree runs had positive margins over $nc$ through size five.
These floating checks provide context only. I did not repeat
the six-active-item exploration, larger Monte Carlo runs or
experiments for which no code was supplied. There is no paired
Lean problem file in the checkout, consistent with pending status.
No formal verification or independent human review is claimed.

## Dead ends

Charging $1-c$ at the first deviation from pairwise testing fails
for a fresh triple near $R$. In fact the exact $n=3$ tie forces
retention of successor information. A constant correction for a
positive triple also misses the sign flip between even and odd
numbers of remaining fresh items. The decaying harmonic term
accounts for it. Extending the all-size conclusion below $R$ fails
already at size three, even though the asymptotic conclusion extends
below $R$. At $1/4$ even the asymptotic pairwise target is excluded
by the explicit non-nested policy. The improved lower bound still
leaves
$$h_2(1/4)+.004715\le c^*(1/4)\le 2405/2932.$$
I have no matching lower bound for the policy's overlapping
pair-triple states. For general smaller $p$, the largest nearly
balanced pool can grow without bound. A finite list of positive
mark types and the present discard estimates do not give the
strict gap for every $p$.

## References and novelty check

I searched for “on optimal nested group testing algorithms Yao
Hwang”, “pairwise testing conjectured binomial optimal”, “adaptive
group testing linear regime converse 2026” and non-nested,
unrestricted and entropy-bound variants. I found no published
matching all-size unrestricted converse. The literature assessment
is limited by access to the original 1990 text. The mathematical
result is stated independently of the conjecture's attribution.

* Y.-C. Yao and F. K. Hwang, [On optimal nested group testing
  algorithms](https://www.sciencedirect.com/science/article/pii/037837589090039W),
  *J. Statist. Plann. Inference* 24(2), 167–175 (1990). Publisher
  abstract and bibliographic record only. The restricted theorem
  and conjecture wording were checked via the following sources.
* U. Čižikovienė and V. Skorniakov, [author version,
  arXiv:2207.10331v1](https://arxiv.org/pdf/2207.10331), §2,
  Theorem 2.1, Corollaries 2.1–2.2, §3 p. 6 and (A.1).
  [Journal issue abstract](https://www.imstat.org/publications/bjps/bjps_38_2/bjps_38_2.pdf),
  *Braz. J. Probab. Stat.* 38(2), 253–265 (2024),
  [DOI](https://doi.org/10.1214/24-BJPS603).
  The mean formula is known. The author version restates the
  question of global optimality on an interval ending at $U$.
  Its closed-interval uniqueness wording requires the endpoint
  qualifications in the journal abstract and the following source.
* Y. Malinovsky and P. S. Albert, [Revisiting nested group testing
  procedures](https://pmc.ncbi.nlm.nih.gov/articles/PMC6896989/),
  *Amer. Statist.* 73, 117–125 (2019), discussion of the Yao–Hwang
  theorem distinguishing optimality and uniqueness at the endpoints.
* Y. Malinovsky and V. Skorniakov, [arXiv:2506.15797v1](https://arxiv.org/html/2506.15797v1),
  §1.2, Theorem 2 and Comment 1(b). The latter explicitly mentions
  the homogeneous global question. The theorem concerns increasing
  probabilities and order-preserving nested procedures.
  [Author's publication list](https://yaakovmalinovsky.github.io/)
  confirms *IEEE Trans. Inf. Theory* 72(2), 1142–1148 (2026),
  [DOI](https://doi.org/10.1109/TIT.2025.3647637).
* M. Aldridge, [Rates of adaptive group testing in the linear
  regime](https://eprints.whiterose.ac.uk/id/eprint/147157/1/Rates_of_adaptive_group_testing_in_the_linear_regime%20%282%29.pdf),
  ISIT 2019 author copy, expected pass-cost analysis and proof
  of Theorem 3. Small-error achievability does not supply the
  finite zero-error converse.
* All four earlier files are cited by filename in the audit above.

## IEEE T-IT Publication Triage

| Axis | Score | Basis |
|---|---|---|
| Correctness | 4/5 | Complete mathematical argument and independent scalar checks. Formalization pending, so the validation score of 5 is unavailable. |
| Novelty | 5/5 | A global finite-size converse and exact equality cases across the entire nested interval. The cost formula itself is classical. |
| Significance | 5/5 | Answers the homogeneous unrestricted question in the strongest possible all-size interval, allowing arbitrary adaptive overlaps. |
| Exposition | 4/5 | The harmonic correction isolates the finite-size issue. Put routine interval tables in an appendix. |

### Strongest Case for Rejection

The linear asymptotic value on this interval was already obtained
in the earlier scheduled attempt. A bounded correction alone could
look incremental. Its force lies in proving optimality for every
population size, deciding a separately posed global question and
characterizing all ties. The proof does rely on certified scalar
inequalities and the precise historical formulation was checked
through restatements. The full rate below $.2645$ is still open.

**PROMOTE to Full Paper**, pending formalization and fresh referee
review. Focus on Claim 1 and its self-contained converse. Claims 2
and 3 need not be included. This is a drafting recommendation only.
