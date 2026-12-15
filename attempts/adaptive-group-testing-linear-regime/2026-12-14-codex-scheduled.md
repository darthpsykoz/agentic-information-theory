---
problem: adaptive-group-testing-linear-regime
date: 2026-12-14
attempter: codex-scheduled
model: GPT-6
type: partial-result
status: unverified
---

## Summary

Overlapping tests beat the optimal nested procedure **for every**
$0<p<p_Q=0.25212109\ldots$, including arbitrarily small prevalences.
For $0<p\le .132$ the unrestricted cost is within $.008p$ of entropy,
and the saving over nested testing exceeds $.017p$ tests per item.
I also obtain a continuous periodic second-order term for the unrestricted
optimum as $p\downarrow0$. Its value, even whether it vanishes, is open.

## Approach

Count tests per **defective**. Run an arbitrary adaptive algorithm on
blocks, using their ORs as virtual items. After the block ORs are known,
locate each positive block's first defective and return the whole unexamined
suffix to the supply of fresh items. This changes prevalence while
adding exactly one test per defective for each doubling of block size.
Consequently, certifying a short interval of moderate prevalences can
give a result all the way down to zero.

For the converse within nested testing, a fresh pool starts a search
for one defective. Its cost is bounded by geometric prefix coding.
Relaxing the integer positions of the geometric source, while keeping
code lengths integral, gives a lower bound suited to the same scaling.

## Claims

Use $q=1-p$, $s=-\ln q$, $p(s)=1-e^{-s}$ and
$$F(s)=c^*(p(s))/p(s),\qquad R(s)=F(s)-\log_2(e/s).$$
Here $e$ is Euler's number. Let $c_N$ be the limiting optimal cost
per item for Sobel–Groll nested testing, with the precise rules below.
Let $q_Q$ be the unique root in $(.747,.749)$ of
$2q^4-3q^3-2q^2+q+1=0$ and $p_Q=1-q_Q$.

1. **[proved]** For the unrestricted optimum,
   $$0\le R(s)\le .008\quad (0<p\le .132),\qquad
     0\le R(s)\le .020\quad (0<p\le .218).$$
   In particular $c^*(p)\le h_2(p)+.008p$ on the first interval.
   The upper bounds use a finite integer certificate.
2. **[proved]** $c_N(p)>p(\log_2(e/s)+.025)$, and
   $c^*(p)<c_N(p)$ for all $0<p<p_Q$. The saving exceeds $.017p$
   through $.132$ and $.005p$ through $.218$.
3. **[proved]** There exists a one-periodic function $G$ with values
   in $[0,.008]$ and Lipschitz constant at most $2\ln 2-1$ such that
   $$c^*(p)=h_2(p)+pG(\log_2 s)+o(p)\qquad(p\downarrow0).$$
   An exact infimum formula is given below. Periodicity allows a constant.
4. **[proved]** For each fixed $0<p<1$, $c^*(p)$ also equals the
   infimum fixed test budget per item for vanishing block error under
   the same i.i.d. law. Thus the bounds apply to that operational
   formulation too.

## Details

### Block substitution and Claim 1

The limit defining $c^*$ equals the infimum over finite sizes by
subadditivity, using independent batches. The same applies to nested
testing. The zero-error counting bound follows by coding the input by
its transcript. The geometric law $p q^i$, $i\ge0$, has entropy
$h_2(p)/p$. It is also the law of $\lfloor X/s\rfloor$ for a
unit exponential $X$. The conditional differential entropy on each
bin is at most $\log_2 s$, by comparison with the uniform density.
Thus $h_2(p)/p\ge\log_2(e/s)$, proving $R\ge0$. Directly,
$$h_2(p)/p=-\log_2(1-e^{-s})+\frac{s}{(e^s-1)\ln 2}
 =\log_2(e/s)+o(1).$$

Fix an integer $m\ge1$, put $P=1-q^m$, and choose a finite zero-error
tree on $b$ i.i.d. Bernoulli($P$) bits of mean length $T$.
Take $bm$ fresh physical items and run this tree on the $b$ disjoint
block ORs. Each virtual query is one physical OR of a union. With all
block ORs determined, the blocks are conditionally independent with
just their own OR restrictions, because the whole transcript depends
only on those ORs. In each positive block find the first defective by
an alphabetic binary tree, querying the left part of the current
interval. Let $L$ be the conditional mean depth under weights
$p q^i/P$, $0\le i<m$. The search reveals only a string of zeros
and the following one. Return everything after that one to the fresh
pool. All returned items are again independent with the original
prior, even conditional on the transcript. Negative blocks are resolved.

This round has mean cost $T+bPL$ and discovers $bP$ defectives in
expectation. Repeat while there are at least $bm$ fresh items.
Each round removes at least one item per block, so summing conditional
expectations to the bounded stopping time is valid. Expected total
discoveries are at most $np$. Finish individually for less than $bm$
more tests. Dividing by $np$, sending $n$ to infinity at fixed $b,m$,
and taking the infimum over $b$ gives
$$F(s)\le F(ms)+L.$$
In particular $R(s)\le R(2s)$. More generally let $k=\lfloor\log_2 m\rfloor$.
In a complete alphabetic tree give the first $2^{k+1}-m$ leaves
depth $k$ and the rest depth $k+1$, by splitting the rightmost
$m-2^k$ leaves at depth $k$. Decreasing weights give the shorter
leaves at least their uniform mass. Hence
$$R(s)\le R(ms)+\psi(\log_2 m),\qquad
 \psi(t)=2(1-2^{-\{t\}})-\{t\},\quad \{t\}=t-\lfloor t\rfloor.$$

It remains to bound $R$ on $[.068,.132]$ and $[.132,.218]$ in the
**prevalence** variable. For smaller $p$ double $s$ repeatedly until
the prevalence first reaches $.068$. It is then at most
$1-(1-.068)^2=.131376<.132$. This establishes the asserted extension
as soon as the next certificate is proved.

### A certificate for the two prevalence intervals

The [checker](code/verify_scheduled_lift.py) specifies eleven concrete
policies in `POLICIES`. Each key gives the minimal known-positive
sets of active items as integer bit masks. The empty tuple means all
unresolved items are fresh. An action $(A,j)$ tests the active mask
$A$ together with $j$ fresh items. For example the last policy starts
with a fresh triple and, if positive, tests one member with a new
item. At most nine items are involved at once.

On a negative result remove all queried coordinates, and on a positive
one append the tested set to the constraints. Record each singleton
constraint as a discovered defective, discard all constraints it
satisfies, and delete redundant supersets. Return unused items to the
fresh pool. This is exact since the remaining product prior is
conditioned on precisely the remaining positive clauses. To relabel,
order the coordinates by their binary vectors of clause memberships,
taking the least sorted tuple of masks over clause orders. Ties of
identical columns are immaterial. The checker verifies each state is
in this form and each transition is informative and stays in the table.

At the start of each step require nine fresh items. If fewer remain,
finish the at most seventeen unresolved items individually (active
size at most nine). Every preceding query strictly reduces the size of
the supported input set on either answer, so even the crude bound
$2^n$ suffices for stopping. For each state $i$, write $J$ for the
next state and $d$ for the number of newly inferred defectives. It
suffices at prevalence $p$ to find finite state values $h_i$ with
$$\mathbb E[1-F_0 d+h_J-h_i\mid i]\le0,\qquad
 F_0=\log_2(e/(-\ln(1-p)))+\delta.$$
Indeed the sum telescopes, giving mean cost at most
$F_0 np+\max h-\min h+17$. No stationary convergence assumption is needed.

Here are the details of the interval proof. In the table, interval
endpoints are divided by $10^5$. All closed intervals include both
endpoints. The split into boxes is automatic.

| Lower | Upper | $\delta$ | States | Boxes |
|---|---|---|---|---|
| 6800 | 7619 | .008 | 39 | 6 |
| 7619 | 8965 | .008 | 39 | 6 |
| 8965 | 10239 | .008 | 15 | 8 |
| 10239 | 11516 | .008 | 32 | 5 |
| 11516 | 11879 | .008 | 30 | 3 |
| 11879 | 12500 | .008 | 32 | 5 |
| 12500 | 13200 | .008 | 7 | 3 |
| 13200 | 15093 | .020 | 26 | 4 |
| 15093 | 18124 | .020 | 11 | 5 |
| 18124 | 20727 | .020 | 8 | 6 |
| 20727 | 21800 | .020 | 7 | 1 |

For each box use the midpoint tangent to $F_0$ in $p$.
Its derivative is $-1/(qs\ln 2)$ and its second derivative is
$(1-s)/(q^2s^2\ln 2)>0$ here. Round the tangent **down** at
both endpoints and interpolate to give an affine price $f\le F_0$.
A floating linear solve suggests endpoint values for $h$, which
are then rounded to integers in units of $10^{-18}$ and interpolated
affinely. The solve has no evidentiary role.

Write $p=(1-u)a+ub$ on a box $[a,b]$. Enumerate every local word
satisfying the old clauses, including all assignments to the new
items. A word of weight $w$ on $r$ bits contributes
$$p^w(1-p)^{r-w}(1-fd+h_J-h_i).$$
The sum is the desired expectation with $f$ in place of $F_0$,
multiplied by a strictly positive normalizer. Expand each linear
factor using its two endpoint values times $(1-u),u$. After summing,
every coefficient of $(1-u)^{r+1-l}u^l$ is strictly negative, as
checked with integers after clearing common denominators. Since
$d\ge0$, increasing $f$ to $F_0$ preserves the inequality. This proves
Claim 1.

### Claim 2. A lower bound for every nested procedure

In the usual nested model a test either starts a fresh pool or
splits a known-positive group by testing a nonempty proper subset.
In a split, retain the tested part if positive and release the
untested part as fresh. If negative, retain the complement. A
positive singleton resolves a defective. This allows even interleaving
several such searches on disjoint groups. At every step the groups
have independent conditional laws, each conditioned only on its own
OR, independent also of the fresh supply.

Let $L_G(q)$ be the infimum mean length of a binary prefix code
for the geometric law $p q^i$. Consider one start of size $m$,
counting the initial test and all its descendant splits, ending
once a single defective is located or the first test is negative.
Conditional on a positive initial test, the subsequent splits form
a binary tree with $m$ leaves. Order the tested subset before its
complement at each node. The leaf weights in this order are
$p q^i/(1-q^m)$, since each leaf describes the first one in that
order. This argument allows random scheduling. At a split the
transition law depends only on the current group size and the size
tested. One can therefore sample the split sizes from their conditional
laws given the local search history, using independent coins at each
possible node. Intervening work supplies no information about the
retained group under the stated conditional independence. This
reproduces the local law as a mixture of such trees.

Given any one tree of conditional mean depth $L$, prefix its use by
repeatedly asking whether the next $m$ positions contain a one,
stopping at the first positive pool. This is a geometric prefix code
of mean $1/(1-q^m)+L$. Hence the expected cost of the start,
$1+(1-q^m)L$, is at least $(1-q^m)L_G(q)$, also after mixing.
Each positive start accounts for exactly one discovered defective.
Summing over starts yields the finite lower bound $np L_G(q)$.
The reverse asymptotic inequality follows by using a Golomb code,
whose ordered remainder tree can be implemented by these splits,
as in the block argument with $b=1$. Only the lower bound is needed.

For a uniform estimate on $L_G$, give interval $[is,(i+1)s)$ the
integer code length $l_i$ and call this function $l(x)$. Kraft gives
$\int_0^\infty 2^{-l(x)}dx\le s$, and the mean length is
$\int_0^\infty e^{-x}l(x)dx$. Choose an integer $k$ so that
$y=2^k s\in[\ln 2,2\ln 2]$ and put $a=y-\ln 2$. Relax the problem to allow
integer lengths of either sign and unrestricted switch locations. The minimizing schedule uses $k$ up to $a$ and $k+j$ on
$[a+(j-1)\ln 2,a+j\ln 2)$ for $j\ge1$. Indeed its Kraft integral
is $2^{-k}(a+\ln 2)=s$. For $\lambda=2^{k+1}e^{-a}$ it minimizes
$e^{-x}l+\lambda 2^{-l}$ pointwise, since the difference on increasing
$l$ by one is $e^{-x}-\lambda 2^{-l-1}$, increasing in $l$ and
zero at the indicated switch. Integrating and using the Kraft
inequality proves the comparison. Its mean is $k+2e^{-a}$. Thus
$$L_G(q)-\log_2(e/s)\ge \log_2(y/e)+4e^{-y}>.025.$$
The last inequality is checked on $[.693,1.387]$ by `nested`.
This proves the quantitative separation through $.218$.

For $.218\le p<p_Q$, use the last seven-state policy in the
certificate, equivalent to NN7 from
[2026-12-12-gemini.md](2026-12-12-gemini.md), with the cost of
policy Q from
[2026-12-12-claude-opus-5-5-nonnested-beats-pairwise.md](2026-12-12-claude-opus-5-5-nonnested-beats-pairwise.md).
Its asymptotic cost per item is
$$C_Q=\frac{2+5q-3q^2-8q^3+6q^4-q^5}{D},\qquad
 D=1+3q+q^2-3q^3+q^4>0.$$
For an independent check, solve the seven state equations above
with equality, price $F_0$ unknown and $h_{\emptyset}=0$. Clearing
each row's probability normalizer gives entries of degree at most
five in $q$. The graph is strongly connected with positive probability
on every edge and some discoveries. The system is nonsingular, since
averaging a homogeneous solution against the stationary law forces
the price to vanish, and harmonic functions on this graph are
constant by the maximum principle. Thus the price is a quotient of
determinants of degree at most 35. The checker verifies that it equals
$C_Q/p$ at 41 distinct rationals, proving the identity after cross
multiplication (degree at most 40). Telescoping gives the stated
rate since at most seventeen discoveries remain for cleanup.

By Gallager and Van Voorhis, the optimal geometric code uses modulus
$m$ with $q^m(1+q)\le1\le q^{m-1}(1+q)$, allowing ties.
Here $.747<q\le.782$, so $m$ is two or three. For two the
remainder costs one bit and for three the depths are $1,2,2$.
Adding the unary part of mean $1/(1-q^m)$ and multiplying by
$p$ gives the respective nested rates
$$C_2=(2-q^2)/(1+q),\qquad C_3=(2+q-2q^3)/(1+q+q^2).$$
Direct subtraction gives
$$
C_Q-C_2=\frac{q(2q^4-3q^3-2q^2+q+1)}{(1+q)D},\qquad
C_Q-C_3=-\frac{q^2(1-q)(1-q^2)^2}{(1+q+q^2)D}.
$$
The quartic has opposite signs at $.74787890802$ and
$.74787890803$ by rational substitution, and derivative
$8q^3-9q^2-4q+1<0$ on $[.747,1]$. Both differences are negative
in the required range. This completes Claim 2 without assuming that
a bounded nested search has found the optimum.

### Claim 3. A periodic second-order term

At each $z\in\mathbb R$ define
$$G(z)=\lim_{j\to\infty} R(2^{z-j})
      =\inf_{j\ge0} R(2^{z-j}).$$
Existence follows from the doubling inequality and the lower bound
zero. Shifting the index gives periodicity. Claim 1 gives the range.
Also $R$ is upper semicontinuous on $(0,\infty)$, being obtained
from the infimum over finite trees, each with continuous expected cost.

To get a modulus independent of the scale, fix $t>0$, let
$s_j=2^{z-j}$ and $m_j=\lfloor t/s_j\rfloor$ for large $j$.
The general block inequality and upper semicontinuity give
$$G(z)\le R(t)+\psi(\log_2 t-z)$$
since $m_js_j\to t$ and the periodic extension of $\psi$ is
continuous at the integers. This gives the exact formula
$$G(z)=\inf_{t>0}\{R(t)+\psi(\log_2 t-z)\},$$
using $t=s_j$ for the reverse inequality. In this infimum $R(t)$
can itself be expanded over all finite trees. This is a one-sided
approximation formula with no effective stopping bound.
The absolute slope of $\psi$ is bounded by $2\ln 2-1$ on each
unit interval, giving the same Lipschitz bound for $G$.

Convergence is uniform for $z\in[0,1]$. For each $\epsilon>0$ the
sets $\{z:R(2^{z-j})-G(z)<\epsilon\}$ are open relative to that
interval, increase with $j$, and cover it. Compactness gives a
single sufficient $j$. Writing $\log_2 s=z-j$ now proves Claim 3
using the entropy asymptotic above.

### Claim 4. Fixed budgets and vanishing error

Suppose a strategy with budget $t$ has error probability $\epsilon$.
Condition on any private randomness. After a transcript remove the
coordinates covered by negative tests. On the remaining coordinates
the posterior support is upward closed and the weights proportional
to the product prior. If the support is ambiguous, any most probable
word has a feasible neighbor one flip away. Any zero among the remaining coordinates can be raised,
and if the word is all ones, upward closure from any different word
permits lowering at least one bit. The neighbor has relative mass
at least $\min(p/q,q/p)$. Hence the conditional error on such a
transcript is at least $\min(p,q)$, even with the best decoder.
Averaging also over the coins, ambiguous transcripts occur with
probability at most $\epsilon/\min(p,q)$. Test individually on
these transcripts and use the unique compatible answer elsewhere.
This proves
$$T_n^*(p)\le t+n\epsilon/\min(p,q).$$
For the reverse direction repeat a fixed finite zero-error tree on
independent batches, handling the incomplete batch individually.
Allow a fixed positive slack per item over the mean and truncate
at the resulting deterministic budget. By the law of large numbers
the error vanishes. Take the infimum over batches and slack.
This concerns fixed $p$ and the i.i.d. source. The neighboring-word
argument does not carry over to a fixed number of defectives.

## Verification

From the repository root with Python 3.10 or later, standard library only,

~~~sh
python3 -B attempts/adaptive-group-testing-linear-regime/code/verify_scheduled_lift.py
~~~

I obtained 1,562 nested boxes, the seven-state connectivity and 41
rational checks, and 246 state entries across eleven policies with 52
boxes. For the nested comparison, the checker uses the log at the
left endpoint and the exponential at the right, bounded below by
the degree-17 Taylor polynomial about zero by the sign of the
remainder. It reuses `Box` and `log2` from
[verify_group_audit.py](code/verify_group_audit.py). Bounds use
integer multiples of $10^{-18}$, outward rounding and range reduction
to $[1,2]$ for the natural logarithm. The odd expansion of
$2\operatorname{atanh}((x-1)/(x+1))$ through degree 39 has tail
at most $18/(8\cdot41\cdot3^{41})<10^{-18}$ there.
Both children contain the split point. The checker also verifies the
endpoint overlap needed for doubling.

I found the policies by restricting the earlier
[bounded-memory search](code/bounded_memory_dp.py) to at most three
minimal positive constraints and at most nine active and newly drawn
items combined, canonicalizing by permutations of constraints.
The full policy tables are supplied as witnesses. No assertion about
the optimality of that search or any floating estimate is used.
The proof is unrefereed. The catalog says `lean_status: pending`
and the checkout has no frozen statement for this problem.

## Dead ends

I first tried to match the unrestricted cost by composing local
prices for independent positive groups. A cut through a positive
triple with a fresh coordinate creates overlapping constraints. The
price of two independent groups has no justification there. Even
the best earlier unrestricted quarter converse in
[2026-12-14-codex-audit-and-sharpening.md](2026-12-14-codex-audit-and-sharpening.md)
leaves a gap between $h_2(1/4)+.004715$ and $2405/2932$. The finite
state inequalities here bound the cost from above only.

The block argument also explains a limitation of fixing a single
effective prevalence. For general integer ratios its rounding cost
$\psi$ need not vanish with $p$. The certified interval spans a full
doubling and avoids that cost. The periodic limit alone supplies no
positive lower bound on the excess. I cannot determine $G$, decide
strict excess over entropy for every small $p$, or give matching
unrestricted costs at $1/5$ or $1/4$.

## References and novelty check

I searched for optimal nested binomial group testing, geometric
Golomb codes, non-nested asymptotic improvements, tests per positive
at small prevalence, second-order periodic terms and the relation
between vanishing error and zero-error expected cost. I found the
nested asymptotic and geometric coding results below. I did not
find the unrestricted scaling inequality, periodic limit or uniform
separation down to zero in these sources. I make no independent
priority claim for the elementary error conversion.

- N. Zaman and N. Pippenger, [Asymptotic Analysis of Optimal Nested
  Group-Testing Procedures](https://doi.org/10.1017/S0269964816000267),
  2016. I checked the publisher abstract and its displayed periodic
  formula for tests per positive, not the full paper. Up to the
  change from $p$ to $s$, the nested profile there is the same
  function as the relaxed Kraft bound above. Claim 3 concerns the
  unrestricted optimum and gives a smaller uniform ceiling without
  identifying its profile.
- M. Aldridge, [Rates of Adaptive Group Testing in the Linear
  Regime](https://arxiv.org/pdf/1901.09687), ISIT 2019, author
  version, Algorithms 5–6 and Sec. V-B. This analyzes first-defective
  splitting and the expected costs leading to small-error rates.
  The substitution here permits arbitrary overlapping adaptive
  algorithms on the block indicators.
- R. G. Gallager and D. C. Van Voorhis, [Optimal Source Codes for
  Geometrically Distributed Integer Alphabets](https://doi.org/10.1109/TIT.1975.1055357),
  1975. I checked the optimal code and modulus criterion on
  [the journal opening page, p. 228](https://isl.stanford.edu/people/cover/papers/transIT/0226cove.pdf#page=3).
- [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md)
  and [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md)
  give arbitrary-tree converses, together reaching pairwise
  optimality on $[.2645,(3-\sqrt5)/2]$. Claim 4 transfers that
  interval to the i.i.d. vanishing-error budget question if those
  proofs hold. None of Claims 1–4 requires those converses.
- The two Dec. 12 non-nested constructions cited in Claim 2 gave the
  seven- and eight-state versions of the final policy and its comparison
  with pairwise. Their bounded nested computations do not settle
  asymptotic separation at all smaller prevalences. The Dec. 14 audit
  cited above clarified that distinction. The new comparison covers
  the entire interval below $p_Q$ and quantifies the saving near zero.
