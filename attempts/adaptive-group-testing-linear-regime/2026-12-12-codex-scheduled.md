---
problem: adaptive-group-testing-linear-regime
date: 2026-12-12
attempter: codex-scheduled
model: GPT-6
type: partial-result
status: unverified
---

## Summary

Write $q=1-p$, $U=(3-\sqrt5)/2$, $h=h_2$. I get the exact unrestricted
asymptotic tests per item on $[0.28,U]$, including $c^*(1/3)=14/15$.
Pairwise testing attains it. I also get a strict gap above entropy throughout
$[0.2,U]$. The exact costs at $1/4$ and $1/5$ and the general small-$p$
question remain open in this attempt.

## Approach

An OR test can have its ideal half-half split because previous tests have
changed its distribution. To measure this effect, fix all coordinates outside
a small block and ask whether the conditional support on that block still
has its original shape. The probability of a change in shape has an important
advantage over marginal bias. Its expected value stays exactly constant under
any test missing the block. This lets us keep track of many blocks even after
overlapping tests.

## Claims

1. **[proved]** For $7/25\le p\le U$ and every $n$,
   $nc\le T_n^*(p)\le nc+1-c$, where $c=(2-q^2)/(1+q)>h(p)$.
2. **[proved]** For $1/5\le p\le7/25$, $T_n^*(p)/n\ge h(p)+10^{-7}$.
   At $p=1/4$ the stronger bounds are
   $h(1/4)+1/400\le c^*(1/4)\le 23/28$.

Both claims concern i.i.d. zero-error adaptive testing. They use a finite
integer interval certificate below. Neither asserts finite-$n$ optimality
of the pairwise procedure.

## Details

### Upper bound and the accounting rule

For the known pairwise procedure, test two fresh items. After a positive
answer test the first alone. If it is positive, the second is fresh again.
The mean cost $F_n$ obeys
$$F_n=2-q^2+pF_{n-1}+qF_{n-2},\qquad F_0=0,\quad F_1=1.$$
Subtracting $nc$ gives a convex combination of the two previous errors,
proving the upper bound whenever $c\le1$. The limit for optimal testing
exists by subadditivity. At $p=1/3$ the formula gives $(2-4/9)/(5/3)=14/15$.

Consider a deterministic decision tree, pruning determined queries and
omitting known zeros from pools. Randomization cannot help since we can
condition on the coins (there are finitely many inputs, all of positive mass).
At each history remove all coordinates already seen in a negative test.
The remaining law is product Bernoulli conditioned on an increasing event,
the conjunction of the positive OR constraints. Keep forced ones in this law.
Every zero must eventually be removed since otherwise flipping it to one
would preserve the transcript. Given any fixed values of any other coordinates
of positive conditional probability, an item's zero probability is at most
$q$. Indeed, for each filling of the remaining coordinates, changing zero
to one preserves feasibility. In particular the probability $y$ of a negative
answer on $k$ remaining items is at most $q^k$.

Use a collection of disjoint marked blocks. A singleton can always be marked.
A block of size two or three can be marked only if its OR is known positive.
Its reference support consists of all nonzero strings, while a singleton's
is $\{0,1\}$. Given the entire complement of the block, its conditional
support is a nonempty upward closed subset of the reference support, and the
conditional weights are the product weights restricted to that subset.
Let $e$ be the posterior probability over the complement that this subset is
proper. Assign the block value $b-me$, with constants depending on its size.
Write $V$ for the maximum sum of values over disjoint markings, allowing
the empty collection. Use only positive-value blocks in a maximizer.

Let $Z$ count the remaining zeros, $H$ be the current joint entropy in bits,
and put
$$\Phi=H-t\mathbb E Z+V,\qquad g(y)=1-h(y),\qquad R_k(y)=g(y)+kty.$$
All expectations use the current posterior. At a leaf $\Phi=0$ since every
remaining item is forced one. At the root, there are no known-positive blocks and marking every singleton gives
$\Phi=n(h(p)-tq+B)$ where $B$ is the singleton base value. A test reduces
entropy in expectation by $h(y)$ and the expected zero count by $ky$.
It therefore suffices to show
$$V-\mathbb E V_{\rm next}\le R_k(y). \tag{1}$$
The expected drop of $\Phi$ is then at most one per query. Summing over
internal nodes with their reach probabilities gives $\mathbb E T\ge\Phi_{\rm root}$.

Any mark missed by the test may be retained with unchanged expected value.
The outcome is a function of its complement. Removed coordinates have known
values, so conditioning on the remaining complement after the test supplies
the same information as before. This argument also applies to individual
complement fillings on which a positive answer is already guaranteed by an
outside item. Below we can propose any disjoint successor marking and drop
negative values, as the successor uses the maximum.

For large pools keep touched marks on a positive answer and drop them on a
negative answer. A touched block meeting the test in $j$ coordinates loses
at most $b y + m q^{k-j}$ in expectation. Indeed the base is lost only on
negative answers, and the penalty can increase only on complement fillings
with every one of the $k-j$ outside pool items zero. An informative test
cannot contain an entire known-positive block. Thus $j\le1$ for pairs and
$j\le2$ for triples. There are at most $k$ touched blocks. For $k\ge11$ the
following bounds suffice, for Claims 1 and 2 in that order.
$$k(.07 q^k+.46 q^{k-1})\le g(q^k)\quad(q\le.72),\qquad
k(.02 q^k+.30 q^{k-1})\le g(q^k)\quad(q\le.80).$$
In the second application a triple penalty is at most $.30q$.
It suffices to check $k=11$ at the largest $q$ in each inequality by
monotonicity and the ratio $(k+1)q/k<1$.

### Claim 1. Singleton and pair marks

All terminating decimals below denote exact rationals. Set
$$
u=\frac q{1+q},\quad
t=\begin{cases}.024&p\le.33,\\0&p>.33,\end{cases}\qquad
B=c-h(p)+tq,\quad D=g(u)+tu+(1-u)B.
$$
Use $(b,m)=(B,M)$ for singletons and $(D,N)$ for pairs, with $M=.46$,
$N=.35$. The certificate checks $0<B-tq$, $B<D<.07$.
A pair with full reference support has probabilities $u,u,1-2u$ on
$01,10,11$. The choice of $D$ makes (1) tight for resolving such a pair
by a singleton. For combining two fresh items we also have
$$R_2(q^2)+(1-q^2)D=2B. \tag{2}$$
Indeed $2h(p)=h(q^2)+(1-q^2)h(u)+p h(p)$ by the pair procedure, and
$(1+q)c=2-q^2$.

Here and below $g'(x)=\log_2(x/(1-x))$. We use the tangent lower bound for
convex $g$. The named scalar inequalities are checked in
[verify_pair_bound.py](code/verify_pair_bound.py).

**One item.** An unmarked item costs no mark value. For a marked singleton
$y=q(1-e)$. Drop the mark. The tangent at $r=.60$ for $p\le.376$ and at
$r=q$ above that gives $R_1(y)\ge B-M(1-y/q)$ because
$$M\ge q(g'(r)+t),\qquad g(r)+g'(r)(q-r)+tq\ge B.$$
For $r=q$ the second inequality is just $c\le1$ on the stated interval.

If testing the first item of a marked pair, mark the second as a singleton
on a positive answer. Write $a,b,d$ for the probabilities of complement
fillings forcing only the first, only the second, or both. These exhaust
the proper supports, so $e=a+b+d$ and $y=u(1-e)+qb$.
The expected new singleton value is at least $(1-y)B-M(pb+d)$, since the
second is forced on the positive branch precisely in those latter cases.
Using the tangent at $u$, the available amount in (1) minus the proposed
loss is at least
$$Ne-M(pb+d)-L(y-u),\qquad L=B-t-g'(u).$$
This is nonnegative by $L>0$, $N\ge(q-u)L+pM$, $N+uL\ge M$.

**Two items, neither in a marked pair.** If neither is marked there is
nothing to pay. Otherwise propose a pair mark on a positive answer.
Given the complement of the two, the possible supports before testing are
full, already OR-positive, or forcing at least one item. Denote their
probabilities by $1-s-f,s,f$, respectively. Then $y=q^2(1-s-f)$.
The expected new pair value is at least $(1-y)D-Nf$.

If both were marked singletons, their two old penalties sum to at least
$M(2us+f)$. Under an OR-only support each item is forced when its partner
is zero, with probability $u$. Under the last type at least one is forced.
By (2) and the tangent at $q^2$, the surplus in (1) is at least
$$s(A+2uM)+f(A+M-N),\qquad A=q^2(D-2t-g'(q^2)).$$
Both coefficients are nonnegative.

If only one was marked it suffices that
$$R_2(y)+\max\{0,(1-y)D-N(1-y/q^2)\}\ge B.$$
The affine branches meet at $x=q^2(N-D)/(N-Dq^2)$.
Replace $g$ by its tangent at $r=x$ below $.36$ and $r=.38$ from $.36$
onward. The resulting left slope is nonpositive, the right slope
nonnegative, and the value at $x$ is at least $B$.

**Other small pools.** A touched pair of positive value has $e<D/N$,
so a tested endpoint has zero probability at most $v=u+(q-u)D/N$.
Conditioning successively on zeros gives $y\le v q^{k-1}$. Drop all
touched marks. For each row below, the certificate checks
$g'(w)+kt\le0$ and $R_k(w)\ge C$. Thus $R_k(y)\ge C$ for $y\le w$.

| Pool | $w$ | Loss bound $C$ |
|---|---|---|
| Two touching a pair | $qv$ | $2D$ |
| Three touching a pair | $q^2v$ | $3D$ |
| Three missing all pairs | $q^3$ | $3B$ |
| Four | $q^4$ | $4D$ |

For $5\le k\le10$ the check is $g(q^k)\ge kD$ with $q^k<1/2$.
Together with the large-pool estimate this proves (1) for every test.

### Claim 2. Positive triples for $.72\le q\le.80$

Use $t=10^{-5}$, singleton parameters $(B,M)=(.81t,.30)$ and triple
parameters $(6t,72t)$. There are no pair marks. Then $B-tq\ge10^{-7}$.
Throughout, $g(y)\ge2(y-1/2)^2$ follows by the second derivative.

If a test touches a marked triple, its $e$ is below $1/12$.
With full reference support, a coordinate has zero probability
$q(1+q)/(1+q+q^2)$ between $.553$ and $.591$ by monotonicity.
With any proper support it has zero probability at most $q$.
Hence its marginal is greater than $.553\cdot11/12>.506$ and less than
$(11\cdot.591+.8)/12$. A singleton test therefore has $g(y)>6t$.
For two or three tested items $y\le .8(11\cdot.591+.8)/12<.487$,
so $g(y)>18t$. Drop the touched marks in these cases.

It remains to check pools of size at most three missing all marked triples.

- A marked singleton tested alone has $y=q(1-e)$. If $y\le.6$ the mark
  would have negative value. Otherwise $g(y)\ge .02>B$.
- For two marked singletons, use the same complement classification as
  in Claim 1. The old penalties sum to at least
  $2uM(1-y/q^2)$, $u=q/(1+q)$. If $y\le.51$ this exceeds $2B$ since
  $q\ge.72$. Otherwise $g(y)\ge.0002>2B$. For at most one marked item,
  $R_2(y)\ge t-t^2/2>B$ by completing the square. Drop the marks.
- For three items, propose a triple mark on a positive answer.
  Conditional on the complement, the all-zero string is possible only
  under full support, in which case its probability is $q^3$.
  Consequently the expected new mark is worth at least
  $6t(1-y)-72t(1-y/q^3)$. This even charges a penalty when the old support
  was already exactly the reference support. Since $q^3\le.512$,
  $R_3(y)$ plus this lower bound minus $3B$ is at least
  $$2z^2+t(.3825+137.625z),\qquad z=y-1/2.$$
  Its minimum is $.3825t-(137.625t)^2/8>0$.

For $4\le k\le10$, $y\le.8^4<.41$, so $g(y)>60t$ covers all touched
marks. The large-pool estimate completes the argument.

### Stronger estimate at $p=1/4$

Use only singleton marks, $M=.30$, $t=.0102$, $B=.01015$.
Then $B-tq=.0025$. For a singleton the tangent check from Claim 1 works
with $r=.55$. For a pair with at most one marked item use
$g(y)\ge(14/5)(y-1/2)^2$ by $\ln2<5/7$ and the second derivative.
Thus $R_2(y)\ge t-5t^2/14>B$. For two marked items drop both, using
the tangent at $q^2$ and the same penalty estimate as above. The two
checks are
$$R_2(q^2)\ge2B,\qquad 2uM\ge q^2(g'(q^2)+2t).$$
For three items $R_3$ decreases up to $q^3$ and $R_3(q^3)>3B$.
For four, $g(q^4)>4B$, and for five through ten $g(q^5)>10B$.
The same large-pool bound applies.

## Verification

Run from the repository root:

```sh
python3 attempts/adaptive-group-testing-linear-regime/code/verify_pair_bound.py
```

The checker encloses the listed scalar inequalities using integers in units
of $10^{-14}$, subdividing closed intervals at integer midpoints with both
children containing the midpoint. It uses monotonicity for log endpoints,
reduces to $1\le x\le2$, then uses the odd series for $\ln x$ in
$z=(x-1)/(x+1)$ through degree 29. The tail is bounded by
$2/(31\cdot3^{31}(1-1/9))<10^{-14}$. Products and reciprocals round outwards.
The four ranges starting at $.28,.33,.36,.376$ passed in 1225, 243, 8 and 8
boxes. The last extends to $.382>U$ for the numerical inequalities only.
The analytic condition $c\le1$ ends at $U$. The checks at $1/4$ and both
large-pool bounds passed as well.

The interval proof covers a continuum of parameters without enumerating
decision trees. The reduction to those estimates is a mathematical argument
awaiting independent review. No paired Lean statement was present
(`lean_status: pending`), so there is no formal verification claim.

## Dead ends

I first tried to charge lost entropy against the number of unconstrained
items. A positive pool of arbitrary size can remove all its members from
that count at once. Conditional support makes the cost small unless all
other tested items are zero. A second difficulty is that one marked item
and an unmarked partner can have a balanced OR. Simply discarding the mark
then has no entropy budget. This motivates the zero-count term and creating
new marks on positive answers.

The exact-rate argument does not extend unchanged to $1/4$. With three
fresh items and no triple mark its discard rule would need
$g(q^3)\ge3(c-h(p))+3t(q-q^3)$, already false at $t=0$.
For the small-gap proof, as $q$ grows, a triple endpoint tested with
a fourth item can approach balance and the discard estimate loses its
slack. The argument does not establish a strict gap for every $p<1/5$.

## References and novelty check

No previous attempt directory existed for this problem. I searched for
“binomial group testing lower bound”, “pairwise testing non-nested
optimality”, and “adaptive group testing linear regime” including recent
arXiv results. I found the pairwise upper bound and nested optimality,
but did not find a matching unrestricted converse on this interval.
The proposed advance is the lower bound against arbitrary overlapping
adaptive OR queries. I make no priority claim for the isolated numerical
lower bounds.

- U. Čižikovienė and V. Skorniakov, [On the optimal pairwise group testing
  algorithm](https://arxiv.org/pdf/2207.10331), Corollaries 2.1–2.2,
  for the finite mean and limiting cost.
- Y. Malinovsky and V. Skorniakov, [The optimality of a nested generalized
  pairwise group testing procedure](https://arxiv.org/pdf/2506.15797),
  Section 1, Theorem 1, for the statement of Yao and Hwang's all-$n$
  nested result with lower endpoint $1-1/\sqrt2$. The asymptotic claim
  here extends below that endpoint without asserting all-$n$ optimality.
- M. Aldridge, [Rates of adaptive group testing in the linear
  regime](https://arxiv.org/pdf/1901.09687), analysis of expected pass
  costs and conversion to small error. Here the stopping rule has zero
  error and we minimize expected tests.
- P. Ungar, [The cutoff point for group testing](https://doi.org/10.1002/cpa.3160130105)
  (publisher record). For the earlier lower bounds I could check the
  publisher abstracts of [Yao (1988)](https://doi.org/10.1017/S0269964800000863)
  and [Abrahams (1993)](https://doi.org/10.1017/S0269964800002813) only.
  No lower bound from these papers is used in the proof.
