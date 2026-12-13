---
problem: adaptive-group-testing-linear-regime
date: 2026-12-13
attempter: codex-scheduled
model: GPT-6
type: partial-result
status: unverified
---

## Summary

For i.i.d. Bernoulli defectives under zero-error adaptive OR testing, the
pairwise procedure attains the unrestricted asymptotic optimum for
$0.2645\le p\le 0.28$. This extends the interval from the preceding
attempt, whose lower endpoint was $0.28$. The converse bounds every
finite decision tree, including trees with overlapping pools.

## Approach

I tried to extend the preceding singleton and pair potential to the
remaining candidate interval for pairwise optimality. A fresh triple can
exhaust the budget for discarding its singleton marks. I instead mark the
triple on a positive answer and account for later tests that cut through it.
For the smallest cuts, conditioning on every other item reduces the
calculation to upward-closed supports on at most four items. A common
tangent to the entropy deficit allows the resulting bounds to be averaged
over those supports. [Preceding scheduled attempt](2026-12-12-codex-scheduled.md)

## Claims

1. **[proved]** Write $q=1-p$ and $c=(2-q^2)/(1+q)$. For every
   $p\in[0.2645,0.28]$ and $n\ge1$, $nc\le T_n^*(p)\le nc+1-c$.
   In particular $c^*(p)=c$. The proof uses outward integer interval
   arithmetic for the scalar inequalities.

## Details

### Test budget

Fix an adaptive decision tree with determined queries removed. It
suffices to consider deterministic trees by conditioning on the coins.
All $2^n$ inputs have positive probability, so a zero-error randomized
procedure almost surely gives a valid deterministic tree. Remove all
coordinates that have appeared in a negative test. The remaining
posterior is product Bernoulli restricted to the conjunction of
positive OR constraints, an upward-closed support. After fixing any
other coordinates, a remaining single coordinate can be one whenever
it can be zero. Its zero probability is at most $q$. By iteration,
the probability $y$ of a negative answer on $k$ remaining items is at most $q^k$.

A collection of marks consists of disjoint blocks of sizes one, two or
three. A pair or triple must have known positive OR. Its reference
support consists of its nonzero words. A singleton's reference support
is $\{0,1\}$. A block of size $s$ has value $b_s-m_s e$, where $e$ is the
posterior probability, over the entire complement of the block, that
the conditional support on the block is a proper subset of its reference
support. Let $V$ be the maximum total value over all eligible disjoint
collections. All marks in a maximizing collection may be taken to have
positive value. A mark disjoint from the test has the same expected value
after it. Its complement already determines the answer and any coordinates
removed from the complement have known values.

Set $g(y)=1-h_2(y)$, $u=q/(1+q)$ and $R_k(y)=g(y)+kty$.
The parameters use exact terminating decimals. Set
$B=c-h_2(p)+tq$ and $D=g(u)+tu+(1-u)B$.

| Range of $p$ | $t$ | $M$ | $N$ | $C$ | $O$ |
|---|---|---|---|---|---|
| $[.2645,.266]$ | $.02975$ | $.37259$ | $.23685+.65(p-.2645)$ | $.03637$ | $.19573$ |
| $[.266,.28]$ | $.03036$ | $.37108$ | $.23698+.65(p-.265)$ | $.03667$ | $.20895$ |
Use $(B,M),(D,N),(C,O)$ for $(b_s,m_s)$ at sizes $1,2,3$.
Let $H$ be the posterior entropy in bits and $Z$ the number of zeros among
remaining items. The potential is $H-t\mathbb E Z+V$. Its root value is
$nc$, since every singleton has value $B>0$ and no larger mark is eligible.
At a leaf every remaining coordinate is a forced one. Otherwise turning a
remaining zero to one would preserve the entire transcript, contradicting
zero error. The leaf potential is zero. A test reduces entropy in expectation
by $h_2(y)$ and the expected zero count by $ky$. It therefore suffices to show
$$
V-\mathbb E V_{\mathrm{next}}\le R_k(y). \tag{1}
$$
Any proposed successor collection gives a lower bound on $V_{\mathrm{next}}$.

### Tests on singletons and pairs

Here $g'(y)=\log_2(y/(1-y))$. The four cases below use the
singleton and pair inequalities of the preceding scheduled attempt
with the new parameters. The checker verifies the listed scalar conditions.

For a test of one marked singleton, $y=q(1-e)$. Drop the mark.
The tangent at $r=.57$ bounds $R_1(y)-(B-Me)$ below by its tangent
value at $y=q$ if $M\ge q(g'(r)+t)$. That value is
$g(r)+g'(r)(q-r)+tq-B$, which is positive.

For a test of one endpoint of a marked pair, mark the other endpoint
as a singleton on a positive answer. Given the complement of the pair,
a proper support forces the first endpoint, the second, or both.
Write $a,b,d$ for the posterior probabilities of these three cases.
Then $e=a+b+d$, $y=u(1-e)+qb$, and the expected new value is
$(1-y)B-M(pb+d)$. With the tangent at $u$, the surplus in (1) is at
least $Ne-M(pb+d)-L(y-u)$, where $L=B-t-g'(u)$. This is nonnegative
since $L>0$, $N\ge(q-u)L+pM$, and $N+uL\ge M$.

For a two-item test meeting only singleton marks, propose a pair on a
positive answer. Given the complement, the two-item support is full,
consists of the three nonzero words, or forces one or both items.
The latter two types have probabilities $s,f$, so $y=q^2(1-s-f)$.
The new expected pair value is $(1-y)D-Nf$. If both items were marked,
their old penalties sum to at least $M(2us+f)$. The identity
$R_2(q^2)+(1-q^2)D=2B$ follows from $(1+q)c=2-q^2$ and the entropy chain
rule $2h_2(p)=h_2(q^2)+(1-q^2)h_2(u)+p h_2(p)$. The three terms on the
right are the entropies of the pool answer, of the first item on a positive
pool answer, and of the second item when the first is positive.
Using the tangent at $q^2$ gives surplus at least
$s(A+2uM)+f(A+M-N)$, where $A=q^2(D-2t-g'(q^2))$. Both coefficients are positive.

With just one singleton marked, the prospective pair can be dropped if
its value is negative. Using $f\le 1-y/q^2$, it suffices that
$$
R_2(y)+\max\{0,(1-y)D-N(1-y/q^2)\}\ge B.
$$
The affine branches meet at $x=q^2(N-D)/(N-Dq^2)$, since $N>D>0$.
Replacing $g$ by its tangent at $x$ gives a nonpositive slope to the
left, a nonnegative slope to the right, and a value at least $B$ at $x$.

### Creating and cutting triples

If a three-item pool touches only singleton marks, put a triple mark on
a positive answer. Holding the complement fixed, a possible all-zero pool
word means the support is full and its zero probability is $q^3$. The
new expected value is therefore at least $C(1-y)-O(1-y/q^3)$. The old
marks were worth at most $3B$. Using the tangent to $g$ at $q^3$ gives
an affine lower bound on the surplus. Its minimum is at $q^3$ by the
first inequality below and its value is nonnegative by the second.
$$
g'(q^3)+3t-C+O/q^3\le0,\qquad R_3(q^3)+(1-q^3)C\ge3B.
$$

Use the replacements below when testing part of a marked triple $abc$
with no other nonsingleton mark touched and with one of the pools below.
The fourth coordinate is $d$ when present. Drop the touched marks before the replacements.

| Pool | Mark on a negative answer | Mark on a positive answer |
|---|---|---|
| $a$ | $bc$ | none |
| $ab$ | none | none |
| $ad$, with $d$ marked | $bc$ | none |
| $ad$, with $d$ unmarked | $bc$ | $ad$ |

To check this table, fix everything outside the union of the pool and
the triple. The local support $E$ is an upward-closed subset of the
local words with $abc\ne000$. Write $W(E)$ for the product weight of
$E$ on the local coordinates and $E_0$ for its negative branch. For any
support $F$ and specified mark $J$, the unnormalized mark value is
$$
b_{|J|}W(F)-m_{|J|}\sum_{x\in F}\Pr(x)\,
 \mathbf 1\{\text{the fibre of }x\text{ on }J
                   \text{ is proper in the reference support}\}.
$$
This formula still applies when $F$ fixes tested coordinates to zero.
All new marks avoid removed coordinates, so those fixed zeros are part
of their complements. For each row choose a single tangent point $r$,
regardless of the exterior values. The check subtracts the old
unnormalized values, adds the new ones on both branches, and adds
$$
[g(r)-r g'(r)]W(E)+[g'(r)+kt]W(E_0).
$$
This is nonnegative for each $E$. Dividing by $W(E)>0$ and averaging
over exterior values gives the tangent inequality for the actual posterior.
Indeed, the affine term averages to $g(r)+g'(r)(y-r)+kty$. Convexity
then gives (1). The enumeration includes local supports on which one
answer is deterministic.

### All other tests

For $k\in\{2,3,4\}$, discard touched marks in the cases still to check.
If no mark is touched, (1) follows from $g,t\ge0$. The checker enumerates
the multiset of marked block sizes $s$ and intersection sizes $j$, with
$\sum j\le k$. An informative query cannot contain an entire marked pair
or triple. There are four possible types $(1,1),(2,1),(3,1),(3,2)$.

The basic bound uses $y\le q^k$. If $R_k$ is decreasing up to $q^k$,
then $R_k(q^k)$ can pay the base values of the touched marks. Another
bound uses a touched nonsingleton mark of type $(s,j)$. On full reference
support its $j$ queried coordinates are jointly zero with probability
$\alpha=(q^j-q^s)/(1-q^s)$. On proper support that probability is at most
$q^j$. The probability that the remaining queried coordinates are all zero,
conditional on those $j$ zeros, is at most $q^{k-j}$. Thus
$$
y\le w_0+w_1e,\qquad
w_0=q^{k-j}\alpha,\qquad w_1=q^{k-j}(q^j-\alpha).
$$
If $g'(w_0)+kt\le0$, use the tangent at $w_0$ and the old penalty $m_s e$.
Since $e\le b_s/m_s$, the surplus is at least
$$
R_k(w_0)-\sum_{\text{touched }J'} b_{|J'|}
-\max\{0,-(g'(w_0)+kt)w_1-m_s\}\,b_s/m_s.
$$

When a two-item test hits one endpoint in each of two marked triples,
take $\alpha=(q-q^3)/(1-q^3)$. Write $A_i$ for the event that the
queried endpoint of triple $i$ is zero, and $e_i$ for its proper-support
probability. Conditioning on the complement of triple 1 gives
$$
y=\Pr(A_1\cap A_2)\le\alpha\Pr(A_2)+(q-\alpha)e_1
   \le \alpha^2+(q-\alpha)(e_1+\alpha e_2).
$$
Averaging with the bound in the reverse order gives
$y\le\alpha^2+w(e_1+e_2)$, with $w=(q-\alpha)(1+\alpha)/2$. At the
tangent point $w_0=\alpha^2$, the surplus is at least
$$
R_2(w_0)-2C-2\max\{0,-(g'(w_0)+2t)w-O\}\,C/O
$$
when $g'(w_0)+2t\le0$. The certificate finds a sufficient bound for
each discard pattern throughout the parameter interval.

For $5\le k\le10$, the checker verifies $g'(q^k)+kt<0$ and
$R_k(q^k)\ge kb_s$ at every size $s$. For $k\ge11$, retain touched marks
on a positive answer and discard them on a negative one. A touched
mark loses at most $b_s y$ from its base. Its proper-support penalty can
increase only when every queried item outside the block is zero, an
event of probability at most $q^{k-j}$. Since $Q=.7355\ge q$ and at most
$k$ marks are touched, total loss is bounded by
$$
k\left[\max_s b_s\,Q^k+\max\{M,N,O/q\}\,Q^{k-1}\right].
$$
Both terms decrease with $k\ge11$. The checker bounds the sum at $k=11$
by $g(Q^{11})$, which is at most $g(y)$ for these tests.

Summing (1) over the tree gives the lower bound. For the upper bound,
the pairwise procedure has mean $F_n=2-q^2+pF_{n-1}+qF_{n-2}$ for
$n\ge2$, with $F_0=0,F_1=1$. Testing a pair and, if needed, its first
item resolves two items with probability $q$ and one with probability
$p$. The untested item in the latter case has the original prior.
Thus $F_n-nc$ is a convex combination of the two previous errors
and lies in $[0,1-c]$. Taking $n$ to infinity proves the claim.

## Verification

Run from the repository root.

~~~sh
python3 attempts/adaptive-group-testing-linear-regime/code/verify_triple_converse.py
~~~

The checker reuses the preceding attempt's integer intervals at scale
$10^{14}$. Its logarithm uses the odd series for $2\operatorname{atanh}(z)$
through degree 29 on $[1,2]$, where $0\le z\le1/3$. The omitted tail is less
than $10^{-14}$. Arithmetic endpoints round outwards and the closed
subdivision boxes share their midpoints. The four triple cases gave 13,
11, 65 and 58 distinct coefficient rows. The complete checker passed on
406 boxes in the lower range and 900 in the upper range. The search for
parameters used floating-point optimization. The result uses only the certified inequalities
and the arbitrary-tree argument. The problem's Lean status is pending
and independent review remains open.

## Dead ends

For pairwise optimality at $p=.25$, the non-nested upper bound already gives
a strict counterexample. I also tried lowering the converse target at that
point. In the tested parameter sets the triple bonus needed at a fresh
three-item query was too high for the budget to replace it in a mixed
two-item query. The search yielded no improved converse at $p=.25$.
The exact optimum below the new window and the strict entropy-gap question
at smaller $p$ remain open. [Non-nested construction](2026-12-12-claude-opus-5-5-nonnested-beats-pairwise.md)

## References and novelty check

- Consulted the earlier proofs and computational results. The extension
  here lowers the preceding unrestricted asymptotic endpoint from $0.28$
  to $0.2645$. [Scheduled proof](2026-12-12-codex-scheduled.md)
  [Non-nested construction](2026-12-12-claude-opus-5-5-nonnested-beats-pairwise.md)
  [Surgery and entropy bounds](2026-12-12-gemini.md)
- Čižikovienė and Skorniakov give the pairwise expected cost and discuss
  the Yao–Hwang unrestricted optimality conjecture in Section 3. I read
  Corollaries 2.1–2.2 and Section 3 in the author version and checked the
  2024 journal record. [Author version](https://arxiv.org/pdf/2207.10331)
  [Journal record](https://doi.org/10.1214/24-BJPS603)
- Malinovsky and Skorniakov, Section 1.2, restate the Yao–Hwang finite-$n$
  nested result, whose lower endpoint is $1-1/\sqrt2$. Aldridge analyzes
  achievable linear-regime rates and describes the expected-cost cutoff.
  [Malinovsky and Skorniakov](https://arxiv.org/html/2506.15797v1)
  [Aldridge's accepted version](https://eprints.whiterose.ac.uk/220827/1/1901.09687v2.pdf)
- Searches for unrestricted binomial group-testing bounds, non-nested
  pairwise optimality, and strict improvements on the entropy bound
  found earlier Huffman-based lower bounds and nested optimality analyses.
  I read the publisher abstract for Abrahams's 1993 result. No matching
  unrestricted converse on the new interval turned up in these sources.
  [Abrahams](https://doi.org/10.1017/S0269964800002813)
