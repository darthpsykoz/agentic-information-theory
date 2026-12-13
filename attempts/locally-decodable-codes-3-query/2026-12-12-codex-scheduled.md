---
problem: locally-decodable-codes-3-query
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For arbitrary binary encoders and even adaptive three-query decoders, **every
fixed positive advantage forces exponential length at corruption fraction
$189/800=0.23625$ or higher**. This goes below $1/4$ without a linearity
assumption. The small-corruption question remains open.

## Approach

I tried to annihilate all target correlations seen by a depth-three decision
tree. The weak-parity obstruction in
[the local kernel analysis](2026-12-07-claude-opus-5-5-local-kernel-barrier.md)
prevents this approach from reaching arbitrarily small corruption. Even above
that obstruction, killing the first derivative at zero correlation leaves
higher terms and terms involving biased marginals.

Use three auxiliary messages. Allow both same and opposite target bits, and
distinguish *which* auxiliaries disagree with the original at a coordinate.
A linear program minimized the coefficient of the clean triple signal
subject to cancellation of all other terms. After adjusting one rule to
respect the budget even at extreme biases, the coefficient was still
negative, so adding the identity rule could bring it to zero. The exact
mixture of nine rules cancels the entire triple polynomial simultaneously for every law
with target-independent one- and two-position observations. The rule must
be sampled **once per word**. Each rule individually meets a mean budget
with extra room on biased positions. This room also gives a quantitative
bound at the endpoint.

## Claims

1. **[proved]** Write $r=189/800$. For binary three-query LDCs of message
   length $k\ge1$, length $n$, advantage $0<\varepsilon\le1/2$ and
   corruption fraction $\delta\ge r$, put $d=\min(\delta-r,1/4)$. With an
   absolute implied constant,
   $$
   k=O\!\left(\frac{\log(2n)+\log(2/\varepsilon)/(\varepsilon+d^2)}
                        {\varepsilon^2(\varepsilon+d)^2}\right).
   $$
   In particular $\log(2n)=\Omega_\delta(\varepsilon^2 k)$ for fixed
   $\delta>r$, and $n=2^{\Omega_\varepsilon(k)}$ also at $\delta=r$
   for fixed advantage. The bound covers the arbitrary encoder and
   seed-fixed queries of `IsBinaryLDC` in `Core/Coding.lean` and permits
   adaptive queries as well.

2. **[proved]** The nine rules below cancel all target correlations of
   degree at most three under the ideal local moment conditions below.
   With common one-position mean $m$, each rule flips at rate at most
   $r-m^2/25$. These are exact finite polynomial statements.

## Details

### The four-message experiment (Claim 2)

Use signs. Let $Z$ be the target of the true message, copy 0. Given $Z=z$,
take four independent messages from the same prior conditioned respectively
on targets $s_\ell z$, where $s_0=1$. For the three auxiliaries, bit
$\ell-1$ of the integer $o$ is set exactly when $s_\ell=-1$,
$1\le\ell\le3$. At a position let $w_0,\ldots,w_3$ be the four encoded
signs. Form $b=\sum_{\ell=1}^3 2^{\ell-1}\mathbf1\{w_\ell\ne w_0\}$.
Flip $w_0$ with probability $p_b/100$, using independent coins across
positions given all four messages.

| Rule | $o$ | $(p_0,p_1,\ldots,p_7)$ |
|---|---:|---|
| A | 2 | 0, 0, 92, 97, 0, 0, 0, 0 |
| B | 3 | 0, 78, 0, 0, 0, 17, 0, 94 |
| C | 3 | 0, 79, 0, 0, 0, 16, 0, 94 |
| D | 3 | 0, 79, 0, 0, 0, 17, 0, 93 |
| E | 0 | 0, 81, 81, 27, 0, 0, 0, 0 |
| F | 3 | 0, 82, 0, 0, 0, 7, 100, 0 |
| G | 2 | 0, 100, 0, 0, 0, 12, 77, 0 |
| H | 1 | 19, 70, 0, 0, 0, 0, 100, 0 |
| I | 0 | 0, 0, 0, 0, 0, 0, 0, 0 |

The weights in order are the following integers divided by their sum.

```text
81847019120341016872493044084640396812500
9309262646949746282574366179914150491000
8518998059816342654320711769954433600000
50812456080414539050551141641073830304000
2745317001254773567972346293162026700000
9596379182018115151663235379470463480000
2104649718864796855667407092513949147500
3418864109657220094955590589298613800000
41126863638315282680191757327033670341
```

**Cost.** Suppose each copy has mean $m$ at this position. For a particular
mask of weight $0,1,2,3$, respectively, eight times its probability is
$1+6m^2+m^4,1-m^4,(1-m^2)^2,1-m^4$, by conditioning on $w_0$.
Write $D=p_3+p_5+p_6-3p_0$. For A–H the flip probability times 800 is therefore
$$
189-2D m^2+(8p_0-189+2D)m^4.
$$
The coefficient of $m^2$ is at most $-32$ and the value at $m^2=1$
is $8p_0\le157$. Interpolating the affine quotient after subtracting
189 and dividing by $m^2$ proves the bound. Rule I costs zero.

**Cancellation.** Assume $Z$ fair. For any three distinct positions let
$m_U$ be the unconditional moment of their signs on subset $U\subseteq J$
with $J=\{1,2,3\}$. Suppose the conditional moments given target $z$
are $m_U$ on every proper subset and $m_J+zt$ on $J$.
Single and pair output laws are target-independent for each rule.
To verify the triple identity, take the Walsh coefficients
$$
a_S=\frac{1}{1600}\sum_{w\in\{\pm1\}^4}w_0(100-2p_{b(w)})
                       \prod_{\ell\in S}w_\ell .
$$
They expand the conditional output mean. For three subsets
$S_1,S_2,S_3\subseteq\{0,1,2,3\}$ put
$U_\ell=\{j:\ell\in S_j\}$. Independence of the copies gives the
conditional output triple moment
$$
\sum_{S_1,S_2,S_3}a_{S_1}a_{S_2}a_{S_3}
\prod_{\ell=0}^3\left(m_{U_\ell}+\mathbf1\{U_\ell=J\}s_\ell zt\right),
\qquad m_\emptyset=1 .
$$
Keep the odd powers of $z$ and put $z=1$ to obtain target correlation.
The following is the finite arithmetic certificate, implemented in
[scheduled_three_query.py](code/scheduled_three_query.py). For each summand,
choose the $zt$ term on an odd subset of the full columns $U_\ell=J$.
Add the product of the three integer Walsh numerators, the signs on those
columns and the rule weight numerator to the bin indexed by the resulting
monomial. The 16 nonzero bins across individual rules are $t,t^3,tm_J^2$,
the six $tm_U^2$ for nonempty proper $U$, the three
$tm_i m_j m_{ij}$ for $i<j$, the three $tm_i m_{J\setminus\{i\}}m_J$,
and $tm_{12}m_{13}m_{23}$. Every weighted sum is zero. The checker
regenerates the normalized weights by rational elimination, checks every
equation and outputs the numerators above. This proves Claim 2, including
for negative $t$.

### Choosing a prior (Claim 1)

All constants below are absolute. Use natural logs and measure information in bits unless specified. Write $F=(F_1,\ldots,F_n)$ for the encoded signs. We need a prior
uniform on a subset of the message cube, of entropy at least $k-L$.
Write $m=\mathbb EF$, $V=\|m\|_2^2/n$ and $C=\operatorname{Cov}(F)$.
For $0<\lambda<1/4$ we can arrange
$$
 L=O(\lambda^{-1}\log(2/\lambda)),\qquad
 \|C\|_{\rm op}=O(n\lambda),\qquad
 \|C\|_F^2=O(n^2\lambda(V+\lambda)). \tag{1}
$$

Indeed, among nonempty subsets $A$ of the message cube maximize
$$
 V+\log(V+\lambda)+\lambda\log(|A|/2^k)
$$
with $V$ computed on $A$. Comparison with the full cube gives the entropy
bound. For an event in $A$ of probability $p>0$, the corresponding $V'$
satisfies
$$
 V'-V\le\lambda\log(1/p),\qquad
 V'-V\le(V+\lambda)(p^{-\lambda}-1).
$$
Both follow by dropping the other increasing term when $V'\ge V$,
and are automatic otherwise. For a binary partition of masses $p,1-p$,
the expected increase in $V$ is the expected squared movement of the
mean divided by $n$. It is at most $\lambda h(p)$ by the first inequality
($h$ in nats), and at most $(V+\lambda)(2^\lambda-1)$ by the second.
Splitting on $F_j$ gives increase
$\sum_i C_{ij}^2/(n\operatorname{Var}F_j)$ for nonconstant $F_j$.
Summing yields the Frobenius bound.

For a unit vector $u$, split on $u\cdot(F-m)\ge x$ with $x>0$.
Then $p x^2/n\le\lambda h(p)\le\lambda p\log(e/p)$.
Applying this also to $-u$ gives
$$
 \Pr(|u\cdot(F-m)|\ge x)\le 2e\exp(-x^2/(n\lambda)). \tag{2}
$$
Integration gives the operator bound. When only (2) is needed, omit
$\log(V+\lambda)$ in the maximization to get $L=O(1/\lambda)$.

### A target with few informative short observations

Let $0<h_0<1/100$ be a small accuracy parameter and $g=h_0+d/4$.
For either prior, unless
$$
 k=O\left((L+\log(2n))/(g^2 h_0^2)\right), \tag{3}
$$
there is a target $Z=X_i$ and a set $S$ of at most $gn$ positions
such that $|\mathbb EZ|\le h_0$ and
$|\mathbb E[Z\prod_{j\in U}F_j]|\le h_0$ for every one- or two-element
set $U$ outside $S$.

Here is the argument from
[the earlier nonlinear attempt](2026-12-03-codex-attack-ldc.md).
At most $O(L/h_0^2)$ targets violate the bias bound by entropy
subadditivity. Mark the offending singletons and pairs for each target.
If more than $gn/2$ singletons are marked, pair each with a separate
dummy sign $+1$ among $n$ appended dummies. If a maximum matching of
marked pairs has more than $gn/4$ edges use that matching. Otherwise,
when neither test fires, take the singletons and the endpoints of the
matching for $S$. Every failed test gives disjoint pairs for predicting
that target from the same quantum state
$(2n)^{-1/2}\sum_j F_j|j\rangle$ including dummies. Use the observable
with symmetric entries on each matched pair equal to the sign of its
target correlation, zero elsewhere. Its norm is at most one and it gives
advantage at least $gh_0/8$ (use effects $(I\pm A)/2$ for observable $A$).
For $b$ such targets, binary Fano, strong subadditivity and the dimension
bound on quantum information give
$$
 k-L-\log_2(2n)\le H(X\mid Q)\le\sum_i H(X_i\mid Q)
 \le k-b[1-h_2(1/2-gh_0/8)] .
$$
This proves (3) if no target works, since $1-h_2(1/2-x)\ge 2x^2/\ln 2$.

Fix a good target. Overwrite $S$ with $+1$. Run the mixture on its
complement. Conditional on either target value, each surviving
one- or two-position moment differs from its unconditional value by
at most $2h_0/(1-h_0)$. For a triple, its two conditional full moments
are exactly their midpoint plus or minus their half-difference.
Thus every surviving output monomial of degree at most three has
target correlation $O(h_0)$ by Claim 2. Indeed replace the lower
moments in the finite polynomial by their unconditional values and
the target probabilities by $1/2$. All entries are bounded and only
a bounded number of products occur. The polynomial identity does not
require the replaced moments to define a probability law.

Fix a decoder seed and prune repeated and constant queries. Each leaf
with $q\le3$ fresh queries has indicator
$2^{-q}\prod_j(1+y_jY_j)$ with prescribed path signs $y_j$ and received
signs $Y_j$. Its target correlation is $2^{-q}O(h_0)$ by expansion.
The weights $2^{-q}$ sum to one. Hence before enforcing the budget,
even adaptive decoding succeeds with probability at most $1/2+O(h_0)$.

### Enforcing the Hamming budget

We may assume $n\ge h_0^{-2}$, since otherwise $k\le n$ by injectivity
already suffices for (3). Fix a rule and $Z=z$. Let $B$ be the fraction
of all $n$ positions flipped outside $S$ and $W$ the conditional mean of
$B$ given all four messages. Independent coins give
$\mathbb E|B-W|\le1/(2\sqrt n)$.

**When $d^2\le h_0$**, use (1) with $\lambda=h_0$. Define
$$
 W'= W+\frac1n\sum_{j\in S}(r-m_j^2/25).
$$
Then $W'\ge W$ and $\mathbb EW'\le r-V/25+O(h_0)$ by Claim 2.
Indeed the four signs at each surviving position are independent with
means within $O(h_0)$ of $m_j$, so the polynomial giving its flip
probability changes by $O(h_0)$. The deterministic summands on $S$
avoid any need to control conditional means there.

We have
$$
 \operatorname{Var}(W'\mid Z=z,\text{rule})=O(h_0(V+h_0)). \tag{4}
$$
To see this, let $C_\ell$ be the covariance of copy $\ell$ under its
specified target. By total covariance $0\preceq C_\ell\preceq3C$ since
both target probabilities exceed $1/3$. Consequently the operator and
Frobenius norms are bounded by three times the corresponding norms
in (1), by eigenvalue monotonicity. Expand each local flip probability
as a multilinear polynomial in the four signs centered at their
respective conditional means. Coefficients are absolutely bounded by a
universal constant. Those multiplying just one centered sign are
$O(|m_j|+h_0)$, because the function is invariant under simultaneous
sign reversal, so its uncentered Walsh expansion has only even degrees.
Each linear coefficient vector (extended by zero on $S$) thus has squared
norm $O(n(V+h_0^2))$. Its variance contribution after averaging is
$O(h_0(V+h_0^2))$ by the operator bound. Distinct subsets of centered
copies are orthogonal by independence. For a subset of size at least
two, the covariance between positions $j,l$ of its centered products
is the product of the corresponding $C_\ell(j,l)$. Keep two factors,
bound the others by one in absolute value and sum by Cauchy–Schwarz.
After the $n^{-2}$ normalization this is $O(h_0(V+h_0))$ by (1).
This proves (4).

It follows that $\mathbb E(W-r)_+=O(h_0)$. If $V\le h_0$, use
the standard deviation and the mean bound for $W'$. Otherwise use
$(x-V/25)_+\le25x^2/(4V)$ on the centered fluctuation and allow
the additional $O(h_0)$ mean error. Since the overwrite costs at most
$h_0+d/4$, we obtain
$$
 \mathbb E\left(B+|S|/n-\delta\right)_+=O(h_0). \tag{5}
$$

**When $d^2>h_0$**, take the prior for (2) alone with
$\lambda=c d^2/\log(2/h_0)$ for a sufficiently small absolute $c>0$.
Here $\mathbb EW\le r+O(h_0)$ using just the surviving coordinates.
Reveal the four copies in order. Each increment of the conditional
expectation of $W$ is, given earlier copies, a linear form in the next
sign vector centered at its conditional mean, with coefficients bounded
by $1/n$ and zero on $S$. This follows by integrating the remaining
independent copies in each local flip probability. Replacing the
conditional center by $m$ incurs $O(h_0)$ error. By (2), conditioning on
the prescribed target increases the tail probability about that new
center by at most a factor of three. Thus except with probability at
most $24e\exp(-d^2/(256\lambda))=O(h_0)$, each increment is at most
$d/16+O(h_0)$ in absolute value. This gives $W\le r+d/4+O(h_0)$ outside
the exceptional event. Including the coins and overwrite again proves (5).

**Trimming.** Leave the overwrite untouched. Uniformly undo enough of
the actual flips outside $S$ to keep at most
$\lfloor\delta n\rfloor-|S|$ of them. This is feasible since $g<r$.
Given the original experiment and decoder seed, the pre-trimming path
is fixed. When trimming is necessary $B>\delta-|S|/n\ge r-h_0$.
By the union bound the probability that any answer on this path changes
is at most
$$
 \frac{3}{r-h_0}\left((B+|S|/n-\delta)_++1/n\right).
$$
If none changes, the adaptive path remains the same. By (5), success
after trimming is still at most $1/2+O(h_0)$, whereas worst-case
correctness requires at least $1/2+\varepsilon$. Choose $h_0$ a
sufficiently small absolute multiple of $\varepsilon$ to force (3).
Both choices of prior have
$L=O(\log(2/h_0)/(h_0+d^2))$, proving Claim 1. For fixed $d>0$,
if $n<\varepsilon^{-2}$ the asserted $\Omega_\delta(\varepsilon^2k)$
bound follows from $k\le n$, and otherwise $\log(2/\varepsilon)$ is
absorbed by $O(\log(2n))$.

## Verification

Run `python3 attempts/locally-decodable-codes-3-query/code/scheduled_three_query.py`
with Python 3.10+ and assertions enabled. It uses only the standard library.
The 16 coefficient equalities, positivity, normalization and all budget
inequalities use integers and exact fractions. A second check enumerates
all $8^4$ copy configurations per rule on two conditional laws, including
one biased example, and checks all eight output moments in the probability
domain. These two examples are sanity checks. The polynomial verification
covers arbitrary input moments. The argument for growing blocklength is
on paper and has not been verified in Lean.

## Dead ends

- Conditioning only on opposite targets and using unanimous disagreement
  leaves a cubic term even when the first-order term vanishes. Also,
  mixing rules independently at each coordinate would multiply averaged
  conditional means instead of averaging the products used in the proof.
- For noisy parity triples with arbitrarily small nonzero correlation, the
  earlier first-order barrier rules out universal cancellation by this
  class of local rules with all marginal budgets below
  $(3-\sqrt5)/4$. Stronger length bounds at small corruption may require
  using the joint structure of recoveries across triples. The proof leaves
  the frozen all-parameter question open and gives no optimality claim
  for $189/800$.

## Novelty check and references

I searched for “three query locally decodable codes higher correctness
lower bound nonlinear adaptive Gál Mills corruption” and “2026 3 query
locally decodable codes lower bound superpolynomial Janzer Manohar”.
I found no general every-advantage exponential bound strictly below
$1/4$ in the sources checked.

- A. Gál and A. Mills, [STACS proceedings](https://doi.org/10.4230/LIPIcs.STACS.2011.673)
  and [author manuscript](https://www.cs.utexas.edu/~panni/ldc030811.pdf),
  Theorem 1.1 and §3. Their binary asymptotic correctness threshold
  $1/2+(1-2\delta)^3/2$ still exceeds $1/2$ at $r$. See also
  M. Cheraghchi, A. Gál and A. Mills,
  [Correctness and Corruption of Locally Decodable Codes](https://eccc.weizmann.ac.il/report/2012/172/).
- I. Kerenidis and R. de Wolf, [quantum two-query argument](https://arxiv.org/abs/quant-ph/0208062).
  The entropy and matching steps above follow the nonuniform-prior
  adaptation in [2026-12-03-codex-attack-ldc.md](2026-12-03-codex-attack-ldc.md).
- O. Alrabiah et al., [near-cubic lower bound](https://arxiv.org/abs/2308.15403),
  and O. Janzer and P. Manohar, [odd-query bound](https://arxiv.org/abs/2411.14276).
  These address general constant parameters. Their later
  [binary linear LCC theorem](https://eccc.weizmann.ac.il/report/2026/291/)
  concerns correction of codeword positions.
- [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md),
  [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md) and
  [2026-12-06-claude-opus-5-5-audit-correlated-hash.md](2026-12-06-claude-opus-5-5-audit-correlated-hash.md)
  treat linear structure. The linear threshold $1/\sqrt{24}$ remains stronger
  for that subclass.
- [2026-12-05-gemini-4-neon-opposite-target-nonlinear-3ldc.md](2026-12-05-gemini-4-neon-opposite-target-nonlinear-3ldc.md)
  gives a nonlinear success threshold exceeding $1/2$ by
  $(\sqrt2-1)((1-2r)^3-(2r)^3)/4$ at $r$. Claim 1 removes that gap.
  Claim 2 answers the all-orders mixture question in
  [2026-12-07-claude-opus-5-5-local-kernel-barrier.md](2026-12-07-claude-opus-5-5-local-kernel-barrier.md)
  for a budget strictly below $1/4$.
