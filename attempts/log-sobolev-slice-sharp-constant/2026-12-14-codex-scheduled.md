---
problem: log-sobolev-slice-sharp-constant
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I obtain the sharp uniform asymptotic for the **standard** constant in related
question (i). With natural logs and the question's swap rate $1/n^2$,
$$
\rho(n,k)=\frac{k(n-k)}{n^2\log\binom nk}
\left(1+O\left(\sqrt{\frac{\log n}{n}}\right)\right).
$$
A point mass gives the leading term, even at half filling, where
$n\rho\to1/(4\log 2)$. The same point-mass principle holds for any number
of equally frequent colors. For a fixed number of colors at arbitrary
positive limiting proportions I give a finite-dimensional variational formula.

The modified constant has a different extremal mechanism. I could not extend
the [finite result](2026-12-13-codex-scheduled.md) to all sizes. The obstruction
to a sharp induction is given below. No formal resolution is claimed.

## Approach

Use the random reveal from [the modified inequality](2026-12-12-codex-scheduled.md).
The new step is to compare each two-site table with the product of its marginals
**corrected for sampling without replacement**. The relevant error is a
relative entropy for unnormalized measures. It telescopes up to a small
explicit correction, even for laws arbitrarily close to uniform. Square roots
then compare the swap cost with a function of the marginal probabilities.
For two colors, that function has a sharp scalar entropy inequality. The
coefficients along the reveal can be summed exactly by testing a point mass.

## Claims

On words with color counts $\kappa=(k_1,\ldots,k_d)$, $k_a\ge1$, $\sum k_a=n$,
let $\mu$ be uniform, $\nu=f\mu$ a probability law, and put
$$
I_n=\frac1{2n}\sum_{i<j}\mathbb E_\mu
(\sqrt{f(X)}-\sqrt{f(X^{ij})})^2,\qquad
\tau(\kappa)=\sup_{\nu\ne\mu}\frac{D(\nu\Vert\mu)}{I_n}.
$$
This is Salez's rate $1/n$ per transposition. In particular
$\tau(k,n-k)=1/(n\rho(n,k))$. Zeros are allowed by continuity, or one can
mix with an arbitrarily small amount of $\mu$. Write $h$ for binary entropy,
$H$ for entropy of a probability vector and
$$
T(\kappa)=\frac{\log(n!/\prod_a k_a!)}{n^{-1}\sum_{a<b} k_a k_b}.
$$
Every point mass has ratio $T(\kappa)$.

1. **[proved]** For two colors, $1\le k\le n/2$, $p=k/n$, put
   $b_n=\frac2{n-1}\sum_{m=2}^n m/(m-1)^2$. Then
   $$
   0\le \tau(k,n-k)-T(k,n-k)
   \le 2\left(2+\log\frac{2}{p(1-p)}\right)\sqrt{b_n}
       +(2+2\log n)b_n .
   \tag{1}
   $$
   This implies the summary formula. Even the additive error in $\tau$ tends to zero.
2. **[proved]** Uniformly for equal counts $k_a=a_0$, $n=d a_0$, $d\ge2$,
   $$
   \tau(\kappa)=\frac{2\log(n!/(a_0!)^d)}{a_0(d-1)}
         +O\left(\frac{\log^{3/2}(en)}{\sqrt n}\right).
   $$
   In particular random transpositions on $S_n$ have $\tau=2\log n-2+o(1)$.
   Over **all** compositions with at least two colors,
   $$
   \lim_{n\to\infty}\max_{\kappa}\frac{\tau(\kappa)}{\log(n/\min_a k_a)}=4 .
   \tag{2}
   $$
3. **[proved]** Fix $d\ge2$ and let $\kappa/n\to p$ with all $p_a>0$.
   For a random probability vector $Z$ of mean $p$, put
   $$
   F=H(p)-\mathbb E H(Z),\qquad
   W=\tfrac12\left(1-\mathbb E\left[\left(\sum_a\sqrt{Z_a Z'_a}\right)^2\right]\right)
   $$
   with $Z'$ an independent copy. Then $\tau(\kappa)\to C(p)$, where
   $C(p)$ is the supremum of $F/W$ over nonconstant $Z$ taking **at most $d$ values**.
   This last claim does not evaluate the supremum for unequal counts with $d>2$.

## Details

### The entropy error along a reveal

Draw a word from $\nu$ and reveal sites in independent uniformly random order.
At each stage, conditional on the revealed indices and values, let $m$ be the
number of unseen sites, $q$ their vector of remaining color proportions and
$x_i$ the conditional law of unseen site $i$. Ignore absent colors. The
reference conditional law is uniform on the remaining multislice. Let $I_m$
be the energy defined above for the conditional law with $n$ replaced by $m$,
and $Y_m=I_m/m$. Take $Z$ uniform over the list $(x_i)$, with repetitions.
Thus $\mathbb E Z=q$ within this stage. Denote its two functionals by
$F_m,W_m$, using $q$ in place of $p$. Forced stages have all four quantities
zero. By the entropy chain rule,
$$
D(\nu\Vert\mu)=\sum_{m=2}^n\mathbb E F_m .
\tag{3}
$$
Here $F_m$ is exactly the mean divergence of the next site's distribution
from $q$.

For $i\ne j$ let $P_{ij}$ be the conditional joint law in that order. Set
$$
r_{ab}=\frac{m-\mathbf 1_{\{a=b\}}/q_b}{m-1},\qquad
Q_{ij}(a,b)=x_i(a)x_j(b)r_{ab}.
$$
The reference two-site law is $P^0(a,b)=q_aq_b r_{ab}$ and is also the
average of $P_{ij}$ over ordered distinct sites, by the fixed counts.
Write $\langle\cdot\rangle$ for this ordered average. Define
$$
R_m=\left\langle\sum_{a,b}
\left(P_{ij}\log\frac{P_{ij}}{Q_{ij}}-P_{ij}+Q_{ij}\right)(a,b)\right\rangle,
\qquad
B_m=\sum_a\frac{m^{-1}\sum_i(x_i(a)-q_a)^2}{q_a}.
$$
We set $R_m=B_m=0$ on forced stages. A zero numerator contributes zero to the logarithmic term. Whenever $Q_{ij}$
vanishes so does $P_{ij}$, including a diagonal cell for a singleton color.

We have the exact conditional identity
$$
R_m=\mathbb E[F_{m-1}\mid\text{stage }m]-F_m+\frac{B_m}{(m-1)^2}.
\tag{4}
$$
Indeed the mean logarithmic term is the average mutual information of
two distinct sites minus the mutual information under $P^0$, since
$\langle P_{ij}\rangle=P^0$. Revealing $i$ decreases the mean conditional
entropy of a uniformly chosen other site by the former quantity. The mean
reference entropy decreases by the latter because the revealed color has
law $q$ after averaging over $i$. This gives the difference of the two $F$'s.
For the remaining mass term use
$\langle x_i(a)x_j(a)\rangle=q_a^2-\operatorname{Var}_i(x_i(a))/(m-1)$
in the definition of $Q_{ij}$.

The energy is also easy to average. Write $I_n^{ab}$ for the part of $I_n$
from swaps of distinct colors $a,b$ with $a<b$. For any function $g$ of the proportions (with zero counts restored),
$$
\mathbb E[Y_m g(q)]
=\frac{m-1}{m(n-1)}\sum_{a<b} I_n^{ab}\mathbb E g(J_m^{ab}/m),
\tag{5}
$$
where $J_m^{ab}$ includes one each of $a,b$ plus the counts from a uniform
sample of $m-2$ among the other $n-2$ letters. In fact an unordered neighboring
pair of words $u,v$ contributes $(\sqrt{\nu(u)}-\sqrt{\nu(v)})^2/n$ to $I_n$.
Its two swapped sites survive with probability $m(m-1)/(n(n-1))$. When they
survive, the conditional normalizer cancels against the weight of the exposed
assignment, and the denominator for $Y_m$ is $m^2$. This proves (5), also
for laws with zeros by continuity.

### From pair tables to the square-root energy

Projection onto the swapped pair gives
$$
\frac1{m^2}\sum_{i<j}\sum_{a<b}
(\sqrt{P_{ij}(a,b)}-\sqrt{P_{ij}(b,a)})^2\le Y_m.
\tag{6}
$$
This follows by grouping the squared differences over the remaining word
and applying the reverse triangle inequality to the vectors of square roots.
Replacing both labels by indicators of membership in color $a$ gives the
same bound for the resulting binary pair table. Its two off-diagonal
probabilities $u,v$ satisfy $u-v=x_i(a)-x_j(a)$ and $u+v\le1$, so
$(u-v)^2\le2(\sqrt u-\sqrt v)^2$. Summing shows that
$\operatorname{Var}_i(x_i(a))\le 2Y_m$ for every color. Consequently
$$
\sum_{m=2}^n\mathbb E R_m
\le\sum_{m=2}^n\mathbb E\frac{B_m}{(m-1)^2}
\le O\left(\frac{d\log(en)}{n}\right)I_n ,
\tag{7}
$$
using $F_1=0$, $F_n\ge0$, $q_a\ge1/m$ on present colors and (5).
For binary words the two variances coincide and
$1/q_1+1/q_2\le m^2/(m-1)$ on nonforced stages. Hence (7) is at most
$b_n I_n$ in this case.

In (6), replacing $P$ by $Q$ makes the left side exactly $mW_m/(m-1)$.
Indeed for unit vectors $\sqrt{x_i},\sqrt{x_j}$ the sum of squared
two-by-two minors is $1-(\sum_a\sqrt{x_i(a)x_j(a)})^2$, and all
off-diagonal $r_{ab}$ equal $m/(m-1)$. The squared norm of the difference
of the two arrays inside (6), including the $1/m$ scaling, is at most
$$
\frac2{m^2}\sum_{i<j}\sum_{a,b}
(\sqrt{P_{ij}(a,b)}-\sqrt{Q_{ij}(a,b)})^2
\le \frac{m-1}{m}R_m .
$$
Here $t\log t-t+1\ge(\sqrt t-1)^2$ follows by applying
$s\log s-s+1\ge0$ at $s=\sqrt t$. Thus the triangle inequality gives
$$
\sqrt{W_m}\le\sqrt{Y_m}+\sqrt{R_m}.
\tag{8}
$$
The correction to the product law matters. Uncorrected mutual information
would charge a positive error even when the original energy is zero.

### Claim 1. The sharp binary comparison and summation

For a two-color stage write $q$ for the first color proportion and $X$ for
the first component of $Z$. Set $V=q(1-q)$, $u=\mathbb E\sqrt{X(1-X)}$.
Then $W_m=V-u^2$ by expansion and $u^2\le V$ by Cauchy–Schwarz.
The function
$$
G(z)=h\left((1-\sqrt{1-4z^2})/2\right),\qquad 0\le z\le1/2
$$
is convex, while $v\mapsto G(\sqrt v)$ is concave. Indeed for
$t=\sqrt{1-4z^2}$ the second derivative of $G$ is
$4(\operatorname{atanh}t-t)/t^3\ge0$. The derivative of $G(\sqrt v)$
in $v$ is $2\operatorname{atanh}(t)/t$ at $z=\sqrt v$, decreasing by the
power series in $t$. Continuity handles the endpoints. Jensen followed
by the chord from zero to $V$ now gives
$$
\mathbb E h(X)\ge G(u)\ge \frac{u^2}{V} h(q),\qquad
F_m\le g(q)W_m,\qquad g(q)=\frac{h(q)}{q(1-q)} .
\tag{9}
$$
Take $g=0$ on forced stages.

By (5), $\sum_m\mathbb E[g(q)Y_m]$ is proportional to $I_n$ with the
same multiplier for every binary law. For a point mass $Y_m=q(1-q)$ and
$F_m=h(q)$, so (3) identifies the multiplier as **exactly** $T(k,n-k)$.
To handle the cross term in (8), put $J$ equal to the first component of
$J_m^{12}$. Then
$$
\mathbb E\frac mJ\le\frac{m(n-1)}{k(m-1)}\le\frac2p,\qquad
\mathbb E\frac m{m-J}\le\frac2{1-p}.
$$
For the first inequality sum the hypergeometric masses, replacing
$\binom{k-1}{j-1}/j$ with $\binom kj/k$ and using Vandermonde's identity.
The other follows by complementation. For interior $q$,
$g(q)\le 2+\log(1/q+1/(1-q))$, since $-q\log q\le1-q$ and likewise
for $1-q$. The function $(2+\log t)^2$ is concave on $[1,\infty)$,
so Jensen and (5) imply
$$
\sum_m\mathbb E[g(q)^2Y_m]\le
\left(2+\log\frac{2}{p(1-p)}\right)^2 I_n .
$$
Here $\sum_{m=2}^n(m-1)/(m(n-1))\le1$. Also $g(q)\le2+2\log n$ on
all stages. Combining (3), (8) and (9), the term with $Y_m$ alone gives
$T I_n$, the cross term is bounded by Cauchy–Schwarz using the last
display and (7), and the remaining term is at most $(2+2\log n)b_n I_n$.
This proves (1). Finally $T\ge\log(1/p)/(1-p)$ by
$\binom nk\ge(n/k)^k$ and $b_n=O(\log(en)/n)$. Dividing (1) by $T$
and taking reciprocals proves the uniform relative error.

### Claim 2. The color recursion

I use Salez's Proposition 3.2. For clarity the recurrence is
$$
(d-1)\tau(\kappa)\le (d-2)\max_a\tau(\kappa^{\setminus a})
+\max_a 2(1-k_a/n)\tau(k_a,n-k_a)
\tag{10}
$$
with the first term zero for $d=2$. To see this, for each $a$ split entropy
by conditioning on the set of sites of color $a$, and multiply by $1-k_a/n$.
On the complement the factor converts the rate $1/(n-k_a)$ to $1/n$.
Summing counts each swap between different colors $d-2$ times in these
conditional energies. The entropy of each projected law is bounded by
its binary constant times its projected energy. The reverse triangle
inequality on the fibers bounds that energy by the original energy of
swaps involving $a$. Each such edge is charged at its two colors, giving
the second term in (10).

For $j$ colors each of size $a_0$, the point-mass contribution to the
second term of (10) is $2\log\binom{ja_0}{a_0}/a_0$. Sum from $j=2$
to $d$ and divide by $d-1$. The binomial factors telescope to the
multinomial coefficient. The average error from (1) is at most
$$
\frac{C\log^{3/2}(en)}{(d-1)\sqrt{a_0}}\sum_{j=2}^d j^{-1/2}
=O(\log^{3/2}(en)/\sqrt n).
$$
The matching lower bound is the point mass. Stirling gives the stated
$S_n$ expansion at $a_0=1$. For this special case the exact complete-graph
constant in (10) already suffices without Claim 1.

For general counts put $s=\min_a k_a/n$. At each step of (10) with $M$
sites left and a color of proportion $x$, one has $x\ge s$. The binary
point-mass contribution is at most $2h(x)/x\le2h(s)/s$, using the binomial
entropy bound and monotonicity. For $0<s\le1/2$, $h(s)\le2s\log(1/s)$ because
the difference $-s\log s+(1-s)\log(1-s)$ is concave there and zero at
both endpoints. The contribution is thus at most $4\log(1/s)$. Iterating
(10) averages these bounds along a sequence of color removals, always
choosing the maximizing child. The errors are $O(\log^{3/2}(eM)/\sqrt M)$
and their average divided by $\log(1/s)$ tends to zero uniformly. Indeed if $d\to\infty$ the sizes
$M$ are distinct, so only a vanishing fraction can be bounded. If $d$
is bounded and $\min k_a\to\infty$, all sizes tend to infinity. Otherwise
along a subsequence with both $d$ and $\min k_a$ bounded, a bounded error
is negligible compared to $\log(1/s)$. These cases exhaust subsequences.
The two nearly equal colors attain ratio $4-o(1)$ by the point-mass
bound, proving (2).

### Claim 3. Dense multislices with unequal counts

First consider arbitrary finite lists of posterior probability vectors with
arbitrary mixing weights and mean $p$. Keeping the vectors fixed, the weights
form a polytope with at most $d$ independent equality constraints (their sum
is implied by the mean). Each extreme point uses at most $d$ weights, by
linear dependence. Now $F$ is linear and $W$ is concave in the weights,
since it equals half of one minus the squared Frobenius norm of
$\mathbb E[\sqrt Z\,\sqrt Z^{\,\top}]$. Thus $F\le C(p)W$ extends from
extreme points to the entire polytope. Constant laws have $F=W=0$.

The constant is finite. In fact $C(p)\le C_0\log(e/\min p_a)$ for an
absolute $C_0$. The ratio $(t\log t-t+1)/(\sqrt t-1)^2$ extends
continuously at 0 and 1 and is at most $4\log t$ for $t\ge4$.
Apply this at $t=Z_a/p_a$ and sum with weights $p_a$. The resulting mean
squared root distance to $p$ is bounded by the mean squared root distance
to $Z'$ by convexity in the second distribution. The latter distance in expectation is at most $4W$
because $1-z\le1-z^2$ for the affinity $z\in[0,1]$.

Also $C$ is continuous in the interior. Regard the list as the posteriors
of a finite output channel with input law $p$. For mixing weights $w_i$
and vectors $z_i$ use $K(i\mid a)=w_i z_i(a)/p_a$.
Change the input law to $p'$ with ratios $p'_a/p_a\in[l,u]$, $l>0$.
The mutual information $F$ changes by a factor in $[l,u]$ since it is
$\inf_Q\sum_a p_a D(K(\cdot\mid a)\Vert Q)$, by the KL chain rule.
In the squared-minor representation of $W$, the summand for outputs $i,j$
and colors $a,b$, including mixing weights, is multiplied by
$$
\frac{(p'_a/p_a)(p'_b/p_b)}{(w'_i/w_i)(w'_j/w_j)}
$$
by Bayes' rule. Both output ratios lie in $[l,u]$ on the support. This
gives continuity by taking suprema in both directions as $l,u\to1$.

For the upper limit use $F_m\le C(q)W_m$ on the present colors, taking
$C=0$ for a forced stage. By (7), (8), $\sum_m\mathbb E Y_m\le I_n$
and $C(q)=O(\log(en))$, the terms involving $R_m$ in the bound for
(3) total $o(I_n)$ at fixed $d$. In (5) each $J_m^{ab}/m$ has mean
$\kappa/n+O_d(1/m)$ and component variances $O(1/m)$, by sampling without
replacement (the two fixed letters affect the mean by at most $2/m$).
For any fixed neighborhood of $p$, the probability of missing it is
$O(1/m)$ for all large $n$ by Chebyshev. Its contribution in (5) summed
over $m$ is $O(\log^2(en)/n)I_n$. Shrinking the neighborhood and using
continuity proves $\limsup\tau\le C(p)$.

For the reverse inequality fix a nonconstant finite list with mean $p$.
We may assume all entries are positive by replacing each $z_i$ by
$(1-\epsilon)z_i+\epsilon p$ and taking $\epsilon\downarrow0$ at the end.
Divide the sites into groups of sizes $n_i=nw_i+O(1)$ for the positive
weights, and independently draw their colors from the respective $z_i$.
Call this product law $P$ and condition it on the prescribed total counts
to obtain $\nu_n$. To see that this event has probability $\exp(-o(n))$, round the
expected group-by-color counts to integers preserving row sums, then
correct the column discrepancies of size $o(n)$ by transfers within one
positive-weight row. Every cell in that row was of order $n$, so these
transfers are feasible. Each group type still tends to $z_i$, and the
multinomial formula and Stirling give the stated lower bound.

In particular $D(\nu_n\Vert P)=o(n)$. For a random ordered pair of distinct
sites, the mean divergence of its joint law from the corresponding product
is $o(1)$. Indeed group a random permutation into disjoint pairs, discard
a possible leftover and apply the KL chain rule against the product to
bound the sum of the pair divergences by $D(\nu_n\Vert P)$. It follows by
Pinsker and Cauchy–Schwarz that the average pair and single-site total
variation errors vanish. Thus $H(\nu_n)=-\mathbb E_{\nu_n}\log P-o(n)
=n\sum_i w_i H(z_i)+o(n)$ since all log probabilities in the fixed list
are bounded. Subtracting from the log state count gives
$D(\nu_n\Vert\mu)/n\to F$.

Finally (6) is an equality at the initial stage for $\nu_n$. Swapping two
colors changes the product likelihood by a ratio depending only on those
two sites and colors. The two root vectors on the remaining configurations
are therefore proportional. By uniform continuity of the finite pair
cost in (6), its average differs by $o(1)$ from the product-table average
(use the mean total variation bound and split at any fixed tolerance).
The latter tends to $W$ by the squared-minor identity. Thus
$I_n/n\to W>0$, proving the matching lower limit.

## Verification

Run from the repository root with Python 3.9 or newer.

```sh
python3 -B attempts/log-sobolev-slice-sharp-constant/code/slice_20261214_standard.py
```

The [checker](code/slice_20261214_standard.py) passed on 48 binary laws
and 8,776 nonforced conditional slices for $2\le n\le7$, $1\le k\le n/2$.
The square roots of unnormalized weights are all ones, 1000 with a single
1001, pseudorandom integers from 1 to 50 (seed 121419), or 1000 on the
first and last lexicographic states and 1 elsewhere. It enumerates unseen
sets and exposed assignments, checks (4) as a rational constant and
coefficients of prime logs, and checks (5) separately for each remaining
count using rational energies. It checks the variance bound, the benchmark
summation and reciprocal moments for 324 binary slices through $n=36$,
and the binomial telescoping for 400 balanced compositions with
$a_0=1,\ldots,20$ and $d=2,\ldots,21$. For 19 three-color laws it checks (4)
and tests the equality case of (6) by comparing integer inner products squared with products of squared norms.
Use counts $(1,1,1),(2,1,1),(2,2,1),(3,2,1),(2,2,2)$ and every nonempty
proper prefix of the sites. The independent color probabilities before
conditioning on counts are proportional to $(1,4,9)$ on the prefix and
$(9,1,4)$ elsewhere. The checker imports the prime-log utility
from [slice_reveal.py](code/slice_reveal.py).

These finite checks test identities. They do not establish optimality,
the general multislice bounds or the limits. The proofs above are analytic
and await independent review. This problem has `lean_status: pending` and
no frozen statement in `lean/InfoTheory/Problems`. The existing
`BooleanSliceSharpMlsi` paper modules concern the modified inequality.

## Dead ends

- I tried to prove $n\rho_0=2$ at large even half filling by conditioning
  on one random site and using the exact modified constants of the two
  child slices. Even perfect child constants cannot close this induction.
  In the $1/n$ rate scale take a density $1+t(2X_1-1)$. On every nontrivial
  child where site 1 is still unseen, its normalized restriction is a
  one-bit perturbation, so the modified energy divided by conditional
  entropy tends to 2 as $t\to0$. Indeed a single site refreshes at rate 1
  and the quadratic terms are variance and half variance. Such children
  carry positive entropy of order $t^2$. But their proportions are off
  center, so their optimal constants are strictly below 2. Changing a
  marginal $p$ to $p+b$ gives ratio
  $2+(2p-1)b/(3p(1-p))+O_p(b^2)$ by Taylor expansion of the symmetrized
  binary KL divided by forward KL. Choose the sign toward half filling.
  Thus replacing the conditional energies by their sharp general lower
  bounds loses order $t^2$, while the entire parent deficit at 2 is
  $O(t^4)$ by symmetry. The global finite modified constant remains open.
- For the standard constant a single coordinate gives the wrong target.
  At half filling the two-point test gives $n\rho\le1/2$, whereas a point
  gives the strictly smaller limiting $1/(4\log 2)$. Bounding the
  projected energy only by one-site distances also counts both ends
  of a swap. The ordered tables and their mass correction in (4)
  retain the joint cost.
- For unequal counts the maximum over colors in (10) need not telescope
  to the point-mass ratio. Claim 3 leaves a finite-dimensional optimization over
  mixing weights and posterior entries, and does not cover proportions
  tending to zero except in the separate regimes of Claims 1 and 2.

## References

I read [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md),
[2026-12-12-gemini-4-neon-audit-slice-lsi.md](2026-12-12-gemini-4-neon-audit-slice-lsi.md)
and [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md).
The first gives the reveal and energy averaging for the modified constant,
the second includes small standard-constant computations, and the third
analyzes the modified finite and local problem. I searched for sharp
asymptotic log-Sobolev constants of the Bernoulli–Laplace model, Johnson
graphs, multislices, random transpositions, and the Bristiel–Caputo entropy
constant. I found no matching standard binary bound or dense variational
formula in the sources checked.

- J. Salez, [A sharp log-Sobolev inequality for the multislice](https://ahl.centre-mersenne.org/item/10.5802/ahl.99.pdf),
  Ann. Henri Lebesgue 4 (2021), Remark 1.2, Theorems 1.4, 1.6 and 2.1,
  Remark 2.2 and Proposition 3.2. In this scaling the Lee–Yau upper bound
  for $\tau$ quoted there tends to 4 at half filling. Claim 1 gives
  $4\log 2$. The published multislice bound has prefactor $4/\log 2$,
  with 4 necessary asymptotically. Claim 2 closes that asymptotic gap.
  The recursion and the consequent possibility of deriving the permutation
  asymptotic from the exact complete-graph formula are prior tools.
- A. Bristiel and P. Caputo, [Entropy inequalities for random walks and permutations](https://doi.org/10.1214/22-AIHP1267),
  Ann. Inst. Henri Poincaré Probab. Statist. 60 (2024).
  I used the [author preprint](https://arxiv.org/pdf/2109.06009),
  (1.4), Theorems 1.9 and 1.12 and Remark 1.13. Their exact result uses
  two-site conditional **entropy** in the numerator. In the binary case
  its comparison with variance of the square root gives
  $T\le\tau\le T/\log 2$. At unit swap rate their pair resampling has
  half the swap rate, and the two-point entropy is at most twice the
  root variance. Claim 1 replaces $1/\log 2$ by $1+O(\sqrt{\log n/n})$
  for the standard inequality. The earlier exact entropy result already
  captures the point-mass test.
