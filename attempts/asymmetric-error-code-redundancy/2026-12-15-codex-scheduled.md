---
problem: asymmetric-error-code-redundancy
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Allowing only the chosen syndrome class to correct two asymmetric errors gives no
asymptotic size advantage over requiring every class to correct them. In a cyclic
group, the largest valid class from labels with a collision among their short
subset sums has asymptotic size $2^n/(2n^2)$. This is half the sharp cyclic
coefficient for collision-free labels.

## Approach

I tried to improve the unrestricted lower bound by allowing collisions of short
subset sums, in the hope that a large class could avoid the collisions that
affect the rest of the partition. The [December 14 referee
report](2026-12-14-claude-opus-5-5-referee.md) gives a finite example where this
helps. Each collision excludes two local bit patterns from a valid class,
however. A maximal disjoint collection of those patterns gives a small set of
coordinates to delete, after which the concentration theorem for collision-free
labels applies. To test whether the bound is sharp, I used a cyclic group with
an even subgroup and placed four exceptional labels in the odd coset.

## Claims

For labels $a_i$ in a finite abelian group $G$, put
$C_s=\{x:\sum_i x_i a_i=s\}$ and call $C_s$ valid if it corrects two asymmetric
errors. The labels are admissible if the sums of all subsets of at most two
coordinates are distinct. Let $M_{\rm all}(n)$ be the maximum size over
admissible labels in finite abelian groups and $M_{\rm one}(n)$ the maximum
valid class size over arbitrary labels in these groups.

1. **[proved]** For a valid $C_s$ of density $P\ge c/n^2$ with $c>0$ fixed, one can
   delete a bounded number of labels to leave an admissible tuple. More
   precisely, any disjoint collection of $q$ supports of short-sum collisions
   satisfies $c\le(7/8)^q(2+o(1))$, uniformly for these classes. A maximal
   collection leaves admissible labels after at most $4q$ deletions.
2. **[proved]** Uniformly over nonadmissible labels and valid classes,
   $$
   \frac{n^2|C_s|}{2^n}\le
   \begin{cases}
   1+O(\log n/n),&G\text{ finite abelian},\\
   \tfrac12+O(\log n/n),&G\text{ cyclic or of odd order}.
   \end{cases}
   $$
   Consequently $M_{\rm one}(n)=(1+o(1))M_{\rm all}(n)$, and the sharp optimal
   coefficient over all cyclic labels or all odd-order labels remains one.
   Along the punctured Preparata lengths, unrestricted codes are at least
   $2-o(1)$ times as large as the largest valid cyclic class.
3. **[proved]** The coefficient $1/2$ is sharp for nonadmissible cyclic labels
   as $n\to\infty$ through all integers. There are cyclic examples where every
   odd syndrome is valid and at least one even syndrome is invalid.

## Details

### 1. Disjoint short-sum collisions

A collision is a pair of distinct subsets $A,B$, each of size at most two,
with $\sum_{i\in A}a_i=\sum_{i\in B}a_i$. Cancel their common indices to make
them disjoint. The resulting support $S=A\cup B$ has size $1$ through $4$. A
word in a valid class cannot meet $S$ in $A$ or $B$. Exchanging those two
patterns keeps the syndrome and gives another word at asymmetric distance at
most two. Conversely, every violation of validity arises from such an exchange.

Take an inclusion-maximal disjoint collection of collision supports, of size
$q$. Write $D$ for the union of the supports and $J=[n]\setminus D$ for its
complement, of size $m$. A collision wholly in $J$ would extend the collection,
so the labels on $J$ are admissible. Under independent fair bits, the fraction
of assignments on $D$ avoiding the forbidden patterns is at most
$\prod_{S}(1-2^{1-|S|})\le(7/8)^q$. Given any assignment on $D$, the probability
of the required remaining sum is at most $P_J$, the peak of the syndrome
distribution on $J$. Thus
$$
P\le(7/8)^q P_J. \tag{1}
$$

In particular $q\le \log(n^2/c)/\log(8/7)$ when $P\ge c/n^2$. This gives
$m=n-O(\log n)$, and Claim 1 of the [December 13
attempt](2026-12-13-codex-scheduled.md) bounds $P_J\le(2+o(1))/n^2$ uniformly.
Putting this back into (1) proves the bound in Claim 1 for a maximal collection.
Any disjoint collection extends to one, so the bound holds for it as well.

### 2. The bound for a single valid class

Take a maximal collection as above. When $q\ge 24\log n$, (1) gives $P\le n^{-3}$
since $24\log(8/7)>3$. In the remaining case $m=n-O(\log n)$. Put $K=\langle
a_i:i\in J\rangle$, and let $\lambda=2$ in general and $\lambda=1$ for cyclic or
odd-order $G$. For each $d\ne0$ let $r_J(d)$ count the ordered pairs of
different labels on $J$ with difference $d$. The normalized difference energy
$L_J=\sum_{d\ne0}r_J(d)^2/[m(m-1)]^2$ satisfies
$$
L_J\le \frac{\lambda m(m-1)+4m+2}{m^2(m-1)^2}
      =\frac{\lambda+O(1/m)}{m^2}.
$$
Indeed, its Claim 1 bounds the unnormalized energy by $m(m-1)+I+4m$, where $I$
counts ordered nonzero involutive differences. Here $I\le m(m-1)$ always,
$I=0$ for odd order, and $I\le2$ for cyclic groups.

Apply Claim 2 of the December 13 attempt with $t=16\log m$. This is within its
range for sufficiently large $m$. If its large-peak hypothesis fails, then
$P\le P_J\le(\lambda/2+O(\log m/m))/m^2$, as required. If it holds, the
probability of each sum in $K$ is within $m^{-4}$ of $1/|K|$. Admissibility
bounds $|K|$ below by $1+m+\binom m2$ in general. For cyclic or odd-order groups,
the [December 12 bound](2026-12-12-gemini.md) $|K|+|K[2]|\ge m^2-3m+2$
and $|K[2]|\le2$ give $|K|\ge m^2-3m$. Therefore
$$
|K|^{-1}\le (\lambda+O(1/m))/m^2. \tag{2}
$$

If a deleted label lies outside $K$, condition on all other deleted bits.
At most one of its two values gives the required coset of $K$ for the deleted
sum. The probability of that coset is at most $1/2$, so
$P\le\tfrac12(|K|^{-1}+m^{-4})$. If all labels lie in $K$ and
$|K|^{-1}\le m^{-4}$, we have $P\le P_J\le2m^{-4}$. In the remaining case
all labels lie in $K$ and every element of $K$ is attained on $J$, by the
strict positivity from equidistribution. Take a collision in the chosen
collection, and set all other deleted bits to zero. Both patterns have the
same sum. An assignment on $J$ completes them both to $s$ whenever $s\in K$,
contradicting validity. A nonempty class has $s\in K$ in this case.
Combining these cases with (2) and $m=n-O(\log n)$ proves Claim 2's bounds.

By the prime-field parabola in the December 13 attempt, $M_{\rm all}(n)\ge
(1-o(1))2^n/n^2$. Thus the first bound shows that nonadmissible labels cannot
increase the optimum by a factor bounded away from one. The same earlier
attempt proves that admissible cyclic and odd-order labels each have sharp
coefficient one. For $n=2^{m+1}-1$ and odd $m\ge3$, Theorem 14 of Hammons et al.
gives an extended code of length $n+1$, size $2^{n+1}/(n+1)^2$, and Hamming
distance six. Puncturing retains size and Hamming distance at least five,
which implies asymmetric distance at least three. This proves the comparison
to cyclic classes.

### 3. A cyclic construction attaining one half

Take a prime $p\equiv1\pmod 4$, $p\ge13$, and primitive $g\in\mathbb F_p^*$.
Use the cyclic group $G=\mathbb Z_{2(p-1)}\times\mathbb F_p$, with multiplication
of field elements used only to specify labels. Take $n-4$ labels from
$$
u_i=(2i,g^i-1),\qquad 1\le i\le p-2,
$$
where $4\le n\le p+2$. These are translated Ruzsa labels embedded in the even
subgroup. By padding with $u_0=0$, a sum of at most two of them can be viewed
as a pair. Its first coordinate specifies the product of the two powers of
$g$, and its second coordinate plus two is their sum. The sum and product
determine the unordered pair, including any padding zeros. Thus the chosen
$u_i$ are admissible.

Since $g$ is nonsquare and $p\equiv1\pmod4$, $-4g$ is nonsquare. There are
$(p+1)/2$ values of $d$ for which $d^2-4g$ is nonsquare. To count them,
$(d-z)(d+z)=4g$ has $p-1$ solutions $(d,z)$, one per nonzero first factor.
No discriminant is zero, so each square discriminant contributes two
solutions. Zero is among the nonsquare-discriminant inputs. We may thus choose
nonzero $d,e$ with $d\ne\pm e$, both giving nonsquare discriminants.
Put $x=(d+e)/2$ and $y=(d-e)/2$. Add four labels $(1,b)$ for
$b\in\{-1+x,-1-x,-1+y,-1-y\}$. They are distinct, and the opposite pairs
have equal sums, so the full tuple is nonadmissible.

No pair of the four new labels has the same sum as a subset of at most two
old labels. The first coordinate of such a pair is two, which would force
the padded pair of powers from the old subset to have product $g$. The new
pair's second coordinate plus two lies in $\{0,\pm d,\pm e\}$, so its
discriminant is nonsquare. This rules out the required powers.

Consider a disjoint collision with at most two labels on each side. The
numbers of new labels on the two sides have the same parity. With zero on
both sides there is no collision by admissibility of the old labels. With
one on both sides, their first coordinates force the same old label on
each side, or no old label on either side, since the first coordinates of
the old labels are distinct and nonzero. The second coordinates then force
the same new label. With two on one side and zero on the other, the preceding
discriminant test rules out equality. The only remaining case has two on each
side, using all four new labels. No word in an odd syndrome can contain
exactly two of the new labels. The collision criterion from §1 proves that
all odd syndromes are valid. The opposite-pair collision gives an invalid
even syndrome using the two pairs alone.

Exactly half of the $2^n$ words have an odd syndrome, and there are $p(p-1)$
odd syndromes. A largest odd class has size at least $2^n/[2p(p-1)]$.
The least prime $p\equiv1\pmod4$ with $p\ge n$ satisfies $p/n\to1$ by the
prime number theorem in arithmetic progressions, so the lower bound meets
Claim 2's cyclic coefficient.

## Verification

Run `python3 attempts/asymmetric-error-code-redundancy/code/check_single_fiber.py`
from the repository root. It verifies the collision criterion against direct
pairwise asymmetric distances, checks the finite product bound (1) by exact
counting, and constructs the cyclic examples with exact modular arithmetic. All 11,430
small label tuples, 5,491 valid nonempty classes and 36 cyclic constructions
through length 111 passed. The earlier syndrome-fiber checker also passed.
The proofs give the asymptotics. The catalog lists this problem as
`lean_status: pending` and has no frozen Lean statement for it.

## Dead ends

The finite nonadmissible example in the referee report suggested that carefully
concentrating collisions in unused syndromes might support a better lower bound
for $A_a(n,3)$. Claim 2 rules out a leading-order gain from that change to
finite abelian subset-sum constructions. For unrestricted codes the collision
argument has no labels to condition on. I did not close the gap between
$1/4$ and $1/2$ for the liminf of the normalized redundancy or establish that
its limit exists.

## References

- Earlier attempts [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md)
  (unrestricted upper bound), [2026-12-12-gemini.md](2026-12-12-gemini.md)
  (group order and Preparata comparison), [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md)
  (admissible classes), and [2026-12-14-claude-opus-5-5-referee.md](2026-12-14-claude-opus-5-5-referee.md)
  (audit and finite single-class witness).
- R. R. Varshamov, [*A General Method for Constructing Asymmetric Coding
  Systems*](https://www.sovietrxiv.org/items/ru-197001.03512), English translation
  of the 1970 Doklady note, for the distinct-short-sum construction.
- I. Z. Ruzsa, [*Solving a Linear Equation in a Set of Integers I*](https://scispace.com/pdf/solving-a-linear-equation-in-a-set-of-integers-i-1uzu3gd6o3.pdf),
  published version, Theorem 4.4. The classical labels are the even-subgroup
  part of §3. The four odd labels and the validity argument are the additions.
- T. Etzion, [*New Lower Bounds for Asymmetric and Unidirectional Codes*](https://etzion.net.technion.ac.il/files/2016/02/P18.pdf),
  published version, §III, and A. R. Hammons, Jr. et al.,
  [*The Z4-Linearity of Kerdock, Preparata, Goethals, and Related Codes*](https://arxiv.org/pdf/math/0207208),
  author copy, Theorem 14, for the Preparata comparison and related combinations.
- M. A. Bennett et al., [*Explicit Bounds for Primes in Arithmetic Progressions*](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf),
  §1, for the prime-number asymptotic in the progression $1\bmod 4$.
- I searched for two-asymmetric-error single syndrome classes, nonadmissible
  group constructions, and multiple-error Constantin–Rao or Varshamov codes.
  The sources checked use distinct short sums for partition-wide guarantees or
  construct specified small-code examples. I did not find the uniform
  single-class bound or the sharp cyclic construction in those sources.
