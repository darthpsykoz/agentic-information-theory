---
problem: secret-sharing-optimal-info-ratio
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For arbitrary changing conditioning sets, I obtain a ceiling of
$3^k n+(3^k-1)(n-1)/2$ on maximum-share lower bounds from $k$ successive
tuple copies and Shannon inequalities. The same construction, scaled by
$\binom r{\lfloor r/2\rfloor}$, also survives all $r$-variable information
inequalities applied anywhere in the extended system. Superlinear growth
for actual perfect schemes remains open.

## Approach

The frozen proposition quantifies over every real $C$ and asks for some
$n>0$ and access structure with $\sigma>Cn$, with $\sigma$ the infimum
over finite perfect schemes of positive secret entropy. I tried to force
this by conditioning copies on different coalitions and testing the
resulting auxiliaries with non-Shannon inequalities. A recent preprint
by Peng and Wu [1] handles changing spines (conditioning sets) with
Shannon inequalities and separately handles bounded arity at the root.

I keep their signed access predicates and dealer classes. Instead of
charging uniform curvature on every edge of the enlarged graph, I give
each predicate its own independent coordinates. When a pair splits at a
spine, some coordinates can serve both copies. This removes the extra
factor $2^k$ in the order of their depth bound. A dual construction
handles positive signed predicates in the grouped tests.

## Claims

1. **[proved]** Fix page counts $m_1,\ldots,m_k\ge2$ and put
   $D=\prod_j(2m_j-1)$ and $S=nD+(n-1)(D-1)/2$. Every access structure has
   one normalized perfect-access polymatroid with all shares $S$ extending
   through every such history of conditionally independent pages, with
   arbitrary spines in the current ground set. Thus even intersecting all
   these projections gives ceilings $S,nS$ for maximum and total shares.
   For binary copies, $D=3^k$, improving [1, Thm. 1.5]'s
   $2^{k-1}(5\cdot3^{k-1}+1)n$ for $k\ge2$.
2. **[proved]** With share values $bS$, $b=\binom r{\lfloor r/2\rfloor}$,
   $r\ge1$, every restriction to unions of any $r$ groups of old and new
   variables at any stage is exactly linearly representable over every
   field. Consequently, even with all grouped information inequalities
   of this arity on the auxiliaries, certifying $n^{1+\epsilon}$ by binary
   copies requires $k\log_2 3+r\ge\epsilon\log_2 n-\log_2(3/2)$.
   Here tests are homogeneous inequalities on arbitrary overlapping tuples.
   Linear rank tests also pass, though such tests in general apply only
   to linear schemes.

## Details

**1. Construction.** Let $w$ indicate qualification on $P$, $|P|=n$,
and $d$ denote the dealer. A coordinate on a nonempty support $E$ has
rank $[X\cap E\ne\varnothing]$ on $X$. At each stage write the profile as
$$
 H=B+F+\sum_c q_c.
$$
Here $B$ is a sum of coordinates on participant occurrences. Initially
$F=-w$ and there is one leaf (a copy of $P,d$). Each leaf has a designated
negative term in $F$. The leaves are partitioned into classes, initially
one. The flag $q_c(X)$ is one if a dealer of that class is present or a
leaf in it sees a qualifying participant set. Thus initially the correction
to $B$ is $[d\in X](1-w(X\cap P))$, exactly the access equations.

For a step with $m$ pages and spine $Z$, glue $m$ copies of the old
ground set along $Z$. Write $X_i$ for the old labels seen on page $i$
and $T=X\cap Z$. As in [1, §6], use
$$
 F'(X)=\sum_i F(X_i)-(m-1)F(T).
$$
Keep terms separately, including repetitions. Each old signed predicate
on $U$ gives $m$ page terms and $m-1$ opposite-sign terms restricted to
$U\cap Z$. Only the page copies of designated terms are designated.
Merge all page images of class $c$ if $q_c(Z)=1$, otherwise keep them
separate. A shared dealer necessarily triggers merging. On a single
page the other projections equal $T$, so $F$ and the flag sum restrict
correctly. On the full union a class contributes $m-(m-1)q_c(Z)$.

**Coordinate allocation.** Let $a$ be the product of the remaining
$2m_j-1$ factors, initially $D$, and $l_a=(a-1)/2$. For each signed
predicate on $U$, with $t=|U|$, reserve

- $a$ singleton coordinates per member and $a$ coordinates per distinct
  unordered pair in $U$,
- $l_a$ additional singleton coordinates at each endpoint of each pair.

Use exactly this at the root, giving singleton rank $S$. Extra coordinates
later are allowed. For a step write $a=(2m-1)e$, so
$l_a-l_e=(m-1)e$. A coordinate ordinarily lifts to one coordinate on
the union of its page images if it touches $Z$, and to independent page
copies otherwise. This preserves page restrictions and gives the full
rank identity $B'(V')=mB(V)-(m-1)B(Z)$ for old and new ground sets $V,V'$.

The ordinary lift suffices for the first singleton allocation and for
pairs wholly inside or outside $Z$, including their additional singletons.
Inside there are $2m-1$ successor terms and $l_a\ge(2m-1)l_e$.
Outside there are just $m$ separate page demands. For a pair $p\in Z$,
$q\notin Z$, replace its $a$ pair coordinates and the $l_a$ extra
singletons at $p$ by

- $e$ coordinates on each $\{p,q_i\}$,
- $a-e=2(m-1)e$ coordinates on $\{p,q_1,\ldots,q_m\}$,
- $l_e$ singletons at $p$.

Lift $q$'s extra singletons ordinarily. On page $i$ this gives $a$
pair coordinates and $(m-1)e+l_e=l_a$ singletons at $p$, since
the other pages' pairs restrict to singletons. The replacement rank is
$me+2(m-1)e+l_e=a+l_a$, exactly the old rank on the spine and on the
full pair block excluding $q$'s singletons. Each page has its
required $e$ pairs and $l_e$ extra singletons per endpoint. Lift all
unused coordinates ordinarily in subsequent steps.

Thus $H$ restricts correctly and $H'(V')=mH(V)-(m-1)H(Z)$, the complete
conditional independence identity. Indeed, conditioned on $Z$, the
joint rank is the sum of the page ranks. The chain rule then forces
every page to have zero conditional mutual information with the preceding
pages, and likewise for subtuples by submodularity.

To check the polymatroid axioms,
each signed term has at least one copy of
$g_U(A)=t|A|-\binom{|A|}{2}$ on $A=X\cap U$ from its singleton and pair
coordinates. Its unit minimum marginal pays for any decrease of the
term. Its submodularity defect on two sets is the product of the sizes
of the two opposite differences inside $U$. This pays for any negative
defect of the signed Boolean predicate, since nested inputs have zero
defect and otherwise the loss is at most one. A flag can have negative
defect only when both sets miss it and the union triggers it. Some leaf
then wins only on the union, so its designated negative term has defect
$+1$ and pays for that class. Flags are monotone and all terms vanish
at the empty set. This proves Claim 1. Subtuple copies follow by keeping
the full pages and exposing only the requested variables.

**2. Grouped tests.** Multiply only $B$ by $b$, leaving the access
corrections unchanged. Fix $r$ groups and test all their unions. Each
predicate $v$ on $U$ has $b g_U$ available. If $v$ is identically zero
use ordinary coordinates. Otherwise $v(\varnothing)=0,v(U)=1$.

On any family of tested subsets of $U$ with at most $b$ maximal losing
members (adjoin the empty set), realize $b g_U$ with a marked line
contained in a tested span exactly when $v=1$. Indeed for each maximal
loser $L$ use one copy of $g_U$ marked for hitting $U\setminus L$
by [1, Lemma 3.1]. Sum the mark vectors in direct sum. The line is
available exactly when every complement is hit. For unions of $r$
groups, and also for their complements in $U$, the bound follows by
Sperner's theorem on the indexing subsets (choose one representative
per distinct maximal loser, which are incomparable). For complements,
adjoining the empty set adds a maximal loser only if there were none.

For an undesignated negative term, quotient by the line, giving
$b g_U-v$ on tested sets. For a **positive** term apply this quotient
to $v^*(A)=1-v(U\setminus A)$ on the complementary tests. Call the
resulting rank $f$. It has $f(U)=b g_U(U)-1$. Write its representation
as columns in blocks of $bt$ per member, padding with zeros. A matrix
whose rows form a basis of the kernel has block rank
$$
 bt|A|-f(U)+f(U\setminus A)=b g_U(A)-b|A|+v(A)
$$
on tested $A$, by subtracting the kernel dimension supported outside
$A$. Add $b$ singleton coordinates per member.

Finally use the marked arrangements for the designated leaves in each
class, identifying their marked lines to one line by quotienting the
direct sum by differences of mark vectors. Assign every dealer in that
class this line. If $s$ leaf spans contain their marks, their sum loses
$\max(0,s-1)$ dimensions, since the relations are precisely zero-sum
combinations on those $s$ marks. The common line is present exactly
when $s>0$ before adding dealers. Hence the net correction is
$-s+q_c$, as required. Unused coordinates are independent summands.
At a label occurring in several summands take the sum of its assigned
spaces. Taking spans for the groups proves the assertion, and over the
binary field uniform random inputs give the exact entropies in bits.
The necessary tradeoff follows from $bS\le 2^r(3/2)3^k n$.

## Verification

I checked the split pair on page subsets containing neither endpoint,
either alone, and both, and checked the rank identity separately at the
full union. Empty or full spines, repeated terms, $n=1$, and predicates
that vanish after restriction are allowed. At $k=2$ binary steps the
ceiling is $13n-4$ versus $32n$ in [1]. The group realizations may vary
with the test, while the entire extended profile is fixed for a history.
No computation or formal verification is assumed.

## Dead ends

I tried to get unbounded growth by making later spines cross earlier
copies and then testing their joint ranks. The construction blocks this
at fixed depth and arity even if arbitrarily many histories share the
root. It does not identify auxiliaries across different histories.
Using one coordinate on all copies of a split pair preserves ranks but
leaves no separate pair for the next signed predicates. The additional
singletons pay for this separation. The resulting budget still grows
exponentially with depth, and local representations need not agree
globally. Neither a universal linear scheme nor the frozen superlinear
lower bound follows.

## References

- [1] Q. Peng and P. Wu, [Linear Proof Ceilings for Bounded-Arity and
  Fixed-Depth Copy-Lemma Relaxations in Secret Sharing](https://hexagonmath.org/pdf/2612.00562v1),
  preprint v1, December 2026. Checked Thms. 1.1, 1.4–1.5, the marked
  construction in §3, and the books and recursive construction in §§5–6.
  Their separate results do not give the joint extension in Claim 2.
- C. Williamson, [Secret Sharing at the Shannon Ceiling](https://arxiv.org/html/2608.17047v1),
  abstract and introduction on the linear lower bound. S. Khazaei,
  [Reverse Substitution in Secret Sharing](https://eprint.iacr.asia/2026/2652),
  abstract on the recursive threshold and Shannon obstruction.
- Web searches included “secret sharing optimal information ratio linear
  lower bound 2026 superlinear Williamson matching selectors”, “secret
  sharing copy lemma bounded-arity linear rank inequalities jointly tower”
  and “changing-spine linear ceiling 3^k”. I found no matching depth
  improvement or joint result in those searches. No priority claim.
- I read all prior attempts. The two December 3 entries treat grouped
  tests on the original variables and their use in recursive substitution.
  `2026-12-02-codex-open-quantum.md`,
  `2026-12-03-codex-attack-secret-sharing.md`,
  `2026-12-03-codex-wave-secret-sharing.md`,
  `2026-12-05-gemini-4-neon-single-helper-total-share-bound.md`,
  `2026-12-06-claude-opus-5-5-independent-gamma-k-check.md`,
  `2026-12-07-claude-opus-5-5-gamma3-linear-lp.md`,
  `2026-12-07-codex-scheduled.md`.
