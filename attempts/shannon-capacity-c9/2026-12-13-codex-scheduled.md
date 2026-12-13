---
problem: shannon-capacity-c9
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

There are exactly 5,832 independent sets of size 80 and 285,768 of size 79 in
the third strong power of the 9-cycle. The classification yields a local
optimality result in every dimension divisible by three. Changing a product
of maximum cube codes while deleting at most 17 of its words strictly
decreases its size. Both results use exact, reproducible enumeration.

## Approach

I tried to turn finite-block information into a strict upper bound on
$\Theta(C_9)$. The Fourier and slicing obstructions below led me to test
whether small exchanges around the cube product could improve the current
capacity lower bound. I extended the slice search in
`2026-12-12-codex-new-r1-g.md` to record the number of outsiders a
79- or 80-word code can have. A separate calculation controls the union of
the neighborhoods of words outside the reference code in two blocks.

## Claims

1. **[proved]** Every 80-word independent set in $C_9^{\boxtimes 3}$
   is obtained by deleting one point from a unique maximum plane. Every
   79-word independent set has a unique maximum plane $B$ containing at
   least 77 of its points. Relative to $B$, the options are deleting two
   plane points, inserting one outsider and deleting its three neighbors,
   or inserting two nonconfusable outsiders and deleting their four
   combined neighbors. There are exactly 5,832 sets of size 80 and
   285,768 of size 79, including 52,488 inclusion-maximal 79-word sets.
2. **[proved]** Let $k\ge1$ and let $Q=B_1\times\cdots\times B_k$, where
   each $B_i$ is a maximum plane in $C_9^{\boxtimes3}$. If $S$ is an
   independent set in $C_9^{\boxtimes 3k}$, $S\ne Q$, and
   $|Q\setminus S|\le17$, then $|S|<81^k$.

## Details

Two words are confusable if they differ by $0$ or $\pm1$ in every
coordinate, modulo 9. This includes identical words. A band restricts one
coordinate to $\{j,j+1\}$. Dropping that coordinate gives an injective
projection of a code in the band to an independent set. Adding the nine band
sizes in a fixed coordinate counts each word twice. Starting from
$\alpha(C_9)=4$, this gives successive upper bounds 18 and 81. The 72
maximum planes are
$$
B_{a,b,t}=\{(x,y,z):x+ay+bz=t\pmod9\},
\qquad \{\{\pm a\},\{\pm b\}\}=\{\{\pm2\},\{\pm4\}\}.
$$
They all have 81 words and are independent since signed sums of $1,2,4$
with coefficients in $\{-1,0,1\}$ give no nonzero relation modulo 9.
They form one orbit under translations, reflections and coordinate
permutations, and distinct planes intersect in at most 27 points. For the
intersection bound, subtract the equations. If some nonzero coefficient
remains, fixing one variable leaves at most three choices of the other,
and each of the resulting pairs determines $x$. If only the constants
differ, the intersection is empty.

**Claim 1.** In each direction an independent set of size at least 79 has
total band deficit $\sum_j(18-|S\cap D_j|)\le4$, so it has at least five
full bands. We impose three full bands independently in each direction.
Translations and reflections act independently on the three triples of
starting indices, and coordinate permutations allow the three canonical
triples to be sorted. The size-18 projection of a full band is generated
by choosing two points per row with nonconfusable points in the same or
adjacent rows. This covers every projection, because adjacent row counts
sum to at most four, the nine inequalities are tight by summation, and
odd cyclicity then makes every count equal to two.

For each imposed projection, the search restricts the allowed words in
its band to the two lifts of each projected point. Each projected point
requires exactly one lift. A required pair with one surviving lift forces
that lift and forbids its neighbors. Any empty pair, excluded forced
point or fewer than 79 allowed words rules out the assignment. For each
surviving assignment the verifier finds a plane containing the forced
words. It branches on the allowed words outside that plane. Including
a word deletes its entire closed neighborhood from the undecided set,
and excluding it deletes just that word. The number of undecided words
plus the number of chosen outsiders upper-bounds the final size, even
when dropping the remaining lift requirements. The only surviving leaf
sizes (allowed in the plane, chosen outside) are $(81,0),(78,1),(77,2)$.
Thus any code of size 80 or 81 is contained in its plane, and any
79-word code has at most two outsiders. Two different planes cannot both contain at
least 77 words of a code of size at most 81, by the intersection bound.

For counting it suffices to use $P=B_{2,4,0}$. Write $N_P(x)$ for
the plane words confusable with $x$. The verifier finds 486 outsiders
with three neighbors and 162 with four. For two nonconfusable
outsiders their neighborhoods intersect in at most two points, so
their union has size at least four. Exactly 243 unordered nonconfusable
pairs have union size four. The 79-word count is therefore
$72[\binom{81}{2}+486+243]=285768$, and the 80-word count is $72\cdot81$.
A 79-word set extends to size 80 precisely when it is contained in its
plane, leaving $72(486+243)=52488$ maximal ones.

**Claim 2.** By applying a symmetry in each block, assume $Q=P^k$.
For $w\notin Q$ write $I(w)=\{i:w_i\notin P\}$ for its set of
outside blocks. Write $N_Q(w)$ for the points of $Q$ confusable
with $w$. This neighborhood is the product of $N_P(w_i)$ in the
outside blocks and singleton factors $\{w_i\}$ elsewhere. Each
outside factor has size three or four. Thus three or more outside
blocks require at least 27 deletions, and each word with two outside
blocks requires at least nine. All neighborhoods of inserted words
$X=S\setminus Q$ must be contained in $Q\setminus S$.

First consider the words outside in just one block. Group them by that
block and the fixed plane values in every other block. Each group has
its neighborhood on a line of $Q$ with just one block free. The
neighborhoods of different groups are disjoint. For parallel lines
this follows from the distinct fixed values. For lines in different
directions, a common neighbor would make the two inserted words
confusable. In each nonempty group let $f$ be the size of the
neighborhood union and $a$ the number of inserted words. Removing
those $f$ points of $P$ and adding the $a$ words forms a cube code
with $81-f+a$ points. It contains at least $81-17=64$ words of
$P$ and at least one outsider. By Claim 1, size at least 80 would
put the entire code in a plane, which would have to be $P$ by the
27-point intersection bound. Consequently $f-a\ge2$.

Next consider the number $t$ of words with two outside blocks.
Any two of their neighborhoods must intersect since each has size
at least nine. If the two outside-block sets are distinct, they
share exactly one block. Disjoint outside-block sets and a common
neighbor would make the words confusable. The intersection is
contained in a line in the shared block. The size-17 budget implies
that both neighborhoods have size nine. Indeed, a size-nine
neighborhood intersects the other in at most three, and if both
have size at least 12 the intersection is at most four. Three
different outside-block sets would therefore need at least
$3\cdot9-3\cdot3=18$ deletions. Two words with the same outside
blocks have neighborhood union of size at least 12. If both have
nine neighbors, they must be nonconfusable in at least one of the
two blocks, limiting the intersection to $2\cdot3=6$. If a
neighborhood is larger, its size alone is at least 12. Two words
with the same outside blocks must agree in all other blocks or
their neighborhoods would be disjoint. A third word with a different
pair of outside blocks intersects the first two neighborhoods
along the same line within its own neighborhood, in at most three
points altogether. The three then require at least $12+9-3=18$
deletions. This leaves at most two words if different pairs of
outside blocks occur.

If all two-block words have the same outside blocks, their fixed
values in the other blocks are equal. The finite check now takes
place in a single product of two cubes. Any chosen first word can
be translated by $P\times P$ to a representative indexed by
its two nonzero syndromes. The verifier tries all 64 representatives.
It tests all other double outsiders whose neighborhood union with
the representative uses at most 17 points and branches through
their independent subsets under the same union budget. Confusability
is checked in both active blocks. The maximum cardinality is four,
so $t\le4$ in every dimension.

Let $\ell$ be the number of nonempty one-block groups. Their
neighborhoods cost at least $2\ell$ more deletions than
insertions. If $t=0$, any change strictly decreases the size.
If $t>0$ and $\ell\ge3$, the surplus deletions exceed $t$.
If $t>0$ and $\ell\le2$, take one two-block neighborhood with
sides of lengths $a,b\ge3$. Each one-block line covers at most
$\max(a,b)$ of its points, so at least
$ab-\ell\max(a,b)\ge 3(3-\ell)$ additional deletions are
required. The resulting surplus before the two-block insertions
is at least $2\ell+3(3-\ell)\ge7>t$. This proves the strict
inequality.

## Verification

Run the exact integer verifier with Python 3.10 or later and assertions
enabled.

```sh
python3 attempts/shannon-capacity-c9/code/verify_cube_stability.py
```

The expected output includes 6,048 surviving full-band assignments,
the leaf counts 7,414, 28,470 and 6,048 for $(77,2),(78,1),(81,0)$,
and a maximum of four two-block outsiders under the deletion budget.
Assignments and leaves can repeat across choices of full bands.
The counts of distinct codes use the unique plane and the
separate neighborhood enumeration.

I also reran the earlier attempt's original verifier and obtained
`7 6048 6`. The new claims are mathematical arguments with exact finite
checks. The catalog entry is marked `lean_status: pending` and this
revision contains no paired frozen Lean statement for $C_9$.
The strict theta gap, the exact capacity, and the unrestricted fourth
and fifth independence numbers remain open.

## Dead ends

- Tensorizing the finite fourth-power upper bound from
  `2026-12-12-codex-new-r1-g.md` would give a rate below the known
  cube-product lower bound. Indeed $346^3<81^4$. The band-restriction
  estimate extends to higher dimensions with multiplier $9/2$ per
  added coordinate, which exceeds Lovász theta. The approach needs a
  different extension argument to resolve the strict asymptotic gap.
- A translation-invariant positive-definite kernel on
  $\mathbb Z_9^m$ supported on confusable differences cannot yield
  an upper bound below $\vartheta(C_9)^m$. If $f(0)=1$ and $c=\cos(\pi/9)$,
  test it against $g^{\otimes m}$, where
  $g(j)=(c+\cos(8\pi j/9))/(1+c)$. The sum of the products is one by
  support and $g(\pm1)=0$. All Fourier coefficients of both functions
  are nonnegative, so the constant term alone gives
  $1\ge(\sum f)(c/(1+c))^m$. This recovers the obstruction in the
  prior attempt even for a jointly optimized kernel.
- The 77-word example in the prior attempt prevents extending its
  margin threshold directly. The new classification starts at 79,
  where the total band deficit forces at least five full bands per
  direction, and supplies no exclusion for a fourth-power code
  whose relevant cube projections all have size 77.

## References and novelty check

- `2026-12-12-codex-new-r1-g.md` supplies the full-band method and
  a margin bound for codes of size at least 78. The new check tracks
  the maximum total size at each outside-word branch and recovers the
  exact one- and two-word exchanges at sizes 80 and 79. The product
  bound uses a separate enumeration.
- Bohman, Holzman and Natarajan, [Maximum Independent Sets in Certain
  Powers of Odd Cycles](https://holzman.technion.ac.il/files/2012/09/maxindejc.pdf),
  *Electron. J. Combin.* 16 (2009), #N26, classify the maximum codes.
  Their introduction mentions unpublished work on near-maximum
  structures for $C_9$ used to obtain a fourth-power upper bound of
  350. I found no published counts for sizes 79 and 80 in the sources
  checked and cannot determine priority relative to that unpublished work.
- Lovász, [On the Shannon Capacity of a Graph](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf),
  *IEEE Trans. Inf. Theory* 25 (1979), Corollary 5, gives the odd-cycle
  theta bound. Buys, Polak and Zuiddam, [A group-theoretic approach to
  Shannon capacity of graphs and a limit theorem from lattice
  packings](https://arxiv.org/abs/2506.14654), Sec. 5, give a
  quotient construction for higher-power lower bounds. Their Sec. 1.2
  recalls [Bohman's limit](https://doi.org/10.1090/S0002-9939-03-06495-5)
  $p/2-\Theta(C_p)\to0$, which also implies that the absolute gap to
  theta tends to zero for long odd cycles. The rate and strictness of
  that gap are separate questions.
- I checked the results tables in Mathew and Östergård,
  [New lower bounds for the Shannon capacity of odd cycles](https://arxiv.org/abs/1504.01472),
  Itty et al., [Improved lower bounds for the Shannon capacity of odd
  cycles](https://arxiv.org/abs/2607.21517), and Buys, Polak and Zuiddam,
  [Lean-verified lower bounds for the Shannon capacity of odd cycles](https://arxiv.org/abs/2607.29681).
  O'Neill et al.'s [seven-cycle fourth-power bound](https://charlesponeill.com/maths-releases/seven-cycle-five/seven-cycle-five.pdf)
  illustrates the use of enumerated cube codes in a higher power.
  Searches combined “nine-cycle”, “80”, “near maximum”, and “local
  optimality”. I found no matching product stability bound.
