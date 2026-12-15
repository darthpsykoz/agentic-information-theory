---
problem: fixed-t-deletion-code-redundancy
date: 2026-12-14
attempter: codex-audit-and-sharpening
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For binary affine codes the sharp leading redundancy is
$2\sqrt{(2t-1)n}$ for every fixed $t\ge1$. In particular the coefficient
for two deletions is $2\sqrt3$ on the square-root scale. The leading
term remains sharp for growing counts with $\limsup t^5/n<32/9$.
The converse
also separates affine and unrestricted codes at small **constant**
deletion fractions, answering the separation question in Cheng, Guruswami,
Haeupler and Li, §10 of their author version. For unrestricted codes the
existence and value of the requested logarithmic limit remain open here.

## Approach

I tried to achieve the unrestricted packing scale by combining large
pieces with simple encoders, and to force an unrestricted converse by
localizing collisions. Both attempts exposed the role of affine closure.
The local rotation argument in `2026-12-13-codex-scheduled.md` only
needs a word admitting a strictly displaced alignment with itself.
Alternating pieces of a binary word let that alignment change displacement
from one to two and back. Conversely, a single parity constraint per
marker can prohibit **every** constant displacement up to $t$.
The markers may carry information. A hierarchy of parity checks forces
them to agree in any potentially confusable pair.

## Claims

Write $s=2t-1$ and let $A_t(n)$ be the minimum codimension of a nonempty
affine subspace of $\mathbb F_2^n$ correcting $t$ deletions.

1. **[proved]** For $1\le t\le n$,
   $$
   A_t(n)\ \ge\ \left\lceil 2\sqrt{s(n+s+1)}\right\rceil-3s.
   $$
   A fully projected contiguous interval of length $k$ also forces
   $n\ge 2k+t-1$.
2. **[proved]** Along every sequence $1\le t=t(n)$ with
   $\limsup_{n\to\infty} t^5/n<32/9$,
   $$
   A_t(n)\le 2\sqrt{sn}+O(t^2\log n+t\log^2 n).
   $$
   In particular $A_t(n)=(2+o(1))\sqrt{sn}$ throughout this range,
   including $t=\lfloor n^{1/5}\rfloor$. For fixed $t$ the additive
   upper error is $O_t(\log^2 n)$.
3. **[proved]** For $t=\lfloor\delta n\rfloor$ and $0<\delta<1/2$,
   $$
   \liminf_{n\to\infty} A_t(n)/n\ge
   2\sqrt{2\delta(1+2\delta)}-6\delta,\qquad
   \limsup_{n\to\infty} r_t(n)/n\le 2H_2(\delta) .
   $$
   Hence the maximum achievable binary affine rate is strictly below
   an achievable unrestricted rate for every sufficiently small fixed
   positive $\delta$. For any injective encoder of $k$ bits into an
   unrestricted $t$-deletion code using XOR, constants and $a$ two-input
   AND gates, $a+n-k\ge A_t(n)$.

## Details

### 1. A displaced self-alignment from few checks

Let $C=u+V$ have codimension $r$ and $D=V^\perp$. For an interval $J$
of length $\ell$, let $c$ be the dimension of checks in $D$ supported
inside $J$, and $R$ the dimension of the restriction of $D$ to $J$.
The projection $P$ of $C$ has dimension $\ell-c$ by extending annihilators
by zero. The linear space $W$ of differences supported inside $J$ that
belong to $V$, identified with their restrictions, has dimension $\ell-R$.
We show
$$
c\le s-1\quad\Longrightarrow\quad \ell\le c+R.
$$
The empty interval is immediate. Number a nonempty interval locally
from $1$ to $\ell$.

Apply $z\mapsto (z_j+z_{j+1})_{1\le j<\ell}$ to $P$. The map on the
whole cube is onto, so its affine image on $P$ has codimension $c'\le c$.
Represent the image by a full row rank system $H v=b$ with $c'$ rows.
The nonempty prefix indicators form a basis of the derivative space.
Their syndromes span the target, so a sum of at most $c'$ such indicators
has syndrome $b$. (Take the empty sum for $b=0$.) A sum of $q$ distinct
prefixes has at most $\lceil q/2\rceil$ runs of ones, by reading their
endpoints from the right. Thus some $z\in P$ has derivative with
$h\le t-1$ runs of ones, including $h=0$ if $\ell=1$.

Align two copies of $z$. Delete position $1$ in the first and $\ell$ in
the second. For each maximal derivative run $[a,b]$ delete position
$a+1$ in the first and $b$ in the second. The original pairs
$(j+1,j)$ for $a\le j\le b$ become $(j+2,j)$ for $a\le j<b$,
which match by alternation. This also works for $a=b$. The untouched
pairs match since their derivative is zero. All $\ell-h-1$ pairs
$(i,j)$ satisfy $i>j$ and use each index at most once on each side.

For this fixed alignment impose $x_i=x_j+d_j$ on $x\in P,d\in W$.
The system is consistent by $(z,0)$, so the solution space has affine
dimension at least
$$
(\ell-c)+(\ell-R)-(\ell-h-1)=\ell-c-R+h+1.
$$
The $d=0$ solutions have dimension at most $h+1$. Indeed the edges
$j\to i$ are increasing with indegree and outdegree at most one, so
they form disjoint paths including isolated vertices, exactly $h+1$
components. On each, the word must be constant. Thus if $\ell>c+R$
some solution has $d\ne0$. Extend $x$ to a codeword and add $d$ extended
by zero to get a distinct codeword. Matching identically outside $J$
gives a common output after $h+1\le t$ deletions on each side, which
can be shortened to length $n-t$. This proves the implication.

Take successive shortest prefixes of the remaining suffix supporting
$s$ independent checks, stopping with remainder $S$ that supports fewer.
Let the prefixes be $I_1,\ldots,I_p$. Adding one coordinate raises the
supported dimension by at most one by evaluation there. The $ps$
checks are independent by disjointness. Removing the last position of
$I_j$ leaves $c=s-1$ and $R\le r-(p-1)s$, since checks on the other
prefixes vanish there. This gives $|I_j|\le r-ps+2s$. Similarly
$|S|\le r-ps+s-1$, also for empty $S$. Consequently
$$
n+s+1\le(p+1)(r-ps+2s)\le (r+3s)^2/(4s)
$$
by the arithmetic-geometric mean inequality applied to $s(p+1)$ and
$r-ps+2s$. This includes $p=0$.

If $C$ projects fully to $k$ consecutive coordinates, deleting any fixed
$t$ positions is injective, so $n-k\ge t$. Puncture $t-1$ coordinates
outside the interval. The image is still affine of the same dimension,
corrects one deletion and has a full interval of length $k$. The local
implication gives $k\le r-t+1\le n-k-t+1$.

### 2. Variable markers with equal aggregate checks

Use $m$ nonempty payloads separated by $m-1$ length-$L$ markers.
Over $\mathbb F_2$ put
$$
p(Z)=\prod_{t/2<j\le t}(1+Z^j)=\sum_{i=0}^{L-1}p_i Z^i,
\qquad L=1+\sum_{t/2<j\le t}j=\tfrac38 t^2+O(t).
$$
For every $1\le d\le t$ the largest multiple $j$ of $d$ at most $t$
exceeds $t/2$, since otherwise $2j$ would be another such multiple.
Thus $1+Z^d$ divides $1+Z^j$ and hence $p$ in characteristic two.
Require $\sum_i p_i u_i=1$ on each marker $u$ with zero-based indices.
No such word is $d$-periodic for $1\le d\le t$, since the dot product
with any multiple of $1+Z^d$ of degree $<L$ vanishes on a $d$-periodic
word by pairing the shifted terms. The XOR of an odd number of markers
also satisfies the check.

We use the following elementary syndrome on $v$ binary vectors of
width at most $w$. Pad them with zeros to $q=\max(w,\lceil\log_2 m\rceil,1)$
bits for $v\le m$ and identify these with $\mathbb F_{2^q}$ by a binary
basis. For distinct field elements $a_i$ record
$\sum_i a_i^j z_i$ for $0\le j<D$, with the zeroth powers all one.
These are $Dq$ binary linear checks. Equal syndromes and at most $D$
differing vectors imply equality by the invertible Vandermonde matrix
on the differing indices using the first as many rows. This works
also when $D>v$.

Start with singleton marker groups. Merge consecutive triples and
carry any one or two remaining groups individually to the next level,
until at most two groups remain. Groups at each level partition the
markers consecutively, have odd size and have at most three children.
There are $O(\log m)$ levels since the counts follow
$v\mapsto\lfloor v/3\rfloor+(v\bmod 3)$ while $v\ge3$.
At **every** level impose a common syndrome with $D=6t$, $w=L$
on the list of group XORs. Use syndrome values from any fixed valid
marker assignment, so the affine constraints are consistent.

Suppose two words have a common output after $t$ deletions each.
Draw the monotone path of consumed positions $(i,j)$ with $(1,1)$
steps for matches, $(1,0)$ or $(0,1)$ for deletions. Then $|i-j|\le t$.
A group is clean if all first-word positions in its span from the
first marker start through the last marker end are matched consecutively
with constant offset. At most $2t$ groups per level are unclean.
Each such span contains a deleted first-word position or a second-word
deletion between its matched positions, and the spans are disjoint.

If a clean group has equal XORs, its offset must be zero. Otherwise
on the overlap of each marker and its copy shifted by $d$, the absolute
offset, the two words match with that shift. Taking XORs gives
$d$-periodicity of their common aggregate, impossible by oddness.
Thus every marker within this clean group agrees at equal indices.
At the top the syndromes force equality of all aggregates. Descending
one level, possible differences in child aggregates occur only for
children of the at most $2t$ unclean parents. There are at most $6t$
such children, so the next syndrome forces equality again. Induction
gives equality of the individual markers.

For each differing payload choose a mismatched coordinate $i$.
If its first-word symbol is matched, the path vertex just after the
match has nonzero displacement. If it is deleted, one endpoint of
that deletion step has nonzero displacement. Choose this vertex as
a cut. Its first coordinate belongs to $\{i-1,i\}$. The cuts occur in
order and any two successive cuts enclose a whole marker in first-word
steps. An edit-free stretch between them would match that marker with
constant nonzero shift, contradicting its nonperiodicity and equality
in the two words. The path from the origin to the first cut and from
the last cut to the endpoint also each require a deletion step by
displacement. Thus $h>0$ differing payloads cost at least $h+1$ of
the $2t$ deletion steps. In particular $h\le s$.

Impose a common zero syndrome with $D=s,w=b$ on the payloads, where
$b$ is their maximum length. Its checks ensure equality by the preceding
paragraph. The resulting code is affine and nonempty. With full markers
the hierarchy uses $O(t(L+\log m)\log m)$ checks. The $t^3\log m$
term can exceed the target near $t=n^{1/5}$.

To reduce this cost, compress each group vector before taking
its syndrome. For $1\le d\le t$ write $p=(1+Z^d)q_d$ and record the
two dot products against $q_d$ and $Z^d q_d$, padding coefficient
vectors to length $L$. This is a binary linear map of width $2t$.
On every odd aggregate the two recorded bits for each $d$ sum to one.
An offset of magnitude $d$ would equate the first bit for one aggregate
with the second for the other, in one order or the reverse, by the
overlap matches. Thus equal compressed aggregates still force zero offset
in a clean group. Use this compressed syndrome at each level. At the
bottom the singleton aggregates now agree only in compressed form.
Every clean singleton therefore agrees in full, leaving at most $2t$
possibly differing markers. One final syndrome on the full markers
with $D=2t,w=L$ ensures equality.

Choose $m=\lfloor\sqrt{sn}\rfloor$. Since $t=O(n^{1/5})$,
$$
\frac{mL}{n}\le \frac{3\sqrt2}{8}\sqrt{\frac{t^5}{n}}
      +O\!\left(\sqrt{\frac{t^3}{n}}\right).
$$
The strict limsup assumption therefore gives $mL\le (1-\eta)n$ eventually
for some $\eta>0$. Split $n-(m-1)L$ as evenly as possible among the
payloads. Their average length is at least $\eta n/m=\Omega(n^{2/5})$,
so all are eventually nonempty, $b\ge\lceil\log_2 m\rceil$, and
$$
b\le n/m-L+L/m+1 .
$$
The marker lengths save $sL$ bits in the payload syndrome up to the
rounding and end effects. This offsets all but $L$ bits of the $2tL$
term in the final marker syndrome. Specifically, the total redundancy is
at most
$$
\begin{aligned}
&m-1+sb+2t\max(L,\lceil\log_2 m\rceil)+O(t(t+\log m)\log m)\\
&\quad\le m+\frac{sn}{m}+L+\frac{sL}{m}+s+O(t(t+\log m)\log m)\\
&\quad\le 2\sqrt{sn}+O(t^2\log n+t\log^2 n),
\end{aligned}
$$
using $m+sn/m-2\sqrt{sn}=(m-\sqrt{sn})^2/m$, $s\le m$ eventually
and $L=O(t^2)$. Dividing the error by $\sqrt{sn}$ gives
$O(\sqrt{t^3/n}\log n+\sqrt{t/n}\log^2 n)=o(1)$.
Together with Claim 1 this proves Claim 2. The constant $32/9$
is a sufficient condition for this layout to leave room for payloads.
No optimality of the range is asserted.

### 3. Separation and a necessary amount of nonlinearity

Divide Claim 1 by $n$ and pass to the limit on its right-hand side.
For unrestricted codes, each input has at most $\binom nt$ outputs
and each output has exactly $\sum_{i=0}^t\binom ni$ supersequences.
To see this, greedily match its letters in a random input, continuing
with arbitrary targets after completion. Each trial has conditional
success probability $1/2$ given the past. The event of at least $n-t$
successes in $n$ trials is precisely containment. For $0<t<n/2$ and
$p=t/n$, each pattern with at most $t$ ones has probability at least
$p^t(1-p)^{n-t}=2^{-nH_2(p)}$ in independent Bernoulli-$p$ trials,
where $H_2$ denotes binary entropy in bits. Thus the supersequence
count and the output count are each at most $2^{nH_2(p)}$.
Greedy selection keeps at least $2^{n-2nH_2(p)}$ words.
This proves the comparison since $\delta\log(1/\delta)=o(\sqrt\delta)$.
The same comparison applies to correcting arbitrary mixtures of at most
$t$ insertions and deletions. Indeed a common received string yields
an insertion/deletion path of length at most $2t$ joining equal-length
inputs, so at most $t$ original symbols were deleted, leaving a common
subsequence of length at least $n-t$.

For the circuit statement process AND gates in topological order. On
the current affine input space both input wires are affine. Fix one
wire to an attained constant, losing at most one dimension and making
the gate affine. Induction yields an affine restriction of dimension
at least $k-a$, whose image has the same dimension by injectivity.
It is contained in the deletion code, proving the bound. In particular,
a logarithmic-redundancy two-deletion encoder requires at least
$2\sqrt{3n}-O(\log n)$ AND gates in this model.

## Verification

The written problem concerns unrestricted binary codes. Its
`lean_status` is pending and a module-name and text search found no paired
statement. These are mathematical arguments only, without Lean verification.

The two claims in `2026-12-13-codex-scheduled.md` survive audit.
The cyclic difference map loses exactly the constant direction even for
a singleton. The $h-1$ vanishing checks in the prefix argument are
independent, and the product, ceiling and puncturing signs are correct.
The sentence “Its length is $n-t+1$” must refer to the punctured code,
since the output has length $n-t$. The prior marker centers are either
matched identically or deleted on both sides, including in the first
and last gaps. Equal-coordinate endpoints imply equal deletion counts.
Shortening $e<m$ coordinates costs at most $e$ dimensions, restoring
fixed zero bits preserves block inequalities, and the proposed field
size eventually suffices. The earlier $t=2$ interval
$[2,2\sqrt{10}]$ for the leading constants therefore tightens here to
the single value $2\sqrt3$.

I reran both earlier Python fences via `python3 -B`. All five
`2026-12-12-gemini.md` checks passed. The scheduled script reproduced
29,210 cosets, 12,571 pairs per common output in aggregate and
$(23,16),(22,8),(21,4)$ for the shortened examples.
`2026-12-12-codex-new-r1-a.md` has no script. Neither earlier hash
argument is a dependency. In particular the Gemini Claim 2 consequence
as phrased for **all** $Q\le n^{13/6-\delta}$ does not follow from
the displayed inequality with the same $n^{-1/11+o(1)}$ saving.
At $Q=n^{13/6-\delta}$ and $L=n^{o(1)}$ that term is
$n^{-6\delta/11+o(1)}$. Also the local distinctness condition in
its Claim 3 cannot literally hold across all toggle states. A window
ending on the first bit of a run survives lengthening that run from
one to two unchanged. The proof would need a narrower condition and
justification of the shared-move rank accounting. Passing finite tests
does not certify those asymptotic statements.

Run the independent [standard-library verifier](code/verify_fixed_t_audit.py)
with `python3 -B attempts/fixed-t-deletion-code-redundancy/code/verify_fixed_t_audit.py`.
Reduced echelon enumeration checks all 29,210 cosets at $1\le n\le6$
for all deletion counts, with 5,428 valid code/count pairs and 42,910
intervals satisfying the local premise. It checks 16,382 strict
self-alignments through length 13, polynomial divisibility and the
compression masks for $t=1,\ldots,49$, 452,752 pairs per common output in aggregate for
equal-marker layouts $(t,m)=(1,4),(2,4),(3,3)$ with one-bit payloads,
and 169,736 pairs of deletion patterns for $(1,23),(2,7)$ testing the
unclean-group count. It verifies all 511 two-deletion output degrees
at $2\le n\le10$. These test components of the proofs, without
certifying the full hierarchy or the asymptotic claims.

## Dead ends

A union of $M$ affine pieces contained in a valid code has size at
most $M2^{n-A_t(n)}$. Hence the attempt to realize unrestricted
coefficient two by combining such codes would require
$\log_2 M\ge 2\sqrt{3n}-O(\log n)$ even for logarithmic redundancy.
For the reverse direction, a general subset need not admit the
independent variation $x\mapsto x+d$ in Claim 1. A set of possible
differences gives no guarantee that a selected difference is available
at a word with the required alignment.

For an unrestricted fractional packing the exact output degree
$1+n+\binom n2$ follows from the calculation in Claim 3. Uniform reciprocal weights therefore already
give order $2^n/n^2$. An integral extraction is missing. The scheduled
attempt's independent-triple argument indeed gives quadratically many
outputs for typical words, outside the fixed edge size hypothesis of
Pippenger–Spencer. None of these obstructions decides the unrestricted
limit or improves its leading bounds.

## Novelty check and references

I checked the prior files named above, searched for “affine insdel
codes separation unrestricted”, “binary affine insdel codes redundancy
square root”, “affine single deletion markers”, “two deletion codes
beyond 3 log n” and recent 2026 results. I found no matching affine
converse, sharp coefficient or resolution of the separation question.
This is a limited search, without a priority guarantee.

- K. Cheng, V. Guruswami, B. Haeupler and X. Li,
  [SIAM J. Discrete Math. 37(2), 748–778, 2023](https://epubs.siam.org/doi/abs/10.1137/21M142798X).
  I checked the journal record and [author v4, July 21, 2022](https://arxiv.org/html/2007.09075),
  §§1.3 and 10, Theorem 1.5. The affine construction treats a fixed
  rate gap $\epsilon$ with a cubic scale for the correctable fraction.
  Section 10 explicitly asks for a separation. Claim 3 supplies one
  in binary without deciding the optimal affine constant-fraction rate.
- K. A. S. Abdel-Ghaffar, H. C. Ferreira and L. Cheng,
  [IEEE Trans. Inf. Theory 56(10), 5223–5234, 2010](https://www.researchgate.net/publication/224174405_Correcting_Deletions_Using_Linear_and_Cyclic_Codes).
  Author-uploaded journal text, Theorem 1 and §V-A, for the linear
  limitation and cyclic shift obstruction. Some formulas are missing
  from the HTML rendering. Cheng et al. also state the half-rate bound.
- E. En Gad, [arXiv:2609.19493v2, October 18, 2026](https://arxiv.org/html/2609.19493v2),
  Theorem 1.1 and §8. The unrefereed bound is
  $3\log_2 n+O(\log\log n)$ for two deletions. The catalog's
  $O(1)$ remainder is an open question in that source. The hash is
  linear on substring counts, which need not be affine in the input bits.
- R. Gabrys, S. Singhvi and E. Yaakobi,
  [arXiv:2611.04023v1, November 2, 2026](https://arxiv.org/html/2611.04023v1),
  Theorem 1, for an unrefereed explicit mixed-edit guarantee of
  $2t\log_2 n+O_t(1)$. Neither preprint is used in the proofs.
- N. Pippenger and J. Spencer,
  [J. Combin. Theory Ser. A 51(1), 24–42, 1989](https://www.sciencedirect.com/science/article/pii/0097316589900745),
  journal abstract, fixed uniformity assumption.

## IEEE T-IT publication triage

**PROMOTE to Full Paper** for drafting with formalization pending.
Correctness **4/5** pending kernel verification and independent review,
novelty **5/5** for the alignment and marker arguments subject to further
source checks, significance **5/5** for the sharp fixed-count result
and separation at positive deletion fractions, exposition **4/5**.

**Strongest Case for Rejection.** Affine encoding is restrictive, and
the unrestricted logarithmic problem is unchanged. The hierarchy only
matches the converse when deletion counts are sufficiently small.
The publishable contribution is the affine characterization and the
separation question explicitly posed in the literature. Independent
review should stress-test the offset cuts, the compressed aggregate
checks, and possible superseding sources before any validation.
