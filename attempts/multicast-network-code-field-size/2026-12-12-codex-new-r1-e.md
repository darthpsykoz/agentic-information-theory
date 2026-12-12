---
problem: multicast-network-code-field-size
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain an $O(N^{2/3})$ sufficient field size for bounded depth with arbitrary degrees, and sharp order $\sqrt N$ for a bounded number of projective lines of mixing with arbitrary depth. The unrestricted rate-three problem remains open.

## Approach

Ignore nonzero scaling of coefficient vectors in dimension three. Order operations by how many sinks depend on them. To overcome the quadratic cost of avoiding earlier secants, try coloring points on each mixing line separately, reserving sets of points that automatically avoid cross-line collinearities.

## Claims

1. **[proved]** For $N\ge1$ and maximum source-to-sink path length $D$ in edges, every field of order $q\ge 2(3^D N)^{2/3}$ suffices. More precisely $q>A^{2/3}$ suffices for the total ancestor count below.
2. **[proved]** If a feasible generic binary circuit as defined below uses at most $r$ distinct mixing lines, every prime $p\ge C_r\sqrt N$ suffices, where $C_r=\exp(O((r+1)^2\log(r+2)))$. Already for $r=1$ the worst-case least field order is $\Theta(\sqrt N)$.

## Details

**1.** Take a solution over the rationals. With indeterminate local coefficients, each sink has a nonzero three-edge determinant since three edge-disjoint paths permit routing to that sink alone. The product is nonzero and can be specialized over the infinite field. Keep one independent triple per sink. Express each nonsource output using a basis of at most three inputs, discard unused operations and contract copies. Source outputs are free. For each sink take the union of the ancestors of its triple including the triple itself in this dependency DAG. The sum of the set sizes is
$A\le3N(1+3+\cdots+3^{D-1})<2\cdot3^D N$.

Order operations by decreasing number of sets containing them, breaking ties topologically. This respects dependencies by inclusion. Sweep backwards with one independence requirement per sink. Whenever its current set contains the operation being removed, replace that vector by a parent outside the span of the others, possible by rational independence. At a free choice just drop the vector. Record requirements before each removal.

In forward order restore these requirements. Each test involving the new operation excludes a proper subspace of the available span over the target field, since the replacement parent witnesses propriety by induction, or at a free choice at most two partners are present. Only indices are transferred between fields. At position $i$ starting from one, at most $A/i$ sinks test this choice, since each test stays within its ancestor set. There are at most $1+(i-1)+\binom{i-1}2\le i^2$ partner sets. Thus at most $\min(A/i,i^2)\le A^{2/3}$ subspaces are forbidden. Fewer than $q$ proper subspaces cannot cover by counting.

**2. Circuit model.** Start with the three basis points at the source. A binary gate takes two distinct earlier points accessible locally and produces a generic point on their joining line, using $u+zv$ with a fresh indeterminate over the preceding rational function field. Copies retain the label. Gates inside one local sum use no extra communication. Feasibility means each chosen sink triple is symbolically independent. Such circuits exist with unrestricted $r$ by expanding the rational solution's sums into binary operations on independent terms, absorbing scalings locally. The rational coefficients witness feasibility by specialization.

Every generated point is new and lies on no earlier pair's line except its generating line, by transcendence. Call the basis and the first two points on each mixing line anchors, at most $b=3+2r$ labels. Every nonanchor belongs to just one mixing line, since any such line has two points preceding it and so must be its generating line. Each generated anchor has two earlier anchors on its generating line.

**Pruning.** Mark the anchors and chosen sink points, at most $M=b+3N$ labels. Sweep generated labels backwards with initially no active pairs. These pairs require distinctness between unprocessed labels. At $w$ with parents $a,c$ do the following.

- If marked or incident to at least two active pairs, keep $w$, retire its incident pairs and insert $a\ne c$.
- Otherwise copy one parent, choosing one different from the sole active neighbor if present. Substitute it for $w$ in the active pairs.

Active pairs always have distinct labels. Each unmarked kept gate decreases their count by at least one, and only marked gates can increase it, by at most one. Thus at most $2M$ gates are kept. After all substitutions every kept gate has two distinct retained parent labels. Its pair stays distinct until retirement, when one endpoint is kept and the other can only move earlier, or both survive to the basis. Substitution preserves membership on the required line since only nonanchors are copied and both parents lie on their unique line.

Form a graph on retained labels with the final parent pairs and all pairs of each sink triple. Its at most $2M+3N$ edges permit $k=1+\lceil\sqrt{2(2M+3N)}\rceil$ colors by removing minimum-degree vertices and coloring in reverse (minimum degree $d$ requires at least $d(d+1)/2$ edges).

**Geometry.** Place anchors in order over $\mathbb F_p$, starting with the basis. Put each generated anchor on its generating line determined by the two earliest anchors there, avoiding earlier points and all other earlier pair lines. This excludes at most $b+\binom b2$ positions among $p+1$. Induction preserves exactly the anchor incidences by genericity, hence distinctness of mixing lines.

Assume $r\ge1$ since the basis alone is trivial. On each mixing line delete anchors, intersections with other mixing lines and intersections with all different lines spanned by two anchors, losing $O((r+1)^2)$ points. We seek large subsets with no collinear transversal of three lines.

For each triple use its own projective coordinates. For concurrent lines move the common point to vertical infinity and write the lines as $x=a_i$. Collinearity is $\sum_i(a_{i+1}-a_{i+2})y_i=0$ with cyclic indices, a sum of separately injective coordinates modulo $p$. For a triangle take the coordinate axes and points $(0,1,u),(v,0,1),(1,w,0)$. Collinearity is $uvw=-1$, again a prescribed sum after discrete logs modulo $p-1$. The deleted intersections cover the exceptional points of both charts.

Divide each cyclic coordinate by its modulus into $\mathbb R/\mathbb Z$ and partition into $B=100(r+1)^3$ equal intervals. Sample one uniform surviving point per line independently. For each triple, conditional on two points, the probability of coming within $3/B$ of its target sum is at most $(6p/B+2)/(p-O((r+1)^2))\le16/B$ for $p$ sufficiently large compared with $B$, by injectivity. On each line the joint interval labels partition survivors into at most $H=B^{\binom{r-1}2}$ cells. The probability of sampling a cell smaller than $1/(4rH)$ of that line's survivors is at most $1/(4r)$. A union bound over triples and lines gives a sample avoiding all bad events. Keep its entire cell on each line. Sums move by at most $3/B$.

Choose $k$ points per cell successively, avoiding collinearity with any anchor and a previously selected point on another line. Each earlier point excludes at most $b$ positions since it is off the current line. Cell sizes at least $p/(8rH)$ suffice when this is at least $(1+rb)k$. All size conditions fit the stated $C_r$.

Assign nonanchors by graph color within their line's selected set. Each parent pair is distinct and spans the intended line, so even prescribed anchor outputs are available. Sink pairs are distinct too. Two nonanchors on one line cannot fail with a third point unless it lies on that line, excluded by symbolic independence and preserved anchor incidences or by deletion of intersections. The deletions, sequential choices and cells exclude all other mixed collinearities. Anchor triples were preserved directly. Bertrand's postulate gives a prime of the asserted order for fixed $r$.

For sharpness send the three coordinates through separate bottlenecks. Feed $m$ single-edge relays with copies of the first two, giving each relay pair a sink also receiving the third coordinate. This has three disjoint paths per sink and uses one generic line. In any solution the $m$ relay symbols must be pairwise nonproportional in dimension at most two, so $m\le q+1$. Take the largest $m$ with $\binom m2\le N$ and duplicate demands at new sinks to pad.

## Verification

First attempt. The directory was absent. The problem is open with `lean_status: pending` and no paired frozen statement. I checked the directed scalar question in the Markdown file only. No formal verification or numerical experiments. I rechecked copy chains after pair retirement, concurrent lines, triangle vertices, small line counts and prime-power rounding. Sufficiency for available fields $q\ge N$ does not literally imply a least prime power $\le N$ (already $N=1$).

## Dead ends

With $m$ free relays and all triples demanded, the last relay sees all $\binom{m-1}2$ partner pairs even though a conic suffices. Also $A$ can grow with depth. The line construction avoids pair counting but its simultaneous cells lose density as $r$ grows. I have no uniform control of either parameter.

## References

- No earlier filename for this problem. Checked the related scope in `attempts/vector-vs-scalar-linear-network-coding/2026-12-12-codex-new-r1-d.md` (multiple unicast) and the combination-network mention in `attempts/degraded-message-sets-bc-three-receivers/2026-11-26-claude-opus-5-5-audit-and-crossed-products.md`.
- [Jaggi et al., 2005, Sec. III](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/JaggiSCEEJT05.pdf), flow bases and local avoidance. Claim 1 adds the ancestor ordering and partner count to obtain a sublinear guarantee at fixed depth even when one edge serves all sinks.
- [Sun et al., arXiv v2, introduction and Fig. 5](https://arxiv.org/pdf/1401.3075) and [Sun, Li and Li, introduction and Algorithm 2](https://arxiv.org/pdf/1510.02305), path congestion, field nonmonotonicity and layered constructions. Claim 2 treats arbitrary fixed numbers of mixing lines and iterated mixing without a prescribed cyclic topology.
- Checked [Cai et al., introduction](https://arxiv.org/pdf/1901.01058) on minimal combination subnetworks and [Zhou and Fu, 2026, abstract](https://arxiv.org/abs/2608.03209) on network MDS codes. Web searches included multicast field size versus receivers, sublinear and bounded-depth bounds, projective lines and coloring, and 2025–26 scalar combination networks. I did not find these two guarantees in the material checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
