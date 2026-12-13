---
problem: sunflower-conjecture
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I checked the scope of the external fixed-base claim but did not independently prove it. For every petal count, I obtain a strict finite-rank gap from the limiting base, quantified by the size of a cover or the number of ways to complete a matching. In particular no finite uniform family, even with unrestricted tensor powers, attains that base.

## Approach

Fix $p\ge3$. Write $M_k$ for the maximum size of a $p$-sunflower-free $k$-uniform family and $B=\sup_{k\ge1} M_k^{1/k}$, possibly infinite. I tried to bound $B$ by controlling the generating polynomial of intersecting sunflower-free families under repeated substitution. The argument gives a necessary inequality at the optimal base. Adding covers before substitution makes it strict for each ordinary uniform family.

## Claims

1. **[proved]** $M_k=f(k,p)-1$ and $M_k^{1/k}\to B$. The external uniform theorem, if valid, implies the exact conjecture here.
2. **[proved]** For every finite intersecting $p$-sunflower-free antichain $\mathcal H$ of nonempty sets, if $B<\infty$ then
   $$\sum_{H\in\mathcal H} B^{1-|H|}\le1.$$
   Conversely, validity for every such $\mathcal H$ at a fixed real $b>1$ implies $B\le b$.
3. **[proved]** Let $\mathcal F$ be nonempty, $k$-uniform and $p$-sunflower-free, $k\ge1$, of size $N$ and minimum hitting set size $\tau$. Then $B$ is at least the unique $b>1$ solving
   $$N b^{-k}+b^{-\tau}=1.$$
   In particular $B>M_k^{1/k}$ for every $k$. If $\mathcal F$ has matching number $m\ge2$, fix any $m-1$ disjoint members extendible to a maximum matching, with $D$ possible last members. A second lower bound is the root of
   $$N b^{-k}+D b^{-\ell}=1,\qquad
     \ell=\begin{cases}2k & m=2,\\ mk-1 & m\ge3.\end{cases}$$
   For $p=3$ and a nonintersecting family, one may take $D$ to be the maximum degree in its disjointness graph.

## Details

**1.** Pad each short set to size $k$ with points private to that set. This preserves every pairwise intersection and distinctness, even for the empty set. The uniform maximum is finite by the classical sunflower lemma. Products on disjoint grounds give $M_{a+b}\ge M_aM_b$. Indeed, in each factor the projections of a sunflower have constant pairwise intersection. A repeated projection forces all projections equal by uniformity, and distinct projections would be a forbidden sunflower. Apply Fekete's lemma to $\log M_k$ (also Axante et al., Lemma 2.4 and (2.8)). Since $M_k\ge(p-1)^k$ by choosing one point in each of $k$ disjoint blocks of size $p-1$, adding one preserves the limiting root. The external theorem uses a strict threshold $C^k<|\mathcal F|$ with $C$ independent of $k$ and the ground type. Padding gives $f(k,p)\le C^k+1\le(C+1)^k$.

**2.** Put $P(x)=\sum_{H\in\mathcal H}x^{|H|}$. Substitute an intersecting sunflower-free antichain $\mathcal J$ of nonempty sets at each ground point, on separate copies. For each $H$ take every union choosing one inner member at each point of $H$. The occupied blocks recover $H$ and the choices, so the polynomial is $P(P_{\mathcal J}(x))$. The result is intersecting, and inclusion would imply inclusion first of outer sets and then of inner choices, hence equality.

In a sunflower, a point occurs once or in all members if it occurs at all. A block used by at least two members must therefore be used by all, since the two inner choices intersect. Thus the outer sets have constant pairwise intersection. Repetition forces equality by the antichain property, while all distinct is impossible. With identical outer sets, the same constant-intersection argument inside each occupied block forces identical inner choices. This proves closure.

Starting from the one-set family $\{\{1\}\}$ gives every iterate $P^{\circ n}(x)$. For $0<x<1/B$, each iterate is at most $\sum_{j\ge1}(Bx)^j$ by bounding its uniform layers separately. If $P(x)>x$, monotonicity of $P(t)/t$ on $t>0$ would force growth at least by the factor $P(x)/x>1$ at every step. Hence $P(x)\le x$, and continuity gives the claimed endpoint. Conversely, adjoin a common new point to every set of any uniform free family. This cone satisfies the hypotheses and contributes $N b^{-k}$ to the sum.

**3.** More generally, let $\mathcal G$ be another sunflower-free antichain all of whose members hit every member of $\mathcal F$. Form the two cones with distinct fresh apexes and take their union. It is an intersecting antichain. A mixed sunflower would use one apex at least twice and omit it at least once, impossible. Within a cone deletion of the apex preserves a sunflower. Thus for finite $B$,
$$N B^{-k}+\sum_{G\in\mathcal G} B^{-|G|}\le1.$$
Take $\mathcal G$ to consist of one minimum hitting set. Its size is positive and at most $(p-1)k$ by taking the union of a maximal matching.

For the second bound let $U$ be the union of the fixed $m-1$ members. Use all $U\cup A$ with $A\in\mathcal F$ disjoint from $U$. These $D$ sets are covers by maximality and form a free family by deletion of $U$. The two-cone inequality suffices for $m=2$. For $m\ge3$ omit the second apex. The covers intersect in at least $U$, and no containment across the two parts is possible by the first apex and $mk>k$. A mixed sunflower with two cone members fails at the apex, and one with just one cone member would require $U$ inside its $k$-set, impossible since $|U|>k$. This saves one power of $B$.

Both left sides decrease strictly from more than one at $b=1$ to zero, and the first exceeds one at $N^{1/k}$. The bounds also hold trivially for infinite $B$. For $p=3$ any disjoint pair is a maximum matching, giving the degree interpretation.

## Verification

The catalog has `lean_status: pending` and no paired Lean statement. I used the mathematical question as written. I compared the external challenge and solution theorem signatures, including the order of quantifiers, and did not replay the proof or audit its dependencies. No numerical evidence is used.

## Dead ends

Omitting the second apex for $m=2$ fails already for the three edges $12,34,35$ at $p=3$. They are free, yet for $U=12$ the cone member $12x$ and bare covers $1234,1235$ form a sunflower. The second apex prevents this.

The iteration argument needs convergence at some positive $x$ to start. The factorial and logarithmic-base upper bounds alone give no such guarantee. Claim 2 shifts the full question to intersecting antichains and leaves the existence of a universal testing point unresolved here. The strict gap does not determine $B$ even for three petals.

## References

- No prior attempt filenames existed. Repository searches for sunflower and Erdős–Rado found no related proof in Lean or earlier attack on this question.
- OpenAI, [Family 379](https://github.com/openai/math/blob/main/overview.tex), [challenge](https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/Sunflower.lean), [FixedBase.lean](https://raw.githubusercontent.com/openai/math/main/lean/OAI/Combinatorics/Sunflower/FixedBase.lean), and [An exponential bound for sunflowers](https://hub.valency.io/works/W_u2yaabbz) (Theorem 1.1 and historical discussion via the displayed manuscript text). The unrefereed claim covers the fixed-petal question.
- E. Axante et al., [Sunflower-Free Uniform Families](https://arxiv.org/pdf/2609.06175), §§2–3, especially the product limit, matching recurrence and star construction.
- A. Kostochka, [Extremal problems on Δ-systems](https://kostochk.web.illinois.edu/docs/2000/survey3.pdf), Construction 2, for Abbott–Hanson–Sauer's uniform substitution. I also checked [Naslund's explanation](https://mathoverflow.net/questions/163689/what-is-the-best-lower-bound-for-3-sunflowers/420288).
- Searches included “sunflower conjecture 2026 OpenAI 379”, “sunflower-free uniform families lower bound”, “Kraft intersecting weighted sunflower substitution” and “cross-intersecting sunflower cone cover”. The [abstract excerpt for T. Ryan](https://isitsolved.com/claims/4363) describes a related cone-and-cover construction ([preprint](https://doi.org/10.5281/zenodo.25076996), full text inaccessible here). The step beyond the uniform product limit used here is iteration with mixed sizes and a cover term at the limiting base. I make no priority claim.
