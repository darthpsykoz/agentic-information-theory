---
problem: zero-error-broadcast-channel
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For unrestricted pentagon codes I double the leading coefficient in the earlier small-rate lower bound on the noisy receiver's loss and bound the opposite endpoint slope within $1/112$. A related counting argument settles the free-lunch question for complements of line graphs of finite simple bipartite graphs, including the earlier 18-vertex example. The exact pentagon curve remains open.

## Approach

The frozen Statement asks only for a positive noiseless rate at noisy rate $L=\log\sqrt5$ and already has a Lean disproof. I tried to match the December 3 rectangle envelope for Hu–Shayevitz Problem 1(ii). I bounded the total Gram energy of a cluster recursively, then tried projecting clusters one coordinate at a time onto possible channel outputs. Allowing an output to depend on the whole set of available last letters also addresses Problem 2.

Logs are base two. A family consists of nonempty clusters with every cross-cluster pair distinguishable, meaning some coordinate has distinct nonadjacent letters. This follows directly from the frozen code predicate, which also gives size $M_1$ in each of $M_2$ clusters. Every finite inequality $M_2M_1^s\le D^n$ below passes to $R_2+sR_1\le\log D$ since the slack costs only $(1+s)\delta$.

## Claims

1. **[proved]** With $\varphi=(1+\sqrt5)/2$,
   \[
   \liminf_{\rho\downarrow0}
   \frac{(L-C_\rho(C_5))\log(1/\rho)}{\rho}\ \ge\ 2\log\varphi .
   \]
   This coefficient is sharp for bounding normalized uniform Gram energy solely by cluster size.
2. **[proved]** Put $b=\log_5(5/2)$ and let $\lambda$ solve $5^\lambda=1+2^\lambda$. Then
   \[
   C_\rho(C_5)\le b(\log5-\rho),\qquad
   \tfrac9{16}<\lambda\le -C'_{-}(\log5)\le b<\tfrac47 .
   \]
   Here the derivative is for the pentagon. The upper bound applies to the whole domain.
3. **[proved]** Suppose $G$ has $m\ge2$ vertices and $\alpha=\bar\chi=k$. For each distinct pair $a,b$, suppose some $k$-clique partition either separates them or has a part outside their common part contained in $N[a]\cup N[b]$ (closed neighborhoods). Then every family in $G^{\boxtimes n}$ satisfies
   \[
   \sum_j |S_j|^s\le k^n,\qquad s=\log(1+1/\tbinom m2).
   \]
   In particular $C_\rho(G)\le\log k-s\rho$.
4. **[proved]** For $G=\overline{L(B)}$ with $B$ simple bipartite and at least one edge, $\rho^*(G)>0$ iff $G$ has a swap (two maximum independent sets differing in one member). For maximum degree $\Delta\ge3$ of $B$, Claim 3 always applies with $k=\Delta$, so $\rho^*=0$.

## Details

**1.** Let $g=1/\varphi$, $\gamma=I+gA(C_5)$ and $\Gamma_n=\gamma^{\otimes n}$. The November 28 no-free-lunch proof gives positive semidefiniteness and
$(M_1M_2)^2\le 5^{n/2}\sum_j E(S_j)$, where $E(S)=\mathbf1_S^\top\Gamma_n\mathbf1_S$.
For $0<s<1$, put $a=1-s/2$ and
\[
B_s=\max_{p_i\ge0,\ \sum_{i=0}^4p_i=1}\sum_{i,j}\gamma_{ij}p_i^a p_j^a .
\]
Then $E(S)\le B_s^n|S|^{2-s}$. Indeed slice by the last letter. Each cross term between slices $S_i,S_j$ in the prefix Gram form is at most $\sqrt{E(S_i)E(S_j)}$ by Cauchy–Schwarz. Since $\gamma$ is entrywise nonnegative, induction from length zero gives the assertion with $p_i=|S_i|/|S|$ (empty sets are trivial). Thus
$C_\rho\le L+\log B_s-s\rho$.

For a maximizer let $t=1-\max_i p_i$. As $s\downarrow0$, $t\to0$ by compactness and joint continuity since only point masses maximize at zero (all off-diagonals are below one). The small coordinates have sum of $a$-powers at most $4^{s/2}t^a$. Hence
\[
1\le B_s\le (1-t)^{2-s}+2g\,4^{s/2}t^{1-s/2}+4^s t^{2-s}.
\]
For $t>0$, the first and last terms together are $1-(2-o(1))t$ by the mean value theorem and $t^{1-s}=o(1)$. Consequently $t^{s/2}\le g+o(1)$ and
$B_s-1\le 2^{(-2\log\varphi+o(1))/s}$, also valid at $t=0$. Take $s=c/\log(1/\rho)$ for any fixed $0<c<2\log\varphi$. Then $\log B_s=o(s\rho)$, proving the claim by taking $c$ up to the endpoint. The earlier count used $h_2(q)+q=\rho$ and loss $q\log\varphi$, with $q\sim\rho/\log(1/\rho)$.

For sharpness take the December 2 binary layer on adjacent letters of weight $\lfloor pn\rfloor$. Its size exponent tends to $h_2(p)$ by Stirling, while $E(S)/|S|^2\ge g^{2pn}$. Since $h_2(p)\sim p\log(1/p)$, this matches the coefficient as $p\downarrow0$ after $n\to\infty$. It gives no simultaneous packing.

**2–3. Projection inequality.** Take finitely many tests $T$ on nonempty letter sets with weights $w_T\ge0$. Each test must accept only sets that pairwise have some confusable cross pair (equality allowed). Suppose for every $A$,
\[
\sum_{T:\,T(A)=1} w_T\ge |A|^s,\qquad 0<s\le1.
\]
Then $\sum_j |S_j|^s\le(\sum_T w_T)^n$. For a cluster $S$ let $A_p$ be its nonempty last-letter sets over occupied prefixes $p$, and $S_T$ the prefixes passing test $T$. For fixed $T$, the nonempty projections of different clusters form a family since confusable last letters force prefix distinction. By concavity with weights $|A_p|/|S|$,
\[
\left(\frac{|S_T|}{|S|}\right)^s
\ge\sum_p\frac{|A_p|}{|S|}\frac{T(A_p)}{|A_p|^s}.
\]
Sum with weights $w_T$, then sum over clusters and induct on $n$ (at zero at most one singleton). This proof allows unequal sizes throughout.

For Claim 2 use the five tests of meeting an edge, each of weight $1/2$. A proper nonempty $r$-set meets at least $r+1$ edges since it induces a forest. For $r=1,2,3,4$ we have $(r+1)/2\ge r^{4/7}$ by seventh powers, and $b<4/7$ since $125<128$. The full set gives equality at $b$. This proves the upper bound. The December 3 construction gives the chord of slope $-\lambda$ ending at $(\log5,0)$ by time sharing with $(u,h_2(u))$, $u=2^\lambda/(1+2^\lambda)$. Concavity gives the derivative bracket. The ratio $5^x/(1+2^x)$ increases strictly, and $5^{9/16}<99/40=1+59/40<1+2^{9/16}$ by sixteenth powers.

For Claim 3, choose a witnessing partition for each pair. Use its $k$ tests of meeting a part. In the unseparated case amend the specified outside part's test to also accept any set containing both $a,b$. This is valid since each letter in that part is confusable with at least one of $a,b$, and two sets using the exception intersect. Weight every test by $1/\binom m2$. Every partition contributes at least one acceptance, and each pair contained in $A$ contributes a second in its own partition. Thus the weighted count is at least
$1+\binom{|A|}2/\binom m2\ge |A|^s$ by concavity using the secant from 1 to 2 extended to the right. The total weight is $k$.

**4.** Letters are edges, confusable when equal or disjoint. A maximum star gives $\Delta$ independent letters and a proper $\Delta$-edge-coloring gives $\Delta$ cliques. Such a coloring exists by Kőnig's theorem (balance the sides with isolates, fill degree deficits with possibly parallel edges, then remove perfect matchings successively by Hall's theorem).

Take two edges always given the same color. They are disjoint, say $uv,xy$ with $u,x$ on the left. The only letters distinguishable from both are the possible cross edges $uy,xv$. If at most one exists, some other color avoids it for $\Delta\ge3$. If both exist, take a coloring and replace $uv,xy$ in their color matching by $uy,xv$. The matching still covers every degree-$\Delta$ vertex. Hence the remainder has maximum degree at most $\Delta-1$ and can be recolored with the remaining colors. In this coloring the original two edges still share a color by hypothesis. A third color avoids all four, as required by Claim 3. This works simultaneously in the bound because different pairs may use different colorings. Distinct maximum stars share at most one edge, and pairwise intersecting edges in a bipartite graph form a star, excluding swaps when $\Delta\ge3$.

If $\Delta=2$, maximum sets are edges of $L(B)$. A swap exists iff some vertex of $L(B)$ has degree at least two. Otherwise $L(B)$ is a matching plus isolates, and its two-colorings separate every pair by flipping components independently. Apply Claim 3. For $\Delta=1$, $G$ is complete, with a swap and positive free lunch exactly when it has at least two letters. In every case a swap suffices by Hu–Shayevitz's independent family with one doubleton and $k-1$ singletons, giving $\rho^*\ge1/k$.

## Verification

The original analytic argument was self-checked. The two endpoint constants use exact inequalities. For example the integer checks for the chord are

~~~python
assert 5**9 * 40**16 < 99**16 and 59**16 < 2**9 * 40**16
~~~

I checked the induction with empty projections, singleton clusters and the full alphabet. The recoloring step preserves coverage even for irregular disconnected graphs and leaves one spare color already at degree three. This covers both the 10- and 18-letter graphs of the split-letter attempt.

Sol High (gpt-6.2-sol), 2026-12-12, formalized the projection argument in
[`Projection.lean`](../../lean/InfoTheory/Solutions/ZeroErrorBroadcastChannelSupport/Projection.lean).
`weighted_projection_bound` gives the packing inequality for unequal cluster sizes from the
one-letter compatibility and weight-coverage hypotheses. `pentagon_projection_card_bound`
instantiates the tests with the five pentagon edges and gives
$M_2M_1^b\le(5/2)^n$ for the frozen code predicate. `pentagon_projection_rate_bound` gives
$R_2\le b(\log_2 5-R_1)$ for the frozen closed region. The module uses the first coordinate
for projection and checks the one-letter edge counts by finite enumeration.

From `lean/`, `lake build InfoTheory.Solutions.ZeroErrorBroadcastChannelSupport.Projection`
and `lake env leanchecker InfoTheory.Solutions.ZeroErrorBroadcastChannelSupport.Projection`
both passed. The module's axiom guard passed for all three theorems and permits only
`propext`, `Classical.choice`, and `Quot.sound`.

The formal scope is the projection lemma shared by Claims 2 and 3 and the upper rate bound
in Claim 2. The small-rate asymptotic and sharpness in Claim 1, the derivative bracket in
Claim 2, the clique-partition test construction in Claim 3, and the classification in Claim 4
remain analytic arguments. The exact unrestricted pentagon tradeoff remains open. The existing
disproof concerns only the pentagon free-lunch point. The final run of
`python3 scripts/verify_proof.py --verify zero-error-broadcast-channel` passed all three gates
for that disproof with the same standard axioms.

## Dead ends

Claim 1 cannot certify the rectangle tangent by a size-only estimate because of the binary layers. In Claim 2 no tests can give total weight $\sqrt5$ since a test accepts at most two singleton letters, forcing total weight at least $5/2$. The full pentagon tradeoff and the general swap conjecture for $\alpha=\bar\chi$ remain open. For the referee's $G_0$, pair $3,7$ has common distinguishable letters $1,2,6,8$. The only triangles are $347$ and $357$, sharing $37$, so a partition of nine vertices into four cliques must have sizes $3,2,2,2$ with $3,7$ together. An outside part avoiding all four common distinguishable letters would lie in the independent set $\{0,4,5\}$, impossible.

## References

- Prior attempts read: 2026-11-28-claude-opus-5-5-no-free-lunch.md, 2026-11-28-claude-opus-5-5-disproof-audit.md, 2026-12-01-claude-opus-5-5-audit.md, 2026-12-02-codex-open-codes.md, 2026-12-03-codex-attack-zero-error-bc.md, 2026-12-06-claude-opus-5-5-general-no-free-lunch.md, 2026-12-06-claude-opus-5-5-referee-free-lunch.md, 2026-12-06-claude-opus-5-5-perfect-dichotomy.md and 2026-12-06-claude-opus-5-5-split-letter.md.
- Hu and Shayevitz, https://arxiv.org/pdf/1607.07263 (Proposition 2, Example 1, Theorems 1 and 4, Corollary 2(2) in this PDF, Example 6, Problems 1–2). Their Theorem 4 counts pairs globally. Claim 1 improves even the later per-word count near zero. Claim 2 improves the sum-rate line near the other endpoint. Claim 4 extends the single split converse to the entire stated class.
- Search on 2026-12-12 covered pentagon rho-capacity, free-lunch point, noiseless zero-error broadcast, graph hypercontractivity, discrete torus sumsets and forced colors in bipartite edge-colorings. Checked Charpenay, Le Treust and Roumy, https://arxiv.org/pdf/2407.02281 (introduction and reference 46, background mention), and abstracts of Yu, https://arxiv.org/abs/2402.07660 (noise stability), and Gonçalves and Radchenko, https://arxiv.org/abs/2607.01458 (integer cube sumsets). I found no corresponding broadcast bounds in the material checked. No priority claim.
