---
problem: shannon-capacity-union-product
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

A random restriction of the projective antiflag graph retains the optimal order of the one-use product gain with a much smaller independence budget on the partner. At rank three, varying the field gives at least $\Omega(k^{3/2}/\log k)$ product words against independence budget $k$ by a second restriction using a polarity. Neither argument bounds the partner's Shannon capacity.

## Approach

I first tried splitting a superexponential Ramsey coloring between two bounded-capacity factors. The label count below rules out that direct construction. I then asked how small a partner can already saturate the fractional-cover estimate from the December 7 attempt. The December 8 integer program permits restricting the antiflag graph to a sample. To control independent sets in the sample I count edges after grouping points by the number of selected hyperplanes.

## Claims

Write $R_{r,q}(k)$ for the maximum of $\alpha(G\boxtimes H)$ when $G$ has a matrix over $\mathbb F_q$ of rank at most $r$ with nonzero diagonal and zeros on distinct nonedges, and $\alpha(H)\le k$. Fix an integer $r\ge3$, with prime powers $q$ and positive integer budgets $k$.

1. **[proved]** For large $q$ and $k\ge C_r q^2(\log q)^2\log\log q$,
   $$
   R_{r,q}(k)\asymp_r k q^{r-2}/\log q .
   $$
   This attains the order of the fractional relaxation well below the $\asymp_r q^r\log q$ budget needed for the full unweighted antiflag diagonal.
2. **[proved]** As $k\to\infty$,
   $$
   \sup_q R_{r,q}(k)\gg_r k^{r/2}/(\log k)^{r-2}.
   $$
   Both lower bounds allow $\alpha(G)=\Theta(G)=r$. For $r=3$ this separates independence budgets from the $(1+o(1))k^{4/3}$ maximum under $\vartheta(H)\le k$ in `2026-12-12-codex-scheduled.md`.
3. **[proved]** In Steiner's Lemma 3.3 with recursion parameter zero, assign each color to one of two factors and give it one coordinate there, requiring all edges of that color to be distinguished in its coordinate. The factor assigned more colors (either in a tie) must have capacity at least $h^{1-o(1)}$, where $h$ is Steiner's parameter $H$.

## Details

**1. Antiflag edge count.** In $\mathrm{PG}(r-1,q)$ write $P$ for the point by hyperplane incidence matrix, $N=(q^r-1)/(q-1)$ for its order and $\rho=(q^{r-1}-1)/(q^r-1)$ for its density. Then $P=\rho J+B$, with $J$ all ones and $\|B\|=q^{(r-2)/2}=\sigma$ in Euclidean operator norm. Indeed $PP^T$ has diagonal $(q^{r-1}-1)/(q-1)$ and off-diagonal $(q^{r-2}-1)/(q-1)$, and $B$ kills constants on both sides. Also $\rho\ge1/(2q)$.

Use the graph $F$ on nonincident pairs $(x,a)$ with adjacency when both cross-incidences hold. For a subset of $m$ vertices let $X$ be its zero-one point by hyperplane matrix with row and column sums $u,v$. The number of ordered edges inside is
$$
 \operatorname{tr}((XP^T)^2)
 \ge \rho^2m^2-2\rho\sigma\|u\|_2\|v\|_2-\sigma^2m .
$$
Indeed the mixed term is $2\rho u^TBv$ and the last trace has absolute value at most $\|XB^T\|_F^2\le\sigma^2m$. No loop contributes. If positive row sums lie in $[a,ba)$ for $b\ge2$, each column sum is at most $m/a$, so $\|u\|_2\|v\|_2\le m\sqrt{bm}$. For $m\ge400 b q^r$ the displayed lower bound is at least $\rho^2m^2/2$.

Put $L=\log_2 q$ and $T=D_r q^r L$ with $D_r$ sufficiently large. For a remaining set of size $M\in[2^jT,2^{j+1}T)$, $j\ge0$, group its positive row sums into intervals $[b^i,b^{i+1})$ with $b=2^{j+1}$. There are at most $1+(r-1)L/(j+1)$ groups since a point misses $q^{r-1}$ hyperplanes. Also $j+1=O_r(L)$ since $|V(F)|=Nq^{r-1}$. The largest group by vertex count therefore has
$$
 m\gg_r M(j+1)/L,\qquad m\ge400 b q^r
$$
by choice of $D_r$. Its average degree shows that the whole remaining set has maximum degree $\gg_r M(j+1)/(q^2 L)$.

**Counting and sampling.** For each independent set, repeatedly examine a maximum-degree vertex of the remaining graph with fixed tie breaking. If it belongs to the set, record it and delete its closed neighborhood. Otherwise delete just that vertex. Stop below $T$. In range $j$ each recording deletes $\gg_r 2^jT(j+1)/(q^2L)$ vertices, hence there are $O_r(q^2 L/(j+1))$ recordings there. Summing gives $O_r(q^2L\log L)$ recordings. Their set determines the whole run by replay, hence also the final remainder. The union of recordings and remainder contains the independent set, has size at most $2T$ for large $q$, and there are at most $\exp(O_r(q^2 L^2\log L))$ such unions by counting subsets of the polynomial-size vertex set of the recording size or smaller.

Let $k_0=\lceil C_r q^2 L^2\log L\rceil$ and retain vertices independently with probability $k_0/(8T)$. Each union has expected sample count at most $k_0/4$, so the chance of at least $k_0$ hits is at most $(e/4)^{k_0}$ by the binomial bound. For large $C_r$ the union bound tends to zero. With probability tending to one the total sample size is at least half its mean by the variance bound. Thus the induced partner $H$ has $\alpha(H)\le k_0$ and order $\gg_r k_0 q^{r-2}/L$.

Take $G=\bar F$. Point-normal pairing fits it in rank $r$, and the coordinate axes with their dual hyperplanes form an independent $r$-set. Tensor powers of the matrix bound capacity by $r$. The sample diagonal is independent in the product. For $k\ge k_0$ take $\lfloor k/k_0\rfloor$ disjoint copies of the partner, reusing the first coordinates. This loses at most a factor two. The reverse bound follows from the fractional clique cover in `2026-12-07-codex-scheduled.md`, Claim 2, since over each first-factor clique a product code projects injectively to an independent set of $H$.

**2. Polarity restriction.** Use $q$ a power of two. Identify points with hyperplanes by the standard dot product and retain only nonisotropic points. This leaves $q^{r-1}$ points because $x\cdot x=(\sum_i x_i)^2$. Join orthogonal points to form $F'$. Again $G=\overline{F'}$ has rank certificate and independent axes of size $r$. For any $M$ retained points the ordered edge count is at least $\rho M^2-\sigma M$ by the same full incidence decomposition applied to their indicator. Above $T'=4q^{r/2}$ this gives maximum degree at least $M/(4q)$. The same recording procedure now needs $O_r(q\log q)$ recordings, since each reduces the remaining size by a factor at most $1-1/(4q)$. Thus there are $\exp(O_r(q\log^2 q))$ covering sets of size at most $2T'$. Sampling with probability $k'/(8T')$ for $k'=\lceil C'_r q\log^2 q\rceil$ gives independence at most $k'$ and order $\gg_r k' q^{r/2-1}$ as above. Choose the largest power of two with $k'\le k$. Then $q\asymp_r k/\log^2 k$ and $k'\asymp_r k$, proving the bound by the diagonal.

**3. Splitting the colors.** Steiner uses $d=ht$ colors and $n$ vertices with $\log n=(1-o(1))d\log h$ by Lemma 3.3 ($t=s\lceil\log h\rceil$ and $\log(h!)=h\log h-O(h)$). Invariant (i) gives a proper $(h+1)$-labeling for each color because the secondary palette has size one. If the larger group has $a\ge d/2$ coordinates, fix the labels of all other colors on a largest common fiber. Its size is at least $n/(h+1)^{d-a}$. Every pair there must be distinguished by the larger group, giving capacity at least $(n/(h+1)^{d-a})^{1/a}=h^{1-o(1)}$. This uses only the required edge separations, even if coordinates distinguish additional pairs.

## Verification

Analytic self-check only. The trace counts both directions, the last recording may cross a size boundary but is charged to its starting range, and both sampling probabilities tend to zero even at $r=3$. Repeated first symbols across copies cause no conflicts. No numerical or formal verification is claimed.

## Dead ends

The frozen Lean statement quantifies over every real threshold and nonempty finite alphabets and bounds the supremum over all positive lengths. Claim 3 excludes a direct use of the entire Ramsey coloring, leaving open restrictions or reassignment of individual edges. Claims 1–2 control only $\alpha(H)$. In Claim 1 the diagonal and the earlier exact antiflag theta formula even force $\vartheta(H)/k\gg_r q^{(r-2)/2}/\log q$ by multiplicativity of theta. This blocks a comparable theta certificate but gives no lower bound of that size on $\Theta(H)$. Uniform boundedness, including at three, remains open.

## References

I searched for bounded union capacity, multicolor Ramsey constructions, bounded minrank versus chromatic number, and independent sets in finite geometry via containers. I checked Alon's question, Lavi–Sason's comparison, Steiner's recursion and Mattheus–Verstraete's counting argument. The sampling method is standard. I did not find the row grouping estimate or these budget bounds in the sources checked. No priority claim.

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), §5.
- N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf), Theorem 7.2.
- R. Steiner, [Locally bipartite subgraphs via multicolor Ramsey numbers](https://arxiv.org/pdf/2608.02522), v2, §3.2, Lemma 3.3 and invariant (i).
- S. Mattheus and J. Verstraete, [The asymptotics of $r(4,t)$](https://arxiv.org/pdf/2306.04007), §4.1, Proposition 4.
- Earlier files read, in addition to the two cited above, were
  `2026-11-28-m7mdd77-capacity-two.md`,
  `2026-12-02-codex-open-codes.md`,
  `2026-12-02-codex-scheduled.md`,
  `2026-12-03-codex-attack-shannon-unions.md`,
  `2026-12-06-claude-opus-5-5-review-capacity-two.md`,
  `2026-12-06-codex-shannon-union-antiflag.md`,
  `2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md`,
  `2026-12-06-gemini-4-neon-audit.md`, and
  `2026-12-08-claude-opus-5-5-rank3-oneshot-ip.md`.
