---
problem: shannon-capacity-random-graphs
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For $G\sim G(n,1/2)$ and $L=\log_2 n$, I obtain $\alpha(G^{\boxtimes 2})=(4+o(1))L^2$ with high probability, sharpening the problem file's order bound. Near equality forces almost all words to use only $O(L)$ letters in one common coordinate, with the constant depending on the allowed loss. Alon's unrestricted conjecture remains open.

## Approach

I tried to partition each coordinate alphabet into about $2L$ cliques. This works uniformly on alphabets of size $O(L)$, but a code can use many more letters. In the square a maximal matching gives small row and column sets jointly meeting every word. I count the missing edges forced when words outside these sets compete for the same pair of cliques.

## Claims

1. **[proved]** For fixed $M,\epsilon>0$, with high probability every set of at most $ML$ vertices partitions into at most $(2+\epsilon)L$ cliques of size bounded solely in terms of $M,\epsilon$.
2. **[proved]** With high probability $\alpha(G^{\boxtimes 2})=(1+o(1))\alpha(G)^2=(4+o(1))L^2$. For every $\rho>0$ there are $\gamma>0$ and $M<\infty$ such that with high probability every independent set of size at least $(4-\gamma)L^2$ in the square has all but $\rho L^2$ words covered by at most $ML$ rows or by at most $ML$ columns.
3. **[proved]** For fixed $M,\epsilon>0$, with high probability simultaneously for all $k\ge1$, every independent code using at most $ML$ letters in each of all but at most two coordinates has size at most $((2+\epsilon)L)^k$.

## Details

**Common counting estimate.** Fix $D,T<\infty$ and $0\le d<1/2$. On $v\le DL$ vertices mark a union of at most $T$ rectangles of unordered pairs (pairs between two subsets, omitting loops, allowing overlap). With high probability, uniformly whenever the marked pairs have edge density at most $d$, their number $m$ satisfies
$$
(1-h_2(d))m\le vL+L^{3/2}, \tag{*}
$$
where $h_2$ is binary entropy. There are at most $n^v 2^{2Tv}$ choices and the binomial tail is at most $2^{-(1-h_2(d))m}$ by the entropy bound. Sum over $v$. We use finitely many fixed parameter choices per accuracy.

**Claim 1.** Take $M\ge3$, $0<\epsilon<1$. Sets of size at most $2L$ use singletons. For a larger set apply the equitable regularity lemma with parameter $\eta$ and lower bound $t_0$ on the number $t$ of parts. Write $s$ for the smallest part size, so sizes are $s$ or $s+1$. Join two parts in an auxiliary graph if their density is below $d$ or they are irregular.

On any $u$ parts with $us\ge L$, the number $e$ of auxiliary edges satisfies
$$
e s^2\le \frac{u(s+1)L+L^{3/2}}{1-h_2(d)}+\eta t^2 s^2 .
$$
Apply (*) to the low-density pairs with $T$ the square of the regularity bound. Thus $2es/u\le (2/(1-h_2(d))+2\eta M^2+o(1))L$. For $us<L$ the trivial bound is $L$. Choose $d>0$ small and $\eta$ sufficiently small so all these bounds are at most $(2+\epsilon/4)L$. Minimum-degree deletion and reverse greedy coloring use at most $(2+\epsilon/4)L/s+1$ colors.

Split each color into groups of at most $b$ parts, increasing the count by at most $t/b$. In each group greedily remove transversal cliques until some part has fewer than $\tau s$ vertices left. While all have at least that many, choose one vertex per part in turn, keeping at least a $d/2$ fraction of each later candidate set at each step. Regularity excludes at most $2\eta(s+1)$ choices per later part, so this works for $\eta$ sufficiently small compared with $\tau(d/2)^b/b$. Each group costs at most $s+1$ cliques plus singletons for at most $\tau s+1$ leftovers per part. The total is at most
$$
(2+\epsilon/4)L+s+ts/b+t(\tau s+2).
$$
Choose $t_0,b$ large and $\tau$ small so $M(1/t_0+1/b+\tau)<\epsilon/2$, then choose $\eta$ as above. Since $t$ is bounded independently of $n$, this proves the claim.

**Claim 2, initial cover.** Call two letters compatible if equal or adjacent. Different words must have an incompatible coordinate. In a matching of words (both projections injective), one can greedily retain at least a third with pairwise disjoint letter sets, since each word meets at most two others. For $m$ such retained words the pair tests use disjoint edge bits and each succeeds with probability at most $3/4$, even with repeated letters inside a word. For $m=\lceil12L\rceil$, $n^{2m}(3/4)^{\binom m2}=o(1)$. Hence the rows and columns of a maximal matching give sets $R_0,C_0$ of at most $40L$ letters each jointly meeting every word. Each fiber has size at most $\alpha(G)\le3L$ with high probability by (*) applied to a putative independent set of size $\lceil3L\rceil$. Thus the code has at most $240L^2$ words.

**Repeated use of outside letters.** Fix $0<a<1/4$ and $M\ge40$. Suppose $|C|\le ML$. Consider independent sets $A_i$ outside $C$ of sizes $aL\le x_i\le3L$, each partitioned into at most $b$ pieces for a fixed constant $b$. For each piece $P$ let $D_P\subseteq C$ have no edges to $P$. Write $w_i=x_i^{-1}\sum_P |P||D_P|$ summing over its pieces. There exists $\delta=\delta(M,a)>0$ such that, uniformly with high probability, if each outside letter occurs in at most $\delta L$ sets, fewer than $aL$ indices violate
$$
x_i/2+w_i\le (1+a)L. \tag{1}
$$
Indeed a violation forces $\binom{x_i}2+x_i w_i\ge x_iL+(a^2/2)L^2$ missing edges for large $n$. Choose an integer $t>4(M+1)/a^2$. From at least $aL$ violations greedily take $t$, trimming previously used letters. At each step at most $3tL$ letters were used, hence some remaining violation loses at most $6t\delta L/a$ letters by averaging. Choose $\delta$ so $(3+M)6t\delta/a<a^2/4$. Each deletion loses at most $(3+M)L$ constraints. The trimmed sets of sizes $x'_i$ therefore force more than $\sum_i x'_i L+ML^2+L^{3/2}$ distinct missing edges for large $n$. Their internal pairs and piece-to-$C$ pairs are disjoint across indices. This contradicts (*) with $d=0$, $D=M+3t$, $T=t(1+b)$.

**Choosing the sets.** Enlarge $R_0,C_0$ so outside multiplicities satisfy the preceding bound after discarding at most $aL^2$ words. To avoid circular constants start at $z_0=1$, put $M_j=40+240/z_j$, and take $z_{j+1}=\min(z_j/2,\delta(M_j,a))$. Across both axes the total of the original letter multiplicities is at most $480L^2$. Among $\lceil481/a\rceil$ successive bands $(z_{j+1}L,z_jL]$ some band has total at most $aL^2$. Discard words touching it and add all letters of multiplicity above $z_jL$ to the respective covers $R,C$. Now both sizes are at most $M_j L$, and every remaining outside multiplicity is at most $z_{j+1}L$. Apply Claim 1 with $\epsilon=a$ to both covers, padding the two partitions with empty classes to $q=\lceil(2+2a)L\rceil$. All $M_j$ and clique size bounds are fixed before sampling $G$.

**Counting the words.** The core $R\times C$ has at most one word per pair of clique classes. For row class $i$, let $A_i$ consist of the columns outside $C$ used by its words. They are distinct and independent since the rows are compatible. Partition by actual row $r$, writing $P_r$ for the piece and taking $D_{P_r}$ to be all columns in $C$ incompatible with every member of $P_r$. Define $B_j$, pieces $Q_c$, and forbidden rows symmetrically for column class $j$. Omit outside words in classes with $|A_i|$ or respectively $|B_j|$ below $aL$ or violating (1). This costs at most $2qaL+6aL^2$ words. Let $I,J$ count the remaining active row and column classes.

For active $i$ let $f_{ij}$ be the probability that $D_{P_r}$ meets column class $j$ when $r$ is sampled with weight $|P_r|/x_i$. Set it to zero for inactive $i$. Define $g_{ij}$ by the transposed rule. Then $\sum_j f_{ij}\le w_i$ for active $i$. If a core word occupies cell $(i,j)$, then $f_{ij}=1$ whenever $i$ is active, and likewise for $g_{ij}$ when $j$ is active. Moreover, for both classes active,
$$
f_{ij}+g_{ij}\ge1 .
$$
Indeed for any nonempty pieces $P_r,Q_c$, either $c$ is incompatible with all of $P_r$ or $r$ is incompatible with all of $Q_c$. Otherwise compatible choices $y\in P_r$ with $c$ and $x\in Q_c$ with $r$ make $(r,y),(x,c)$ confusable. Average over independent choices of the two pieces.

By (1) the outside words total at most $q(I+J)-2\sum_{ij}(f_{ij}+g_{ij})$. After adding the core, a cell with both classes active contributes at most $-2$ beyond $q(I+J)$, even if occupied, and one with just one active contributes at most zero. Thus the retained size is at most
$$
q(I+J)-2IJ+(q-I)(q-J)=q^2-IJ .
$$
Restoring losses gives at most $(4+25a)L^2-IJ$ for large $n$. Let $a$ tend to zero and use the Cartesian square of a maximum independent set for the lower bound, with the classical random clique estimate applied to the complement. For stability, size at least $(4-a)L^2$ implies $\min(I,J)\le\sqrt{26a}L$. The smaller active side contributes at most $3\sqrt{26a}L^2$ outside words. The opposite cover meets all other retained words. Taking $a$ sufficiently small for $\rho$, $\gamma=a$ and $M=\max_j M_j$ over the finite list proves the assertion.

**Claim 3.** Partition each restricted coordinate as in Claim 1. Within each tuple of classes, projection to the remaining coordinates is injective and independent. Apply Claim 2 for two remaining coordinates, the ordinary independence bound for one, and the singleton bound for none. The same graph events work at every length.

## Verification

The problem is open with `lean_status: pending`. There is no frozen statement to compare or verify. I used the written supremum over all positive lengths. I checked letter overlap across axes, repeated outside letters before trimming, and occupied cells with two active classes. The two applications of (1) need no independence from each other. This is an unformalized argument.

## Dead ends

For unrestricted length $k$, a maximal coordinatewise injective subcode gives a cover on $k$ axes. Even granting small alphabets for that cover, summing the $k$ separate fiber bounds loses a factor $k$ per induction step. Also the disjoint-letter pair test can fail with probability only $2^{-k}$ for words with $k$ distinct letters each. In the square the two outside pieces can be combined freely to test compatibility. With additional coordinates, compatible choices on two axes can still be separated elsewhere. Neither the logarithmic conjecture nor either proposed asymptotic improvement for unrestricted capacity follows.

## References

- No earlier attempt in this directory. Related files checked include `problems/shannon-capacity-complement-product.md` and, under `attempts/sperner-capacity-directed-graphs/`, `2026-12-03-codex-scheduled.md` (matching and fibers), `2026-12-06-codex-scheduled.md` (injective projections), `2026-12-06-gemini-4-neon-spectral-barriers-sparse-fooling.md` (complement barrier), and `2026-12-12-codex-parallel-r1-c.md` (concentration).
- N. Alon, [The Shannon Capacity of a Union](https://www.cs.tau.ac.il/~nogaa/PDFS/shann3.pdf), §5, Conjecture 5.1. N. Alon and E. Lubetzky, [The Shannon capacity of a graph and the independence numbers of its powers](https://web.math.princeton.edu/~nalon/PDFS/eyall.pdf), filtering argument and §4 on late jumps.
- N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf), published 2026, p. 2787, open issue 6.
- B. Bollobás and P. Erdős, [Cliques in random graphs](https://combinatorica.hu/~p_erdos/1976-05.pdf), pp. 419–421. M. Simonovits and E. Szemerédi, [survey](https://www.renyi.hu/~miki/SimSzemSurvey.pdf), Definition 5.1 and Theorem 5.3.
- Web searches on 2026-12-12 included “Shannon capacity random graphs Alon conjecture 2026”, “strong square independence number Shannon capacity Erdős Rényi”, “strong powers random graph fixed powers” and “local chromatic random graphs small subgraphs”. I found no sharp square asymptotic in the sources checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
