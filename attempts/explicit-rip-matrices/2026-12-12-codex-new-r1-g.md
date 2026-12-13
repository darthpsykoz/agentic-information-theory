---
problem: explicit-rip-matrices
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

Kümmerle and Mixon (KM, November 2026) already clear the requested $0.51$ exponent. I sharpen their estimate (16) for the same matrices, obtaining fixed-distortion sparsity $\Omega(m^{2/3}/\log m)$ at $n\asymp m\log m$, or $\Omega(m^{0.51})$ at $n\asymp m^{1+47/300}$. The exact $2/3$ endpoint remains out of reach here.

## Approach

Count contacts between unequal sets directly. A pencil meeting both sets at least three times admits a second-moment estimate on each side. The other pencils cost only a first moment after subdividing the larger set. Keeping these terms separate through the spectral estimate prevents the redundancy and logarithmic losses from multiplying.

## Claims

1. **[proved]** For KM's real frame $\Phi_T$ with prime $p\equiv3\pmod4$, $1\le L=|T|\le p$, $m=(p-1)(p^2+1)$ and $Lp^3$ columns, uniformly for $1\le k\le p^2$,
   $$
   \delta_k(\Phi_T)\lesssim \frac{\sqrt{k(L+\log(2k))}}p+\frac{k}{p^2}.
   $$
   KM (16) gives $L\sqrt{k}\log(2k)/p+k/p^2$ up to an absolute factor.
2. **[proved]** Both tradeoffs in the Summary hold for deterministic polynomial-time families indexed by every positive integer $n$, with $\delta=1/2$ and rational entries.

## Details

**1.** Use KM (13), (15) and Lemma 7. The columns are indexed by $(c,N(c)+t)$ for $c\in\mathbb F_p^3$ identified linearly with $\mathbb F_{p^3}$, field norm $N$, and $t\in T\subseteq\mathbb F_p$. Join distinct points if their difference zeros $Q(x,y,z,r)=x^2+y^2+z^2-r^2$. Each edge belongs to one isotropic affine line (pencil). Lines and plane conics meet the selected set in at most $3L$ and $6L$ points respectively. The Gram matrix is $I-\mu A+\nu\bar A$ for adjacency $A$ and complement adjacency $\bar A$, with $\mu\asymp1/p$, $\nu\asymp1/p^2$.

Any three distinct selected points have at most $6L$ common neighbors. For noncollinear points, subtracting the three translated quadratic equations in pairs gives two independent affine conditions. On the resulting plane the remaining quadratic has nonzero quadratic part since $Q$ has Witt index one. For collinear points, vanishing at three parameters forces the whole line into the neighbor's translated cone. Its direction and the displacement to the neighbor are orthogonal isotropic vectors, hence dependent by the same Witt index.

For $U$ of size $s\le p^2$, put $r_P=|P\cap U|$. We need
$$
\sum_{r_P\ge2}r_P\lesssim s^{3/2}+Ls,\qquad
\sum_{r_P\ge3}r_P^2\lesssim \sqrt L\,s^{3/2}.
$$
These follow by dyadic summation up to $3L$ from Zahl's Theorem 1.8 ($O((s/h)^{3/2})$ pencils of occupancy at least $h\ge3$) and the following two-point count. I also give a derivation using only the part of Zahl stated in KM.

For the number of pencils with $r_P\ge2$, apply KM Theorem 6 for $s\ge9$. Unless there are complementary conics each holding at least $\sqrt s$ points, the count is $O(s^{3/2})$. Otherwise remove the $t\ge\sqrt s$ points on one such conic $C$. Each outside vertex sees at most two points of $C$ unless it sees all of $C$. Indeed, subtract the cone equation for a fixed point of the complementary conic from the vertex's cone equation. The difference is affine linear on the plane of $C$, and a line meets this irreducible conic in at most two points (Zahl, Example 1.5 and Remark 1.7). At most $6L$ vertices see all by the triple bound. Thus at most $2s+6Lt+t^2$ edges disappear, costing $O(t(\sqrt s+L))$ pencils since $t\le6L$. Repeat with the current size until the ordinary bound applies or fewer than nine points remain. The removed sizes sum to at most the initial size, giving $O(s^{3/2}+Ls)$ pencils.

For the alternative derivation, assume $s\ge L$ (otherwise both moments follow by counting pairs). Split each translate into chunks of size at most $\lceil s/L\rceil$, at most $2L$ chunks altogether. Each pair of chunks, including repeats, spans $O((s/L)^{3/2})$ edges by the two-point count with at most two translates and at most six points per pencil. Summing gives the second moment since $r^2\le4\binom r2$ for $r\ge2$.

For dyadic $8\le h\le3L$, retain chunks independently with probability $1/h$. Each pencil of occupancy at least $h$ hits at least $h/3$ chunks, so survives with two points with constant probability (split those chunks into two nearly equal groups and hit both). If $D$ chunks survive, the two-point count bounds surviving pencils by $O((Ds/L)^{3/2}+D^2s/L)$ since at most $D$ translates occur. As $\mathbb E D^2\lesssim (L/h)^2$, the original tail count is $O((s/h)^{3/2}+Ls/h^2)$. Multiplying by $2h$ and summing dyadically, with smaller occupancies handled by the two-point count, gives the first moment.

For $X,Y$ in a common support of size at most $k$, write $a=|X|\le b=|Y|$, $a\ge1$. Count ordered adjacent pairs $E(X,Y)$, allowing overlapping sets. On pencils meeting each side at least three times, Cauchy–Schwarz and the second estimate give at most $O(\sqrt L(ab)^{3/4})$ pairs. For the rest, partition $Y$ into $\lceil b/a\rceil$ pieces of size at most $a$. On each pencil contributing to a piece, one multiplicity is at most two, so the pair count is at most twice the pencil occupancy in the union of $X$ and the piece. The first estimate gives $O(b\sqrt a+Lb)$ in total.

Independently, for $d_y=|X\cap N_A(y)|$ with $N_A(y)$ the neighbors of $y$, the triple bound gives $\sum_{y\in Y}\binom{d_y}{3}\le6L\binom a3$. Hölder on degrees at least three gives $E(X,Y)\lesssim b+L^{1/3}ab^{2/3}$. Combining with $E\le ab$ yields
$$
\frac{E(X,Y)}{\sqrt{ab}}\lesssim
\sqrt b+\sqrt L(ab)^{1/4}
+\min\{\sqrt{ab},L\sqrt{b/a},L^{1/3}\sqrt a\,b^{1/6}\}.
$$

Sort the absolute coordinates of a unit vector on the support in decreasing order. Use blocks of ranks $a,\ldots,2a-1$ for dyadic $a\le k$, truncating the last block. The displayed bound also works with nominal sizes by using the unnormalized estimates with size upper bounds before dividing. If $u_a$ is $\sqrt a$ times the first coordinate magnitude in a block, then $\sum u_a^2\le3$ by charging each block after the first to the preceding block. Thus the adjacency quadratic form in absolute value is bounded by the quadratic form on $u$ of the symmetric array of displayed bounds, up to an absolute factor.

Its squared Frobenius norm is $O(k\log(2k)+Lk)$. Indeed, for each fixed dyadic $b$, summing the squares of the first two terms over dyadic $a\le b$ costs $O(b\log(2b)+Lb)$. For the minimum, if $b\le L$, sum $ab$ to get $O(b^2)$. Otherwise sum $\min(L^2 b/a,L^{2/3}a b^{1/3})$ by splitting at $a=L^{2/3}b^{1/3}$, giving $O(L^{4/3}b^{2/3})=O(Lb)$. Summing over $b$ proves the assertion. The operator norm is at most the Frobenius norm of this array. The complement costs at most $k$ by row sums, proving Claim 1.

**2.** Take either $L(p)=\lceil\log_2 p\rceil$ or $L(p)=\lceil p^{47/100}\rceil$, and the first $L(p)$ residues for $T$. Choose the smallest allowed prime with $p^3L(p)\ge n$ and retain the first $n$ columns in lexicographic order. The prime number theorem modulo four gives an allowed prime in $[x,2x]$ for large $x$, so $n\asymp p^3L(p)$ by taking $x$ the least integer with $x^3 L(x)\ge n$. In both cases $m=o(n)$. Claim 1 gives distortion at most $1/4$ for $k=\lfloor c p^2/L(p)\rfloor$ with sufficiently small absolute $c>0$ for large $p$. The second choice gives $p^{2-0.47}=p^{1.53}\asymp m^{0.51}$.

Trial division and integer comparisons suffice for the search. Use KM §4.3, footnotes 4–5 (rational elimination, square roots and a lexicographically chosen irreducible cubic). Round each retained entry to a dyadic within $1/(100mn)$, giving perturbation norm at most $1/100$ by Frobenius. The resulting sparse norm ratios lie between $\sqrt{3/4}-0.01$ and $\sqrt{5/4}+0.01$, sufficient after squaring. All operations take polynomial time in $n$. For small sizes one can always take sparsity one since the original columns are unit vectors.

## Verification

First attempt. The directory was absent, the problem was open and `lean_status: pending`. There is no frozen statement to compare or verify. I used the written real, uniform RIP question and checked the overlapping-block count, the triple bound including collinear triples, the dyadic crossover and the all-$n$ truncation. No numerical evidence or independent verification is claimed.

## Dead ends

At $k\asymp p^2$ the estimate still loses $\sqrt{L+\log p}$. A hereditary $O(s^{3/2})$ edge bound alone cannot universally remove the logarithm (Cai–Zeng–Zhang). KM Proposition 10 rules out $k\gg p^2$ with $k/p^2\to\infty$ for these subframes at fixed distortion below one, but leaves small constant multiples possible. Neither that endpoint nor near-linear sparsity is established here.

## References

- No earlier attempt filenames. Repository searches for restricted isometry, explicit RIP, Kümmerle and elliptic affine polar graphs found only `problems/explicit-rip-matrices.md` among problems, attempts, hypotheses and Lean files.
- Kümmerle and Mixon, [Explicit restricted isometries](https://arxiv.org/pdf/2611.14475), v1, Theorems 1 and 4, §§3–5 including (16) and Proposition 10.
- Zahl, [Sphere tangencies, line incidences, and Lie's line-sphere correspondence](https://arxiv.org/pdf/2002.11677), §§1 and 3, especially Theorem 1.8.
- Cai, Zeng and Zhang, [Sharp Bounds for Guiduli-Type Hereditary Spectral Problems](https://arxiv.org/abs/2606.08913), abstract at exponent $3/2$.
- Bennett, Martin, O'Bryant and Rechnitzer, [Explicit bounds for primes in arithmetic progressions](https://arxiv.org/abs/1802.00085), fixed-modulus estimates with $q=4$.
- Web searches covered 2026 explicit RIP breakthroughs, Kümmerle–Mixon follow-ups on logarithmic losses and polynomial aspect ratios, rich pencils and hereditary spectral bounds. I found no matching combined estimate. The comparison is to KM (16), with no priority claim.
