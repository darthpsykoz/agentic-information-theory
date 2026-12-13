---
problem: mr-lrc-field-size
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For $a=1,h=3,r=4$ I get $6g-5\le q^*(4g,4,3,1)\le g\exp(O(\sqrt{\log g}))$ for $g\ge2$. This extends the near-linear exponent of Gopi–Guruswami–Yekhanin (GGY) from groups of three to four. Whether a linear field suffices remains open.

## Approach

After local elimination, a group of four gives six projective edge directions of an affine tetrahedron. Its four triangular faces require four collinear triples. Lift a single GGY additive triple through a quotient of order-two kernel to get precisely this incidence pattern, then use projective duality to recover the columns.

## Claims

1. **[proved]** For every sufficiently large prime power $q$, there are $(4g,4,3,1)$ MR-LRCs over $\mathbb F_q$ for all $1\le g\le q\exp(-C\sqrt{\log q})$ with an absolute $C$.
2. **[proved]** For $g\ge2$, $r\ge3$, $a=1$, $h=3$, excluding $(g,r)=(2,3)$, one has $q\ge (g-2)\binom r2+3r-6$, strengthened to $6g-5$ for $r=4$.
3. **[proved]** For $a=1,h=3,r\ge3$, if all edge directions are injectively labelled in one abelian group of size $O(q)$ with collinearity of distinct points equivalent to zero sum, then $g=o(q)$ as $q\to\infty$. For $r\ge5$ such labels are impossible even within one group if the labelling group has at most four elements killed by doubling.

## Details

**Local elimination.** Use all-ones local rows. This is also necessary up to column scaling for $g\ge2,r\ge3$ whenever the other groups can absorb all three extras. Indeed, erasing a singleton with zero local entry would leave a zero row in a square required minor.

Write the global columns of a group as $v_i$. Subtract one erased pivot from the other erased columns in each group. The remaining three differences must be independent. Thus a four-erasure group requires affine independence of its four vertices. A triple and a pair require that the line of the triangle's three projective directions $[v_i-v_j]$ miss every direction of the other group. Three pairs require no collinear triple from three groups. These cases suffice. For $g\ge3$ or $r\ge4$ with $g\ge2$, all directions are distinct within a group by triangle independence and (for disjoint edges) affine independence, and across groups by the triple-and-pair condition.

**Proof of Claim 1.** Use a cyclic group $D$ of even order $2M\asymp q$ embedded as projective points with collinearity equivalent to zero sum for distinct labels.

- For odd $q$ use $\mathbb F_q^\times$ written additively in exponents. Map $t$ in multiplicative notation to $[1:t:t^2-1/t]$. A nonvertical line gives $t^3-mt^2-bt-1=0$, so three distinct parameters are collinear exactly when their product is one.
- For even $q$, Waterhouse, Theorem 4.1, permits trace one, giving a smooth Weierstrass cubic with $q$ rational points including the origin. This abelian 2-group is cyclic. Indeed inversion sends $(x,y)$ to $(x,y+a_1x+a_3)$, with $a_1,a_3$ not both zero by smoothness (otherwise both partials vanish somewhere on the affine curve over the algebraic closure). There is at most one affine fixed point since squaring is bijective. The usual chord law gives the required incidence.

Identify the quotient by the order-two subgroup $\{0,T\}$ with $\mathbb Z/M$. Take $N=\lfloor M/200\rfloor$ and a three-term-progression-free $S\subseteq[1,N]$ of size at least $N\exp(-O(\sqrt{\log N}))$ by Behrend's bound (GGY, Theorem 6.5). For each $s\in S$ use
\[
10N+s,\qquad 30N+s,\qquad -40N-2s.
\]
The three ranges are disjoint modulo $M$. Even allowing repetitions, a zero sum of three displayed labels uses one of each with the same $s$. Indeed the absolute sum is below $M$, the perturbations total at most $6N$ in magnitude, and only one of each offset sums to zero. Then $s_1+s_2=2s_3$ forces equality.

Lift each triple to $A,B,C$ summing to zero in $D$ by adjusting the last lift. Take both lifts of each label. The only collinear triples use one of each with an even number of $T$ shifts within one group. The four triples define four distinct lines, any two sharing exactly one point and no three concurrent (each pair shares a different point). In particular no such line contains a point of another group.

Write their line equations as linear forms $f_1,\ldots,f_4$ on $\mathbb F_q^3$. Any three are independent, so rescale by the nonzero coefficients of their dependence to make $\sum_i f_i=0$. Take $v_4=0$ and $v_1,v_2,v_3$ dual to $f_1,f_2,f_3$. Then $[v_i-v_j]$ is the intersection of the two lines indexed by the complementary pair, since both forms annihilate the difference. The vertices are affinely independent and each face gives one of the four lines. Local elimination proves MR, including for a single group. Discard surplus groups as needed. Taking the next power of two above $g\exp(K\sqrt{\log g})$ for sufficiently large $K$ gives the asserted upper bound.

**Proof of Claim 2.** Put $B=\binom r2$. Through each direction $P$ there are at least $r-2$ distinct face lines from triangles on its edge (distinct by four-vertex independence). Call this count $b=r-2$. In counting lines to the $(g-1)B$ external points, a line with $k,l>0$ points of two groups contains no third group. Over all its points it loses $k(l-1)+l(k-1)$ from repetitions, at most $k(k-1)+l(l-1)$ by $(k-l)^2\ge0$. Each ordered same-group pair charged here must have disjoint edges, since face lines miss external groups. Each is charged on just one line. Thus the total loss is at most $gB\binom{r-2}2$. Averaging over $gB$ points gives
\[
q+1\ge b+(g-1)B-\binom{r-2}2,
\]
giving the general bound. For $r=4$ this gives $q\ge6g-6$. Equality is impossible since $6g-6$ is divisible by both two and three. This proves the extra unit without assuming that opposite-edge lines miss external points.

**Proof of Claim 3.** It suffices to consider $g\to\infty$ for the asymptotic assertion. Choose a fixed triangle in each group, with labels $x_i,y_i,z_i$. In the product of the three corresponding label sets, precisely the $g$ diagonal triples sum to zero by local elimination. For ambient order $L\ge3g$, this is $O(L)=o(L^2)$, so Green's arithmetic removal lemma removes all solutions by deleting $o(L)$ elements. The solutions are disjoint, forcing $g=o(L)$ and hence $g=o(q)$.

On five vertices let $u_i$ be the four labels incident to vertex zero. The remaining edges have labels $-u_i-u_j$. Each triangle avoiding zero forces $2(u_i+u_j+u_k)=0$, so all four $u_i$ lie in one coset of the doubling kernel. If that kernel has size at most four, four distinct labels must exhaust a coset of the Klein four-group. Complementary pairs then have equal sums, contradicting distinct edge labels.

## Verification

First attempt. The directory was absent and the problem open. The file `problems/mr-lrc-field-size.md` has `lean_status: pending`, so no frozen statement was available. I checked against its square-minor definition, including all three partitions of the extra erasures. The exception $(g,r)=(2,3)$ matters. Over $\mathbb F_2$ take the five checks $x_i+x_{i+1}=0$ for $1\le i\le5$, using the first and last as local rows. The kernel is the repetition code, so every five erasures are correctable, despite $2<3g-3$. No formal verification or numerical evidence is claimed.

## Dead ends

A positive-density zero-sum construction would give linear field size, but Claim 3 rules it out even for three vertices. The five-vertex obstruction also prevents repeating the lift on the same cubic. General configurations need not have additive labels. The exact linear-versus-superlinear question and the general growth law remain unresolved.

## References

- No earlier attempt for this problem. The related `attempts/higher-order-mds-field-size/2026-12-12-codex-new-r1-e.md` concerns a different secant nonconcurrence condition.
- [Gopalan–Huang–Jenkins–Yekhanin](https://arxiv.org/pdf/1307.4150), Theorem 17 and §4 asymptotics, $O(g^{3/2})$ for fixed group size (their locality is $r-1$). Claim 1 improves this exponent for four.
- [GGY](https://arxiv.org/pdf/1710.10322), §6, especially Lemma 6.3 and Theorems 6.4–6.5, for the three-coordinate matching and progression-free input.
- [Waterhouse](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf), Theorem 4.1. [Král’, Serra and Vena](https://arxiv.org/pdf/0804.4847), Theorem 1 (Green).
- Checked [Martínez-Peñas–Lalitha](https://arxiv.org/pdf/2505.24573), Table 1 and the $t=1$ specialization, and [Brakensiek–Guruswami](https://arxiv.org/pdf/2602.22042), §§2, 4. Searches included “matching collinear triples”, “MR LRCs r = 4 h = 3 elliptic curve”, “PMDS three global parities” and “maximally recoverable three heavy parities 2026”. I found no four-coordinate near-linear bound there. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
