---
problem: graph-entropy-splitting-deficit
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

For odd $n\ge5$, $\Delta(C_n)=\log_2(n/(n-1))$ and $\delta^*=0$.
The values already follow from Simonyi's Theorem 6 and Gerke–McDiarmid's
Proposition 3.2. I give a direct proof, a sharp bound at fixed least vertex
probability, the least concave majorant of the deficit, and all maximizing
laws for imperfect h-perfect graphs.

## Approach

Write $F_G(p)=H(G,p)+H(\bar G,p)-H(p)$, with logs in bits. Simonyi identifies
$\max_p F_G(p)=\log\operatorname{imp}(G)$. Gerke and McDiarmid give
$\operatorname{imp}(G)=n/(n-1)$ for minimally imperfect graphs of order $n$.
Odd holes qualify since deleting any vertex leaves a path. Keeping the
inequality for each deletion separately gives information lost in the maximum.

## Claims

1. **[proved]** For $n=2k+1$, $k\ge2$, the uniform law uniquely maximizes
   $F_{C_n}$, giving $\log(n/(n-1))$, in particular $\log(5/4)$ for $C_5$.
   The infimum over imperfect graphs is zero and is unattained.
2. **[proved]** For $0\le m\le1/n$,
   $$\max_{\min_i p_i=m} F_{C_n}(p)=h_2(m)-m\log(n-1),$$
   where $h_2$ is binary entropy. With $c=1/(n-1)$, the least concave
   majorant on the probability simplex is
   $$B(p)=\inf_{q_i>0,\ \sum q_i=1,\ q_i\le c}\sum_i p_i\log(c/q_i).$$
3. **[proved]** In an h-perfect graph with shortest odd hole length $g$,
   the maximizers are exactly mixtures of uniform laws on shortest odd holes
   whose positive-weight union induces a triangle-free graph. The maximum
   is the known $\log(g/(g-1))$.

## Details

**Common formula.** Let $S(G)$ be the convex hull of independent-set indicators,
and $Q(G)$ the nonnegative vectors summing to at most one on each clique.
The CKLMS identities (Lemma 3.1 and Corollary 2.4) give
$$H(G,p)=\min_{a\in S(G)}\sum_i p_i\log(1/a_i)
=H(p)+\max_{y\in Q(\bar G)}\sum_i p_i\log y_i.$$
Indeed the first formula follows by minimizing the average conditional
relative entropy of $W|X=i$ to a free reference law on independent sets.
For fixed channel the best reference is the output law. For fixed reference
the best conditional law is its restriction to sets containing $i$, normalized,
at cost $-\log a_i$ for inclusion probability $a_i$ (infinite if $a_i=0$).
The second formula uses that $Q(\bar G)$ is the antiblocker of $S(G)$,
since cliques of $\bar G$ are independent sets of $G$. Omit zero-mass terms.
Thus with $z_i=x_i y_i$,
$$F_G(p)=\max_{x\in Q(G),\,y\in Q(\bar G)}\sum_i p_i\log(z_i/p_i). \tag{*}$$
The compact domains contain strictly positive vectors and the objective
is upper semicontinuous with $\log 0=-\infty$. For any pair with $Z=\sum z_i>0$
the objective equals $\log Z-D(p\Vert z/Z)$.

**1.** On deleting any $j$ from $C_n$, the remaining $x_i$ are inclusion
probabilities of an independent set of the path. With one uniform $U$ on
$[0,1]$, take vertices on one side when $U<x_i$ and on the other when
$U>1-x_i$. Edge constraints prevent conflicts. Its $y$-weight is at most
one, hence $\sum_{i\ne j}z_i\le1$. Summing gives $Z\le nc$, with equality
only if every deletion is tight, forcing every $z_i=c$. This is feasible
with $x_i=1/2$, $y_i=1/k$ since the clique and independence numbers are
$2,k$. Now (*) gives the value and uniqueness. Odd holes are imperfect
and the values tend to zero. Every graph has $F_G=0$ at point masses,
and CKLMS perfect-graph splitting excludes attainment of zero as the
maximum for an imperfect graph.

**2.** For any $q$ in the infimum, mix the deletion inequalities with probabilities $1-q_i/c$,
which sum to one. This gives $\sum q_i z_i\le c$. Jensen applied to
$\sum p_i\log(q_i z_i/p_i)$ gives $F_{C_n}(p)\le B(p)$.
Conversely the constant product $z_i=c$ gives $F_{C_n}(p)\ge H(p)+\log c$.
Thus equality holds throughout when $\max p_i\le c$, by taking $q=p$
(or approaching it from the uniform law). With $p_j=m$, take $q_j=m$
and all other $q_i=(1-m)c$, again by a limit if needed. The upper bound
becomes $h_2(m)+m\log c$ and is attained at $p=q$.

The infimum of affine functions $B$ is concave. If $p$ has a zero,
the preceding upper bound gives $B(p)\le0$, and the corresponding deletion
gives $F_{C_n}(p)=0$ by perfect splitting on the path. Otherwise choose
$0<t\le1$ with $\sum_i\min(p_i/t,c)=1$ by continuity (the limit at zero
is $nc>1$). Put $q_i=\min(p_i/t,c)$. Then $p=tq+(p-tq)$, where the
remainder is nonnegative and supported where $q_i=c$. Every concave
majorant dominates $tF_{C_n}(q)$ at $p$ by decomposing the remainder into
point masses. But
$$tF_{C_n}(q)=t\sum_i q_i\log(c/q_i)=\sum_i p_i\log(c/q_i)\ge B(p),$$
proving minimality.

**3.** By definition, h-perfection describes $S(G)$ by nonnegativity
and inequalities $a\cdot b\le1$ with rows $b$ the clique indicators and
$2\mathbf1_C/(|C|-1)$ for odd holes $C$. Thus each $y\in Q(\bar G)$
is dominated by a convex combination of rows. Indeed maximizing $a\cdot y$
over $S(G)$ gives at most one, so LP duality supplies a covering combination
of cost at most one, which can be padded to one.

For $x\in Q(G)$, clique rows give $x\cdot b\le1$, and summing edge
inequalities on a hole gives $x\cdot b\le |C|/(|C|-1)\le g/(g-1)$.
Equality at the latter bound forces a shortest hole and every edge tight,
hence $x_i=1/2$ there by odd parity. Consequently equality for $Z=x\cdot y$
requires only shortest holes in the combination, with no slack wherever
$x_i>0$. Their union must be triangle-free by the clique constraints.
Normalizing the products then gives exactly the stated mixture. Conversely
take $x$ equal to half the union indicator and $y$ the corresponding mixture
of hole rows. Any clique meets the union in at most two vertices and
any independent set meets each such hole in at most $(g-1)/2$ vertices.
Thus both vectors are feasible, $Z=g/(g-1)$, and (*) gives equality for
the mixture law. A single shortest hole always works.

## Verification

First attempt. The problem was open with `lean_status: pending` and no frozen
Lean statement. This is a mathematical solution to the written question
only, without formal verification. I checked the complement orientation in
(*), the zero-support limit, the pentagon, and equality in the deletion and
clique constraints. The triangle is excluded since its clique number is three.
The two requested values are settled by prior work. The separate Kneser
and random-graph questions are outside this result.

## Dead ends

Symmetrizing by assuming concavity fails even for $F=F_{C_5}$. Take
$p=(1/2,1/8,1/8,1/8,1/8)=\frac23 q+\frac13 e_0$ with
$q=(1/4,3/16,3/16,3/16,3/16)$. Concavity would give at least
$\frac23 F(q)=\frac12\log(4/3)$. Yet in both graphs
$a=(2,1,1,1,1)/3$ is feasible by averaging the two independent pairs
through vertex zero and the pair of its neighbors. The first entropy formula
gives $F(p)\le\log(9/8)<\frac12\log(4/3)$.

## References

- No prior filename for this problem. The related
  `attempts/graph-entropy-subadditivity/2026-11-27-gemini-4-neon.md`
  concerns edge union and different entropy parameters.
- [Csiszár et al., Entropy splitting for antiblocking corners and perfect graphs](https://lovasz.web.elte.hu/morepapers/ent.pdf),
  author copy, Corollary 2.4, Lemmas 3.1–3.2 and Theorem 1.2.
- [Simonyi, Perfect graphs and graph entropy. An updated survey](https://www.renyi.hu/~simonyi/perfhgp.pdf),
  §4.2, Theorems 5–6 and proof of Theorem 6.
- [Gerke and McDiarmid, Graph Imperfection](https://ora.ox.ac.uk/objects/uuid%3Aa708faa7-8287-484f-9ecb-23cd3e154d2f/files/md828e164ffc5c7219ff864cfe847b83f),
  journal PDF (2001), Propositions 3.2 and 3.9 for the two maximum values via Simonyi.
- [Boreland, doctoral thesis](https://pure.qub.ac.uk/files/202938372/PhD_finalsubmission.pdf),
  Propositions 1.3.17 and 1.3.22 characterize equality in the individual
  entropy lower bounds and imply the formula on $\max p_i\le c$.
- [Deylam Salehi and Malak (2025)](https://pmc.ncbi.nlm.nih.gov/articles/PMC12295830/),
  §4, Proposition 5 bounds a single cycle entropy via colorings.
  Searches combined “graph entropy” with “imperfection ratio”, “odd cycles”
  and “nonuniform”, “concave envelope”, and “h-perfect” with “maximizers”.
  I did not locate the constrained maximum, concave majorant or mixture
  characterization in these sources. No priority claim.
