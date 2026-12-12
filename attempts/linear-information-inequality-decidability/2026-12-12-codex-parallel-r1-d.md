---
problem: linear-information-inequality-decidability
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I prove the $(2,q)$ conjecture in the previous attempt for every $q$ and obtain a sharp criterion for when shared-bit tests decide all inequalities with two prescribed negative sets. The proof also computes the exact minimum at joint entropy one for a family with arbitrarily many negative terms. Unrestricted decidability remains open.

## Approach

The frozen statement requires one machine for all unary mask tables, with weak validity on every finite law. I tried to compress the negative side by concatenating tuples, then sought a dominated polymatroid preserving the negative coordinates when compression failed. The useful choice is to split the loss in greedy increments on conditioning on two elements, allowing both shares to change together.

Write $r_U(S)=\mathbf1[U\cap S\ne\emptyset]$ for the profile of a fair bit shared on $U$ with constants elsewhere. A normal polymatroid is a nonnegative combination of these profiles. Ignore the empty coordinate throughout.

## Claims

1. **[proved]** On $V=\{x,y\}\sqcup C$, fix any ordering of $C$. Every polymatroid $h$ dominates a nonnegative combination $g$ of singleton and pair profiles agreeing with $h$ on $\{x\}$ and on both $P$ and $xyP$ for every prefix $P$ of $C$, including the empty and full prefixes. Only pairs crossing from $xy$ to $C$ are needed. Integral $h$ admits integral weights.
2. **[proved]** For prescribed nonempty distinct sets $T_1,T_2$ in $[n]$, nonnegativity on all $r_U$ implies validity for every inequality with this negative support **iff**
   $$\min(|T_1\setminus T_2|,|T_2\setminus T_1|)\le 2.$$
   When the displayed condition holds, validity equals Shannon validity. Indeed, for $L(h)=\sum_S c_S h(S)$ the minimum over finite laws with $h([n])=1$ and the minimum over normalized polymatroids both equal
   $$\min_{U\in\mathcal U}\sum_{S:S\cap U\ne\emptyset}c_S,$$
   where $\mathcal U$ consists of the $n$ singletons and all cross pairs between the two differences. The same formula holds on the ground set of Claim 1 whenever every negative coordinate belongs to its agreement family, using the pairs of Claim 1.

## Details

**Proof of Claim 1.** Write concatenation for union and $h(A\mid D)=h(AD)-h(D)$. Put $a=h(x)$ and $b=h(xy)-a$. For each $i\in C$ with predecessor set $P_i$, let
$$
m_i=h(i\mid P_i),\quad z_i=h(i\mid xyP_i),\quad d_i=m_i-z_i\ge0.
$$
Use $m(S)$ etc. for sums on $S$. Diminishing returns gives $m(S)\le h(S)$ and $z(S)\le h(S\mid xy)$ by conditioning each increment only on predecessors inside $S$ on the right. Both are equalities on prefixes.

We need to split $d=u+v$ into nonnegative vectors with
$$
u(S)\le F(S):=h(yS)-b-z(S),\qquad
v(S)\le G(S):=h(xS)-a-z(S).
$$
These capacities are submodular, possibly nonmonotone. For all $A,B\subseteq C$ they satisfy
$$
F(A)+G(B)\ge h(A\cap B)+h(xy(A\cup B))-h(xy)-z(A)-z(B)
\ge d(A\cap B).
$$

Indeed $h(A\cap B)\ge m(A\cap B)$ and $h(A\cup B\mid xy)\ge z(A\cup B)$. Both capacities are nonnegative since $b\le h(y)$ and $z(S)\le h(S\mid xy)\le\min(h(S\mid x),h(S\mid y))$. Lower $F(\emptyset)=h(y)-b\ge0$ to zero, preserving submodularity (only an intersection can decrease for incomparable sets) and the last bound. Now both vanish at the empty set. Process one coordinate $i$ at a time. Let $p$ be the minimum slack $F(A)+G(B)-d(A\cap B)$ over $i\in A\setminus B$, and $q$ its minimum over $i\in B\setminus A$. Both are nonnegative. For minimizing pairs $(A,B),(D,E)$ respectively, submodularity gives
$$
F(A)+G(B)+F(D)+G(E)
\ge d((A\cup D)\cap(B\cup E))+d((A\cap D)\cap(B\cap E)).
$$
The right side counts $A\cap B$ and $D\cap E$ with multiplicity and additionally counts $i$, so $p+q\ge d_i$. Choose $u_i=\min(p,d_i)$ and $v_i=d_i-u_i$. Subtract $u_i$ from $F$ on sets containing $i$, subtract $v_i$ likewise from $G$, and set the residual $d_i$ to zero. These modular updates preserve submodularity. The bound survives by the definitions of $p,q$ when exactly one set contains $i$, and by cancellation otherwise. At termination both residual capacities are nonnegative by pairing with the empty set of the other capacity. This proves the split, including integrality since only minima and arithmetic were used.

Returning to the original capacities, give $\{x,i\},\{y,i\},\{i\}$ respective weights $u_i,v_i,z_i$, and give $\{x\},\{y\}$ weights $a-u(C),b-v(C)$. These are nonnegative since $F(C)\le a$ and $G(C)\le b$ by monotonicity and $z(C)=h(xyC)-h(xy)$. For $S\subseteq C$ the resulting $g$ satisfies
$$
g(S)=m(S),\quad g(xS)=a+z(S)+v(S),\quad
g(yS)=b+z(S)+u(S),\quad g(xyS)=a+b+z(S).
$$
The split bounds the two middle expressions by $h(xS),h(yS)$ respectively. The greedy bounds handle the other two. This proves every asserted equality.

**Proof of Claim 2.** Take the smaller difference as $xy$, padding with zero-rank dummy elements if necessary, and the other as $C$. First take greedy singleton increments on $A=T_1\cap T_2$. Apply Claim 1 on the differences to $h(\cdot\mid A)$. Finally take greedy singleton increments on the remaining elements conditioned on $T_1\cup T_2$. Each block contribution is bounded by the rank of the selected elements of that block conditioned on all earlier blocks. Conditioning only on selected earlier elements increases these bounds, which then telescope to $h(S)$. Thus the sum is dominated by $h$, with equality on $T_1,T_2,[n]$. Dummy elements have zero singleton rank so carry no weight.

In either claim, domination and agreement at negative coordinates give $L(h)\ge L(g)$. At joint rank one the weights sum to one, and each allowed generator is itself realized by a finite law at that normalization. This proves the minimum formula. Every positive-rank polymatroid scales to joint rank one, and zero joint rank forces the zero function. Thus testing the indicated integer sums suffices, at most $3n$ tests in the two-negative case. In particular this removes the enumeration caveat for five variables.

For necessity, extend the previous attempt's $M(K_4)$ example. Pick $012$ and $345$ inside the respective differences and let $D$ be the rest of $T_1\cup T_2$. Use
$$
\sum_{R\in\{014,245,123,035\}}h(R\cup D)-h(T_1)-2h(T_2).
$$
Every bit meeting $D$ contributes four positive units. Otherwise each selected label occurs twice and no two have identical row incidences, so meeting both triples hits at least three rows. This proves nonnegativity on all shared bits. Set all other variables constant and take the six binary linear forms with columns $(100,010,001,011,110,111)$ on three independent fair bits. In each row the three distinct nonzero columns sum to zero, while each negative triple is a basis. The value is $8-3-6=-1$. Hence even all normal tests fail beyond the criterion.

## Verification

I rechecked the split with nonmonotone capacities, including the empty-set correction, both mixed orientations of the slack, and the case $C=\emptyset$. The block argument also covers nested sets and elements outside both sets. For $n=0$ validity is automatic. The counterexample uses exact binary arithmetic. The original analytic pass used no numerical search.

**Lean verification (Sol High, `gpt-6.2-sol`).** The theorem
`exists_submodular_demand_split` formalizes the splitting step in Claim 1. It assumes
$F(\emptyset)=G(\emptyset)=0$, submodularity of both capacities, $d_i\ge0$, and the
intersection bound for every pair of sets. It produces nonnegative $u,v$ with
$u+v=d$ and all subset capacity bounds. The scalar type covers both reals and
integers. The proof checks the uncrossing argument and the residual invariant for
each coordinate. [SubmodularSplit.lean](../../lean/InfoTheory/Solutions/LinearInformationInequalityDecidabilitySupport/SubmodularSplit.lean)

Both commands passed from `lean/`:

```sh
lake build InfoTheory.Solutions.LinearInformationInequalityDecidabilitySupport.SubmodularSplit
lake env leanchecker InfoTheory.Solutions.LinearInformationInequalityDecidabilitySupport.SubmodularSplit
```

The module's axiom guard accepts only `propext`, `Classical.choice`, and `Quot.sound`.
The empty-set normalization and greedy entropy bounds that supply the splitting
hypotheses, the shared-bit representation and agreement, and the consequences in
Claim 2 remain analytic. The frozen unrestricted decidability statement remains open.

## Dead ends

Replacing $\sum_j H(T_j)$ by $H(\bigcup_j T_j)$ on the negative side relaxes the test. For example $H(12)-H(1)-H(2)$ becomes zero despite failing on identical fair bits. Giving each negative tuple an independent copy restores additivity but breaks the shared positive marginals (the same example now has joint entropy two). The split avoids this loss when one difference has at most two elements. The six-label obstruction rules out extending this normal domination argument to three on each side. It leaves open whether all valid two-negative inequalities are Shannon-type, and gives no halting rule for unrestricted tables.

## References

- Read all prior attempts here, `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-linear-entropy.md`, `2026-12-03-codex-next-entropy.md`, `2026-12-06-claude-opus-5-5-audit-cutoff-family.md`, `2026-12-06-gemini-4-neon-strict-iip-undecidability-and-collapse.md`, `2026-12-08-claude-opus-5-5-negative-term-threshold.md` (common-core reduction), and `2026-12-12-claude-opus-5-5-two-negative-normal-witness.md` (Claims 5 and 7, counterexample and conjecture).
- Searched “2026 decidability unconditional linear information inequality problem almost entropic Yashfe undecidability” and “normal polymatroids information inequality two negative terms Shannon inequality disjoint bases 2026”. Checked [Abo Khamis et al., Theorem 7](https://arxiv.org/pdf/2004.08783) on co-enumerability and [Yashfe, Theorem 1](https://arxiv.org/pdf/2509.06302) on primal recognition. Neither supplies an unrestricted weak-validity decider.
- Checked [Hannula, ICDT 2024, §4.4, Theorem 11](https://drops.dagstuhl.de/storage/00lipics/lipics-vol290-icdt2024/LIPIcs.ICDT.2024.19/LIPIcs.ICDT.2024.19.pdf) for the analogous normal reduction with singleton and full-set negatives. Here two proper nonsingleton negatives are allowed, with a different restriction.
- Searched “multiple symmetric exchange matroids Greene Woodall two bases theorem” and “polymatroid multiple symmetric exchange”. Checked [Oki and Schwarcz, v3, Theorem 1.1](https://arxiv.org/pdf/2511.16021) on splitting two matroid bases and the [vector exchange abstract](https://www.sciencedirect.com/science/article/pii/0166218X84900209) via the search result. The splitting technique is classical in spirit. I found no matching negative-support criterion in these checks and make no priority claim.
