---
problem: common-information-exact-vs-wyner
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

If one positive cell belongs to exactly one inclusion-maximal support rectangle, finite attainment reduces to one letter, even when $G>C_W$. This rules out every positive nonproduct table. For two independent erasures of a uniform $q$-ary symbol, $q\ge3$, the gap $G>C_W$ is strict throughout the interior and attainment holds exactly when both erasure probabilities are at most $1/q$.

## Approach

The frozen Lean statement asks for universal finite attainment, already disproved in 2026-11-26-gemini-4-neon.md. Yu's Theorems 1–2 give the single-letter rate. I pursued the remaining attainment question from 2026-12-07-claude-opus-5-5-general-wyner-chain.md. Its touching condition becomes useful once every optimal transport component has maximal support. A cell unique to a maximal rectangle then forces entire rows and columns of a block decomposition.

## Claims

1. **[proved]** If a finite law $P$ has such a cell and $Q$ is any finite law, then $G_1(Q\otimes P)=G(Q\otimes P)$ implies $G_1(Q)=G(Q)$. Thus $P$ attains at some finite length iff $G_1(P)=G(P)$. For full support this occurs iff $P$ is product.
2. **[proved]** Let $X,Y$ independently erase the same uniform symbol in $[q]$ with respective probabilities $s,t\in(0,1)$, $q\ge2$. Then $G>C_W$. Finite attainment is equivalent to $G=\ln q$. For $q\ge3$ it is equivalent to $\max(s,t)\le1/q$. A scalar feasibility criterion below also covers $q=2$.

## Details

**1. Equality and removal of one factor.** Use nats. For a target $M$ write
$$
 F_M(a,b)=\max_{\pi\in\mathcal C(a,b)} E_\pi[-\ln M]-H(a)-H(b).
$$
Yu gives $G(M)=\Gamma(M)$, the minimum average $F_M$ over product mixtures of $M$. Only rectangles inside the support matter. The minimum exists by compactness of the convex hull of the product-law and cost pairs. On each of finitely many supported rectangles transport is continuous, since changing a marginal by total variation $\delta$ moves at most $\delta$ mass by coupling the old and new marginal while keeping the other fixed.

There is a table $d$ on the support with $E_M d=\Gamma(M)$ and $E_{a\otimes b}d\le F_M(a,b)$ for every supported product. Indeed, keep the cost $-\ln M$ fixed and vary the mixture target on the support simplex. The resulting convex function is finite by singleton mixtures, so has a supporting affine minorant at the relative interior point $M$. Every active atom of any optimum gives equality. Its rectangle is maximal, since adding mass $\epsilon$ on an admissible new row by scaling the old row law by $1-\epsilon$ changes transport and the affine term by $O(\epsilon)$ while increasing entropy by $\epsilon\ln(1/\epsilon)+O(\epsilon)$. Likewise for columns.

If $G_1(M)=G(M)$ take a minimizing finite label by Kumar–Li–El Gamal, Proposition 5 and compactness. For each positive weight $\lambda$ and atom $a\otimes b$, the pointwise inequality $\lambda a b\le M$ gives $F_M(a,b)\le-\ln\lambda$. Equality of the averages forces optimality and equality atom by atom. A maximizing coupling is therefore supported on cells where $\lambda ab=M$, equivalently cells covered only by this label. In particular each row and each column of its rectangle has such a cell.

Take $M=Q\otimes P$, writing cells as $((x,u),(y,v))$. Each maximal rectangle factors into maximal rectangles of the two supports, by projecting and taking the Cartesian hull. Let $(u_0,v_0)$ belong only to $R=U\times V$ among maximal rectangles of $P$. Then $V$ is the whole neighborhood of $u_0$ and $U$ that of $v_0$, by extending the corresponding stars to maximal rectangles.

Let $S$ consist of labels with second rectangle $R$. Every label whose second rectangle contains row $u_0$ lies in $S$. Indeed take a uniquely covered cell $((x,u_0),(y,v))$ of that label. A label covering $((x,u_0),(y,v_0))$ has second rectangle $R$ and thus covers the original cell, proving the assertion. The same holds for column $v_0$.

Fix $w\in S$ with word marginals $A(x,u),B(y,v)$. For each supported $x$ there is a $y$ such that $(x,y)$ is covered only by $w$ among the first rectangles in $S$, by projecting a uniquely covered cell in row $(x,u_0)$. For this pair, **every** cell with second coordinate $(u_0,v)$ or $(u,v_0)$ in $R$ is unique globally by the preceding paragraph. Taking ratios to the cell with $(u_0,v_0)$ gives
$$
 \frac{A(x,u)}{A(x,u_0)}=\frac{P(u,v_0)}{P(u_0,v_0)},\qquad
 \frac{B(y,v)}{B(y,v_0)}=\frac{P(u_0,v)}{P(u_0,v_0)}.
$$
Using unique columns as well covers every supported $y$. Hence throughout $S$ the marginals factor as $a_w\otimes r,b_w\otimes l$ with the same $r=P_{X|Y=v_0}$ and $l=P_{Y|X=u_0}$ for the second source.

Writing $m=\sum_{w\in S}\lambda_w>0$, the slice at $(u_0,v_0)$ now gives $Q=\sum_{w\in S}(\lambda_w/m)a_w\otimes b_w$. Its label entropy $h$ must equal $G(Q)$. Indeed $h\ge G_1(Q)\ge G(Q)$. If $h>G(Q)$, some $k$ admits a label for $Q^{\otimes k}$ of entropy $h'<kh$. In $k$ independent copies of the original simulator, replace just the labels in $S^k$ by this fresh label, retaining the local independent laws $r^{\otimes k},l^{\otimes k}$. This preserves the conditional target on that event by the factorization above. Using disjoint label sets inside and outside, the entropy drops by $m^k(kh-h')>0$ by the chain rule, contradicting $H(W)=G(M)$. This also works for $m=1$. Hence $G_1(Q)=G(Q)$.

Apply it successively to powers, using $G(P^{\otimes n})=nG(P)$ by Yu. Repetition supplies the converse. With full support the only maximal rectangle is the entire table, so uniqueness forces a single label. Product laws attain zero.

**2. Two erasures.** Write $*$ for erasure and $L=\ln q$. The maximal rectangles are $\{i,*\}^2$ for $i\in[q]$ and the full erasure row and column. Each $(i,i)$ belongs only to its square. Any $\Gamma$ optimum must use a full square there. On that square the target odds ratio is $q$, so the independent coupling can be strictly improved for transport by shifting a small amount from the diagonal to the off-diagonal. Averaging gives $G>I(W;X,Y)\ge C_W$ for this optimum.

By Claim 1 it suffices to test one letter. In an attaining mixture neither star can have a unique cell, since the forced squares cover everything. There is exactly one label per square. On its three cells other than $(*,*)$ its weighted product equals the target, so rank one forces the remaining entry to be $st/q$. Thus the weights are $1/q$ and the atom erasure marginals are $s,t$. This hidden-symbol mixture always exists, proving the equivalence to $G=L$.

On a square with trial erasure marginals $a,b\in[0,1]$ the cost is
$$
 F=L+D(a\|s)+D(b\|t)-L(a+b-1)_+,
$$
where $D$ is binary relative entropy. Indeed only the double erasure has target mass $q$ times its weighted product mass, and its minimum coupling probability is $(a+b-1)_+$.

If $G=L$ the hidden-symbol mixture is optimal. Average the supporting table $d$ from Claim 1 over simultaneous symbol permutations. Its expectation on a square is bilinear-affine in $a,b$, equals $L$ at $s,t$, and is bounded above by $L+D(a\|s)+D(b\|t)$. Hence both first derivatives vanish there. With $u,v$ the two erasure indicators, this means $d=L+k(u-s)(v-t)$ on the entire support for some real $k$, by evaluating at the four corners. Testing the conditional law on the erasure row gives $L\le-\ln s$ since $E[v\mid u=1]=t$. Similarly $L\le-\ln t$.

Conversely the exact test is existence of $k$ satisfying
$$
\begin{aligned}
 k(a-s)(b-t)+L(a+b-1)_+ &\le D(a\|s)+D(b\|t) &&(0\le a,b\le1),\\
 qs\,E e^{k(1-s)(V-t)} &\le1 &&(V\sim\mathrm{Bern}(t)),\\
 qt\,E e^{k(1-t)(U-s)} &\le1 &&(U\sim\mathrm{Bern}(s)).
\end{aligned}
$$
These are exactly the square and two star minorant inequalities. On a star, $F$ is relative entropy to the normalized restriction minus log star mass, so exponential tilting gives the displayed tests. The table has target mean $L$ by independence of erasures, proving sufficiency.

For $s,t\le1/q$ and $q\ge3$, take $k=0$. The stars pass. For $a+b>1$, the binary tilt bound $D(a\|s)\ge La-\ln(1+(q-1)s)$ and its analogue for $b$ suffice because $(2-1/q)^2\le q$ for integers $q\ge3$. For $a+b\le1$ use nonnegativity. This proves the threshold including equality.

## Verification

I checked the finite-label infima in Core/SourceCoding.lean and the positive blocklength quantifier in CommonInformationExactVsWyner.lean. The slice proof uses uniqueness only among active rectangles and explicitly excludes intruders on both anchor lines. It assumes no independence across letters given a label. For $q=2$ the tilt estimate at $s=t=1/2$ fails ($9/4>2$), so I retain the scalar test. A sure erasure gives a product law, and zero erasure on one side gives a one-sided erasure source. Neither endpoint is used in Claim 2. The complete claims remain unverified in Lean.

Sol High (gpt-6.2-sol, 2026-12-12) formalized the anchor-line step of Claim 1 in
[`AnchorIncidence.lean`](../../lean/InfoTheory/Solutions/CommonInformationExactVsWynerSupport/AnchorIncidence.lean).
`anchor_neighborhoods` identifies both sides of the unique maximal rectangle through the anchor cell. Given a component cover with the stated exclusive cells in each component row and column, `anchor_lines` proves that every component meeting either anchor line has that second rectangle.

The support module passed `lake build` and `lake env leanchecker` with target
`InfoTheory.Solutions.CommonInformationExactVsWynerSupport.AnchorIncidence`.
`#print axioms` reported no dependencies for the two theorems and the rectangle predicate.

## Dead ends

Conditioning at an arbitrary cell leaves competing second rectangles whose other rows or columns may differ. Projected unique cells can then lose uniqueness and the ratios above need not hold. I have no general reduction for $G>C_W$ when every positive cell belongs to multiple maximal rectangles. In particular I cannot exclude first attainment at length greater than one in that class.

The formal route still needs a bridge from the operational infimum in `exactCommonInfo` to the attained transport optimum. That bridge and its equality case would justify maximal support and an exclusive cell in each row and column of the optimal components. The checked geometry takes those properties as hypotheses. The draft extending that geometry to the component probability ratios was removed before kernel replay. The probability ratios and the replacement entropy comparison remain analytic steps.

## References

- Read 2026-11-26-gemini-4-neon.md, 2026-12-02-codex-open-quantum.md, 2026-12-03-codex-scheduled.md (and its checker), 2026-12-03-codex-attack-exact-common-info.md and 2026-12-07-claude-opus-5-5-general-wyner-chain.md. The third treats stars, the fourth proves strict rate separation on positive nonproducts, and the fifth identifies the touching obstruction.
- [Yu, September 2026, v1](https://arxiv.org/html/2609.24120v1), equations (5)–(9), Theorems 1–2 and opposite-order gluing statement. [Yu–Tan, author PDF](https://arxiv.org/pdf/1810.00295), Theorem 1 and (38)–(41). [Kumar–Li–El Gamal, author PDF](https://arxiv.org/pdf/1402.0062), Proposition 5, Appendix D and Lemma 2.
- Checked the [Mergen preprint](https://www.gokhanmergen.com/agentic-information-theory/papers/exact-common-information-nonattainment.pdf) abstract and p. 3 chain comparison and the [Vellambi–Kliewer Allerton abstract](https://ieeexplore.ieee.org/document/7852255/) on equality classes. Searched “exact common information” with “finite blocklength attainment”, “full support”, “maximal rectangles”, “double erasure” and “independent erasures”. I did not locate the factor-removal implication or this two-erasure threshold in the material checked. This is a limited search.
