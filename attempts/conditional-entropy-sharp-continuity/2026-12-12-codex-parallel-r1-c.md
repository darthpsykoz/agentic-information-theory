---
problem: conditional-entropy-sharp-continuity
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain exact formulas for the classical MI and CMI ball moduli at every smaller alphabet size. MI needs a finite list of polynomial roots, while CMI needs two scalar parameters and at most two conditioning letters. In particular the ternary MI formula extends from $1/7$ through $1/3$.

## Approach

The frozen statement covers only quantum conditional entropy for $d_A\ge2,d_B\ge1$ through trace distance $1-d_A^{-2}$. The existing solution ends with the proof via data processing, matching Berta et al., Theorem 1.1 at the actual distance. I address subproblem 2. After the December 6 diagonal compression, I use product reference measures twice, first to certify unequal-mass blocks and then to derive stationarity for equal masses.

## Claims

Use nats (divide by $\ln 2$ for bits), $d=\min(|X|,|Y|)\ge2$, radius $e\in[0,1]$, and TV at most $e$. Write $M,C$ for the MI and CMI moduli. Both vanish for $d=1$ or $e=0$.

1. **[proved]** For any $|Z|\ge2$,
   $$
   C(e)=\inf_{u,v\ge0}\{\ln[(d+u)(1+v)]-(1-e)\ln T\},
   \qquad T=\min_{1\le k\le d}(u+k)(v+1/k).
   $$
   Two letters suffice, with consecutive support sizes when two are needed.
2. **[proved]** For positive radii below MI saturation, $M(e)$ equals the maximum of the finite list in Details, requiring only real roots of degree at most five. At and above $1-m/d-(1-m/\sqrt d)^2$, $m=\lfloor\sqrt d\rfloor$, it equals $\ln d$. This also treats $|Z|=1$.
3. **[proved]** For $d=3$, $M(e)=2h(e)-e\ln2$ on $[0,1/3]$.

## Details

By `2026-12-06-codex-scheduled.md`, Claim 1, orient the gap and compress to $[d]^2$ with the first table diagonal in each block. This preserves block masses, weakly increases the signed gap and weakly decreases TV. Thus the problem uses ordinary entropy for the first table and MI for the second, weighted by their respective masses.

**1. Upper bound.** Put $U=d+u,V=1+v$. In a block let $p_i$ be the first diagonal entries and $Q$ the second table, of masses $P_0,Q_0$. Let $r,s$ be the two marginals of the normalized second table (arbitrary probability vectors if absent). We construct $1\le w_i\le T$ with
$$
\sum w_i=U,\qquad 1+\sum r_i s_i(T/w_i-1)\le V.
$$
For $u>0$ put $c=(T-1)/u\ge1/d$. Start at $t_i=\min(c,\sqrt{r_i s_i})$ and fill up to sum one without exceeding $c$, possible by Cauchy–Schwarz. Set $w_i=1+ut_i$. At clipped indices the multiplier $T/w_i-1$ vanishes. Elsewhere $r_i s_i\le t_i^2$. For $u=0$ use $w_i=1$ and any probability vector $t$ dominating the geometric means.

It remains to bound $\sum f(t_i)$ for $f(x)=x^2(T/(1+ux)-1)$. On the full simplex its maximum occurs at a uniform vector on some support. Indeed for two entries of sum $S$ and product $z$, their contribution for $u>0$ is
$$
\frac{T}{u^2}\left(uS-2+\frac{2+uS}{1+uS+u^2 z}\right)-S^2+2z.
$$
Strict convexity on $[0,S^2/4]$ excludes unequal positive entries at a maximum. For $u=0$ use $\sum t_i^2\le1$. The uniform value $T/(k+u)-1/k$ is at most $v$ by definition.

Gibbs' inequality applied to weights $w_i$ and to $r\otimes s$ with its diagonal multiplied by $T/w_i$ now gives
$$
P_0 H(p/P_0)-Q_0 I(Q/Q_0)
\le P_0\ln U+Q_0\ln V-\sum_i[p_i\ln w_i+Q_{ii}\ln(T/w_i)].
$$
Zero-mass terms are zero. Each bracket dominates $\min(p_i,Q_{ii})\ln T$. Summing gives the claimed upper bound since overlap is at least $1-e$.

**1. Attainment.** Write $D=1-e$. At zero radius let $u=v\to\infty$. For $e>0$ the objective dominates $e\ln(UV)$, hence attains its minimum. On $u=0,v>0$ the active index is $1$ and decreasing $v$ improves the objective. On $v=0,u>0$ similarly decrease $u$ (index $d$). At the origin the value is $\ln d$. It cannot minimize for
$$
D>D_*=\frac{d+m(m+1)}{d(2m+1)},
$$
since along $(u,v)=(m(m+1)t,t)$ the right derivative is $m(m+1)/d+1-D(2m+1)$, using $\min_k(k+m(m+1)/k)=2m+1$.

At an interior minimum, zero belongs to the convex hull of the active gradients of $\ln(UV)-D\ln[(u+k)(v+1/k)]$ (otherwise strict separation gives a common descent direction). Only one or two consecutive indices minimize $kv+u/k$ by strict convexity. Thus there are weights $\theta_k$ on these indices summing to one with
$$
\sum_k D\theta_k\frac{U}{u+k}=1,\qquad
\sum_k D\theta_k\frac{V}{v+1/k}=1.
$$
For each such flag give the two laws these respective summands as masses. The first normalized law is diagonal with weights $w_i/U$, where $w_i=1+u/k$ on the first $k$ letters and $1$ elsewhere. The second is uniform product on the first $k$ letters, with diagonal multiplied by $T/(1+u/k)=kv+1$, then divided by $V$. Its marginals are uniform there. Both unnormalized diagonals agree on those letters at $D\theta_k/k$. All other cells are disjoint. This realizes overlap $D$ and equality throughout.

For $D\le D_*$ use the same construction at $u=v=0,D=D_*$, with indices $m,m+1$. Choose $\theta$ so that the two mass sums are one. Explicitly choose first-law flag probabilities with mean of $k^2$ equal to $d$, and multiply each by $k^2/d$ for the second law. Their overlap is the first-law mean of $k/d$, equal to $D_*$ since $k^2=(2m+1)k-m(m+1)$. This attains $\ln d$.

**2. MI list.** Use the saturation threshold from `2026-11-27-gemini-4-neon.md`, Claim 5, with attainment by compression and compactness. For $0<e$ below it, take the following candidates for $1\le k<d$, writing $n=d-k$.

- Include $h(e)+(1-e)\ln k+e\ln n$ if $1-e\le1/k$. Take the diagonal law uniform within the two groups of sizes $k,n$ with masses $1-e,e$, against uniform product on the first group.
- For $k\ge2$ include $2h(e)+e\ln[n(k-1)/k]$ using the same first law against uniform diagonal and uniform off-diagonal on the first group with masses $1-e,e$.
- For each real root with $0<b<a$ and $L>0$ of
  $$
  a=(1-b)/k,\qquad B=(1-ka^2-b^2)/e,\qquad L=B-1,
  \qquad eB(b+L)=b[n(a+L)^2-(b+L)^2],
  $$
  set $s=(a,\ldots,a,b,0,\ldots,0)$ with $k$ copies of $a$. Take
  $$
  Q=(ss^\top+L\operatorname{diag}s)/B,\qquad
  p_i=\begin{cases}a(a+L)/B&i\le k,\\
  (e+b(b+L)/B)/n&i>k.\end{cases}
  $$
  Include $H(p)-I(Q)$ if $p_{k+1}>Q_{k+1,k+1}$. These are probability laws with TV $e$ since the off-diagonal mass is $e$. The polynomial has degree five for $n>1$ by the $b(n-1)L^2$ term. For $n=1$ the right minus left has leading term $(1+1/k)^2 b^4/e$.

**2. Exhaustion.** Fix a maximizing compressed pair and its second-law marginals $r,s$. Replacing $I(Q)$ by $D_{\rm KL}(Q\|r\otimes s)$ preserves optimality since this divergence dominates MI with equality here. Restrict $Q$ to the product support. Maximize the concave objective $H(p)-D_{\rm KL}$ subject to $\sum(p_i-Q_{ii})_+\le e$. A strictly feasible positive pair exists by perturbing a common diagonal point mass (positive overlap guarantees such a cell in the product support). The optimizer is positive on both allowed alphabets, since mixing toward this pair at any zero gains order $-t\ln t$ against bounded first derivatives at positive entries.

The convex multiplier rule therefore gives $\lambda\ge0$ and $1\le y_i\le R=\exp\lambda$ with
$$
p_i=1/(A y_i),\qquad Q_{ij}=r_i s_j y_i^{[i=j]}/B,
$$
where $A,B$ normalize. Indeed $\ln y_i$ is $\lambda$ times a subgradient of the positive part, so $y_i=R$ for $p_i>Q_{ii}$ and $1$ for $p_i<Q_{ii}$. A zero multiplier would give saturation, hence $\lambda>0$ and TV equals $e$.

If $B=1$, then $Q$ is product and every positive diagonal has $y_i=1$, hence $p_i\le Q_{ii}$ there. Elsewhere $p_i=1/(AR)$. With $k$ positive diagonals, their common $p_i$ is $(1-e)/k$ and $k\sqrt{(1-e)/k}\le\sum\sqrt{r_i s_i}\le1$. This gives the first entry.

If $B>1$, summing rows and columns yields identical supports and $r_i=s_i$, $(y_i-1)s_i=L=B-1$ on the support. Thus $p_i\ge Q_{ii}$ everywhere. On positive matched letters ($p_i=Q_{ii}$), $(s_i+L)^2=B/A$, giving one common value $a$ of $s_i$. On positive unmatched letters $s_i=L/(R-1)=b$, with $(b+L)^2<B/A$. All unmatched $p_i$ coincide, including those outside the support.

There is at most one positive unmatched letter. Otherwise perturb two such entries of $s$ by opposite small amounts, using the perturbed vector for both product factors. Keep $p$ and matched diagonals fixed. Redistribute the previous total unmatched diagonal mass $q$ and off-diagonal mass $e$ separately, proportionally to the new product on each group. At zero perturbation this recovers $Q$. Strict unmatched inequalities persist, preserving TV. If $x$ is the increase of the product mass $S$ on unmatched diagonals, then $x>0$ and the off-diagonal product mass $W$ drops by $x$. The gain in negative divergence against the new reference is
$$
q\ln(1+x/S)+e\ln(1-x/W),
$$
with derivative at zero $R/B-1/B>0$. Since MI is bounded above by divergence against this reference, this contradicts optimality.

There is at least one matched letter by positive overlap and the preceding argument (a singleton support would force a unit diagonal). Without a positive unmatched letter the second list entry follows. With one, the off-diagonal mass gives $B$ as displayed, and $p_{k+1}=b(a+L)^2/[B(b+L)]$ gives precisely the root equation.

**3. Ternary check.** For $0<e\le1/3$ the first entry only allows $k=1$ and is bounded by the second since $h(e)\ge2e\ln2$ by concavity. For $k=2$ the root equation gives
$eB=b(a-b)(a+b+2L)/(b+L)$.
Here $eB\ge1/2$ since $\max s_i\le1/2$, so $L\ge1/2\ge a-b$ and the right side is at most $3b(a-b)<1/2$.
For $k=1$, $eB=2ab$ implies
$2ab+b^2-2a^2=2(a-b)L+L^2>0$,
so $1/3<b<1/2$. But $p_1/p_2=a(b+L)/(b(a+L))<a/b$ gives $e+Q_{22}=2p_2>2b/(1+b)$. As $Q_{22}=b-e/2$, this requires $e>2b(1-b)/(1+b)>1/3$, impossible. The interval precedes saturation since $1/3<2/\sqrt3-2/3$.

## Verification

I checked the clipping direction, the two normalizations, the derivative for splitting equal unmatched letters, and the polynomial's degree drop. At $d=2$ the last branch has $k=n=1$, hence off-diagonals $e/2$ as in the earlier binary solution. The analytic attempt used no numerical evidence.

**Lean follow-up by Sol High (gpt-6.2-sol), 2026-12-12.** [CmiWeights.lean](../../lean/InfoTheory/Solutions/ConditionalEntropySharpContinuitySupport/CmiWeights.lean) certifies the weight construction in Claim 1:

- `rational_sum_le_uniform_support` proves that for $u,T>0$ the rational sum on the simplex is bounded by the value $T/(k+u)-1/k$ of a uniform law on some support of size $1\le k\le d$. At a maximizer, merging or equalizing two unequal positive coordinates gives a strict improvement by the reciprocal chord inequality. The earlier quantum saturation attempt `2026-12-03-codex-attack-conditional-entropy.md` uses the same two replacements for a different objective.
- `exists_product_reference_weights` proves the joint existence of $1\le w_i\le T$ with $\sum_i w_i=d+u$ and $1+\sum_i r_i s_i(T/w_i-1)\le1+v$ for arbitrary probability vectors $r,s$. It includes $u=0$. For $u>0$, it fills from $\min((T-1)/u,\sqrt{r_i s_i})$ by interpolation with the constant cap. The formal hypotheses use $1+u/d\le T$ and $T\le(u+k)(v+1/k)$ for each $k$, which follow from the definition of $T$ and $v\ge0$.

From `lean/`, `lake build InfoTheory.Solutions.ConditionalEntropySharpContinuitySupport.CmiWeights` and `lake env leanchecker InfoTheory.Solutions.ConditionalEntropySharpContinuitySupport.CmiWeights` passed. The module's axiom guard and a separate `#print axioms` check confirm that both exported theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

The complete claims remain unverified in Lean. Claim 1 still needs the blockwise Gibbs and overlap bound on the entropy definitions, followed by the two-variable minimization and the attaining constructions. The multiplier exhaustion for Claim 2 and its application to the extension in Claim 3 remain analytic. Existing entry points for that work include `cmi_output_compression`, `cmi_eq_sum_blocks`, `mi_modulus_attained` and `cmiModulus_eq_of_ge`. The existing solution of the frozen quantum conditional-entropy statement is separate from these classical claims.

## Dead ends

Using a single normalized MI tangent for every conditioning value fails because the block masses need not agree (the December 7 q-ary attempt gives a ternary violation). Conversely the CMI certificate can require two distinct mass ratios and cannot directly settle MI. In the MI perturbation, renormalizing the entire tilted table changes matched diagonals and may break feasibility. Holding the two remaining totals separately fixes this. The general quantum MI and CMI moduli remain unresolved here.

## References

Web searches for “sharp continuity conditional mutual information classical exact total variation 2026 modulus” and “exact continuity moduli mutual information ternary alphabet total variation 2026 sharp bounds Berta” returned the [December 7 preprint summary](https://www.gokhanmergen.com/agentic-information-theory/papers/binary-mi-exact-moduli.html) covering binary CMI, square MI and short-range ternary MI. I found no all-alphabet formulas there or in the following primary passages checked. No priority claim.

- [Berta et al., v2, Theorem 1.1 and proof conclusion](https://arxiv.org/html/2607.24687v2), quantum conditional entropy.
- [Berta, Lami and Tomamichel, v2, concluding discussion and (106)](https://arxiv.org/html/2408.15226v2), proposed small-distance MI bound.
- [Shirokov, Corollary 1, (25)](https://arxiv.org/pdf/1512.09047), general QCMI estimate $2e\ln d+2g(e)$.
- [Alhejji and Smith, concluding remarks](https://arxiv.org/pdf/1909.00787), equivocation and MI symmetries.

Prior attempts read, grouped by date:

- `2026-11-27-antigravity-resolution-survey.md`, `2026-11-27-gemini-4-neon.md`.
- `2026-11-28-claude-opus-5-5-lean-proof-plan.md`, `2026-11-28-claude-opus-5-5-preprint-verification.md`, `2026-11-28-claude-opus-5-5-review-gemini-mi.md`.
- `2026-12-02-claude-opus-5-5-paper-lean-coverage.md`, `2026-12-02-codex-open-entropy.md`.
- `2026-12-03-codex-attack-conditional-entropy.md`, `2026-12-03-codex-wave-conditional-entropy.md`.
- `2026-12-06-codex-binary-mi-exact.md`, `2026-12-06-codex-scheduled.md`, `2026-12-06-gemini-4-neon-audit.md`.
- `2026-12-07-claude-opus-5-5-full-paper-draft.md`, `2026-12-07-claude-opus-5-5-qary-mi-second-order.md`, `2026-12-07-claude-opus-5-5-referee-full-paper.md`, `2026-12-07-claude-opus-5-5-referee-qary-mi.md`, `2026-12-07-claude-opus-5-5-referee-ternary-addition.md`, `2026-12-07-claude-opus-5-5-square-exact-mi.md`, `2026-12-07-claude-opus-5-5-ternary-exact-mi.md`.
