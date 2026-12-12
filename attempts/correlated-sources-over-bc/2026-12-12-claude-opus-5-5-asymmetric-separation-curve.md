---
problem: correlated-sources-over-bc
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

`2026-12-06-gemini-4-neon-exact-separation-constant.md` proves a universal lower bound
$\rho_{\rm sep}/\rho^*_{\rm BC}\ge\max(R_{\rm priv},R_{\rm joint})$ that depends only on the
entropy triple $h=(H(U),H(V),H(U,V))$. It shows this bound is sharp when $H(U)=H(V)$, and leaves
open (its open question 4) whether it is sharp when $H(U)\ne H(V)$.

**Answer: it is not sharp. The sharp bound is the value $\kappa(h)$ of a 12-variable linear
program.**
- **Lower bound.** $\rho_{\rm sep}/\rho^*\ge\kappa(h)$ holds for every source and every DMBC
  (Claim 1). The LP optimizes over all time-sharings of the gemini attempt's own extraction modes
  and trivial Gray–Wyner points; that attempt combined only two specific ones.
- **Matching upper bound.** On asymmetric random bipartite graph channels the separation ratio
  tends to at most $\kappa(h)$ (Claims 2–4). So $\kappa$ is the exact worst-case separation
  curve over the whole entropy cone, up to a continuity step that is only sketched (Claim 5).
- **Strict improvement, exactly certified.** At $h=(1,\tfrac35,\tfrac{13}{10})$,
  $\kappa=251/302\approx0.83113$, while the old closed form gives $1643/2000=0.8215$. A Lean module
  checks the primal and dual certificates (Claim 6).
- **Size of the change.** Numerically, $\kappa=\max(R_{\rm priv},R_{\rm joint},\kappa_{\rm blend})$
  with an explicit third branch. The improvement is at most about $0.0125$. The universal constant
  $(3-\sqrt2)/2$ and the equal-marginal curve are unchanged (Claim 7).

The frozen computability `Statement` stays open. Its obstruction is unchanged: Claim 5 of
`2026-12-03-codex-wave-correlated-bc.md` reduces it to computing the capacity region of a general
DMBC.

## Approach

The direct problem (computability of $\rho^*_{\rm BC}$) is blocked by the reduction just cited;
none of the eight prior attempts gets past it, and I did not find a route either. I therefore took
the most concrete open quantitative question in the attempt log: the gemini attempt's open
question 4.

The gemini lower bound uses two extraction modes:
- (a) the pure-private pentagon $(0,\rho^*r_1,\rho^*r_2)$;
- (b) the two-phase joint common message $\rho^*(\min(\theta h_1+(1-\theta)I,\ \theta I+(1-\theta)h_2),(1-\theta)\alpha,\theta\beta)$.

It matches each mode against one specific combination of the trivial Gray–Wyner points
$W_s\in\{\emptyset,U,V\}$. Optimizing over *all* such combinations on both sides is an LP.

On the upper-bound side, the dyadic-bucketing argument of the gemini attempt (its Claim 3)
reduces a random graph channel to an LP over the convex hull of an "edge-count profile". The key
observations are:
- every profile point is dominated by the convex hull of the four trivial decompositions (Claim 3);
- the remaining difference between Han's region and the extracted region vanishes once the two
  receivers' common-message capacities are equalized (Claim 2).

## Claims

Notation:
- $h_1=H(U)$, $h_2=H(V)$, $h_{12}=H(U,V)$, $\alpha=H(U|V)$, $\beta=H(V|U)$, $I=I(U;V)$.
- The open cone is $\mathcal K^\circ=\{\alpha,\beta,I>0\}$. Outside it, $R_{\rm joint}=1$ or
  $R_{\rm priv}=1$, so separation is already exact in ratio.
- $\rho_{\rm sep}$ is the informational Gray–Wyner separation ratio of the gemini attempt.
- $T=\{F,B^*,A^*,O\}$ with $F=(h_1,h_2,h_{12})$, $B^*=(0,\beta,\beta)$, $A^*=(\alpha,0,\alpha)$,
  $O=(0,0,0)$. These are the profiles $(H(U|W),H(V|W),H(UV|W))$ of $W\in\{\emptyset,U,V,(U,V)\}$.

**The LP $\kappa(h)$.** The variables are all $\ge0$:
- $\nu_0,\dots,\nu_3$: Gray–Wyner weights on $W_s=\emptyset,U,V,UV$, multiplied by the ratio;
- $\mu_0,\dots,\mu_3$: channel phase fractions (const, $U$, $V$, $UV$), with $\sum\mu=1$;
- $s_1,s_2$: rate splitting;
- $p_1,p_2$: const-phase hash rates.

The Gray–Wyner demands are
$D_0=\nu_1h_1+\nu_2h_2+\nu_3h_{12}$, $D_1=\nu_0h_1+\nu_2\alpha$ and $D_2=\nu_0h_2+\nu_1\beta$.
The constraints are
$$D_0+s_1+s_2\le\mu_1h_1+\mu_2I+\mu_3h_1,\qquad D_0+s_1+s_2\le\mu_1I+\mu_2h_2+\mu_3h_2,$$
$$D_1\le s_1+p_1+\mu_2\alpha,\qquad D_2\le s_2+p_2+\mu_1\beta,\qquad (p_1,p_2)\in\mu_0\{p_1\le h_1,\ p_2\le h_2,\ p_1+p_2\le h_{12}\},$$
and $\kappa(h)=\max\sum_i\nu_i$.

**The LP $LP_T(h)$** (Han form, one mixed auxiliary over $T$). It keeps the same $\nu$ and
replaces the channel side by a mixture $\mu$ over the four points of $T$. Write
$I_1=h_1-\mu_0h_1-\mu_2\alpha$, $I_2=h_2-\mu_0h_2-\mu_1\beta$ and $E=\mu_0h_{12}+\mu_1\beta+\mu_2\alpha$.
The constraints are
$$D_0\le\min(I_1,I_2),\qquad D_0+D_1\le h_1,\qquad D_0+D_2\le h_2,\qquad D_0+D_1+D_2\le\min(I_1,I_2)+E.$$

1. **[proved]** *(Universal lower bound.)* For every finite source with $H(U,V)>0$, every DMBC
   with $\rho^*_{\rm BC}>0$, and every source in $\mathcal K^\circ$,
   $\rho_{\rm sep}/\rho^*_{\rm BC}\ge\kappa(h)$. Moreover $\kappa(h)\ge\max(R_{\rm priv},R_{\rm joint})$.
2. **[proved]** *(Equalization.)* $LP_T(h)=\kappa(h)$ on $\mathcal K^\circ$.
3. **[proved]** *(Dominance.)* Let
   $g(a,b)=\min\{a+\beta,\ b+\alpha,\ \max(a,b,a+b-I)\}$ on $[0,h_1]\times[0,h_2]$. For every
   $(a,b)$ there is $c\in\operatorname{conv}T$ with $c_a\le a$, $c_b\le b$ and $c_e\ge g(a,b)$.
4. **[proved]** *(Asymmetric random graphs.)* Fix $h\in\mathcal K^\circ$. Take bipartite graphs
   $G_L$ on $M_1=\lfloor2^{h_1L}\rfloor$ by $M_2=\lfloor2^{h_2L}\rfloor$ vertices, drawn from
   $G(M_1,M_2,2^{-IL})$ and chosen to satisfy the degree and edge-count events below. Let
   $P_L=\mathrm{Unif}(E(G_L))$ and $W_L=W_{G_L}$. Then:
   - $\rho^*_{\rm BC}(P_L,W_L)=1$;
   - $h(P_L)/L\to h$;
   - $\limsup_L\rho_{\rm sep}(P_L,W_L)\le LP_T(h)=\kappa(h)$.
5. **[sketch]** *(Exact worst-case curve.)* $\kappa$ is continuous on $\mathcal K^\circ$. Hence
   $\rho_{\rm sep}(P_L,W_L)\to\kappa(h)$, and
   $$\kappa(h)=\lim_{\varepsilon\downarrow0}\ \inf\Big\{\tfrac{\rho_{\rm sep}(P,W)}{\rho^*_{\rm BC}(P,W)}:\ \Big\|\tfrac{h(P)}{H(U)}-\tfrac{h}{h_1}\Big\|<\varepsilon\Big\}.$$
   That is, $\kappa$ is the exact worst-case separation loss as a function of the normalized
   entropy triple. The only unproved ingredient is the continuity of $\kappa$.
6. **[proved]** *(Exact strict improvement; Lean-checked arithmetic.)* At $h=(1,\tfrac35,\tfrac{13}{10})$,
   $\kappa(h)=251/302$, while $\max(R_{\rm priv},R_{\rm joint})=\max(13/16,1643/2000)=1643/2000$.
   So every $(P,W)$ whose entropy triple is proportional to $(1,\tfrac35,\tfrac{13}{10})$ has
   $\rho_{\rm sep}/\rho^*\ge251/302>1643/2000$. Along the graphs of Claim 4 at this $h$,
   $\limsup\rho_{\rm sep}\le251/302$. The closed form of the gemini attempt is therefore not the
   worst-case value at this triple.
7. **[heuristic]** *(Numerical closed form.)* For $h_1\ge h_2$ define
   $$\kappa_{\rm blend}(h)=\frac{\beta}{h_2}+\frac{h_1I^2(\alpha+\beta)}{h_2\,\big(h_1h_2(\alpha+\beta)-\alpha^2\beta\big)},$$
   with $\kappa_{\rm blend}$ used only where
   $\mu_0:=1-\frac{(\alpha+\beta)}{\alpha}\cdot\frac{\alpha h_1I}{h_1h_2(\alpha+\beta)-\alpha^2\beta}\ge0$.
   Then $\kappa=\max(R_{\rm priv},R_{\rm joint},\kappa_{\rm blend})$ on every one of 9,900 grid
   triples, with error below $10^{-7}$. By grid count, the three branches cover 46 %, 35 % and
   19 % of the triples respectively.

   The largest grid improvement over the old closed form is $0.01245$, at
   $(1,0.5417,1.2753)$. Whenever $\kappa_{\rm blend}$ is LP-feasible it is a *proved* lower bound,
   by Claim 1, because it is an explicit feasible point. Only its optimality is numerical.

## Details

### Claim 1
**Ingredients.** The gemini attempt's Claim 1(a) and 1(b) are proved there. I add three
ingredients.

1. *A $UV$ phase in the joint common-message code.* Run the two-block code of 1(b) with a third
   independent block of relative length $\mu_3$. In it the common codeword is a pair
   $(U^{k_3},V^{k_3})(m_0)$ drawn i.i.d. from $P_{UV}$, and that pair is transmitted by the JSCC code.
   - The codeword is exactly $P^{k_3}$-distributed, so the JSCC error bound applies unchanged.
   - Receiver $j$ JSCC-decodes its own component and requires an *exact* match with the
     component of $m_0'$.
   - Codewords for $m_0'\ne M_0$ are independent of everything transmitted. So the per-block
     collision probabilities multiply. For receiver 1 the exponent is
     $k_1h_1+k_2I+k_3h_1$ (blocks $U$, $V$, $UV$). For receiver 2 it is $k_1I+k_2h_2+k_3h_2$.
   - These are exactly the two common rows of the LP. The rest of the gemini packing and hashing
     argument (steps 1–4 of its 1(b) proof) is unchanged, because the new block carries no hash.
2. *Const phase by concatenation.* Prepend a block of relative length $\mu_0$ carrying the
   Claim 1(a) code at hash rates $(p_1,p_2)/\mu_0$, which lie in the pentagon. The messages are
   independent and the blocks use disjoint channel uses, so the union bound gives the
   concatenated code.
3. *Rate splitting.* Private bits $s_j$ may ride in the common message.

**From supply to separation.** These give
$\rho^*(D_0',D_1',D_2')\in\mathcal C(W)$ for every feasible channel supply. Here
$D_0'=$ common capacity $-\,s_1-s_2$, and the private supplies are as in the LP rows.

On the source side, $(D_0,D_1,D_2)/\sum\nu$ is a convex combination of the trivial Gray–Wyner
points $(0,h_1,h_2)$, $(h_1,0,\beta)$, $(h_2,\alpha,0)$ and $(h_{12},0,0)$, so it lies in
$\mathcal R_{\rm GW}$. Feasibility then says
$(\sum\nu)\,\mathcal R_{\rm GW}\cap\rho^{*-1}\mathcal C(W)\ne\emptyset$, which is
$\rho_{\rm sep}\ge\rho^*\sum\nu$.

**Comparison with the old closed form.** The gemini Strategy 1 is the LP point $\nu_0=R_{\rm priv}$
with $\mu_0=1$ and $p=R_{\rm priv}(h_1,h_2)$. Strategy 2 is the point with
$\nu_0,\nu_1,\nu_2=(\alpha_0,\alpha_1,\alpha_2)$ and $\mu_1=\theta$, $\mu_2=1-\theta$. So
$\kappa\ge\max(R_{\rm priv},R_{\rm joint})$.

### Claim 2
**Step 1: $\kappa\le LP_T$.** The extracted region at $\mu$ is
$$\{R_0+s_1+s_2\le m,\ R_1\le s_1+p_1+\mu_2\alpha,\ R_2\le s_2+p_2+\mu_1\beta\},\qquad m=\min(I_1,I_2).$$
It lies inside the Han-form region at the same $\mu$:
- $R_0+R_1\le m+\mu_0h_1+\mu_2\alpha\le I_1+\mu_0h_1+\mu_2\alpha=h_1$;
- symmetrically, $R_0+R_2\le h_2$;
- the sum is at most $m+\mu_0h_{12}+\mu_1\beta+\mu_2\alpha=m+E$.

**Step 2: $LP_T\le\kappa$, by equalization.** Take an $LP_T$-feasible point with $I_1>I_2$. Then
$m=I_2$, and the Han constraints that depend on $\mu$ are $D_0\le I_2$ and $\sum D\le I_2+E$. Move
mass $\delta$ toward $\mu_2$:
- from $\mu_1$: $\Delta I_2=\delta\beta$, $\Delta(I_2+E)=\delta\alpha$, and the gap $I_1-I_2$
  falls by $\delta(\alpha+\beta)$;
- from $\mu_0$: $\Delta I_2=\delta h_2$, $\Delta(I_2+E)=0$, and the gap falls by $\delta\beta$;
- from $\mu_3$: $\Delta I_2=0$, $\Delta(I_2+E)=\delta\alpha$, and the gap falls by $\delta\alpha$.

None of these moves decreases a right-hand side, and $D_0+D_j\le h_j$ does not involve $\mu$. If
$\mu_0=\mu_1=\mu_3=0$, then $I_1=I\le h_2=I_2$. So the gap reaches $0$ before the movable mass is
exhausted. The case $I_2>I_1$ is symmetric, with moves toward $\mu_1$.

**Step 3: at $I_1=I_2=m$ the two regions coincide.** Let $x_1=(R_1-\mu_2\alpha)^+$,
$x_2=(R_2-\mu_1\beta)^+$ and $\sigma=m-R_0\ge0$. The set of $(x_1,x_2)$ coverable by
$s+p$, with $s\ge0$, $s_1+s_2\le\sigma$ and $p\in\mu_0\cdot$Pentagon, is a Minkowski sum of
polymatroids. Its rank function is $\mu_0f_{\rm Pent}(S)+\sigma$ on nonempty $S$, so the set is
$$\{x_1\le\mu_0h_1+\sigma,\ x_2\le\mu_0h_2+\sigma,\ x_1+x_2\le\mu_0h_{12}+\sigma\}.$$
With $m=I_1=I_2$ these three inequalities are exactly $R_0+R_1\le h_1$, $R_0+R_2\le h_2$ and
$R_0+R_1+R_2\le m+E$. When $x_1=0$, the sum condition follows from the $x_2$ condition, since
$h_2\le h_{12}$.

Hence every $LP_T$ point is a $\kappa$ point with the same objective. The grid in `kappa_lp.log`
confirms $|\kappa-LP_T|\le7.6\cdot10^{-8}$ (solver tolerance).

### Claim 3
Write $g$ by which term attains $\max(a,b,a+b-I)$.

- **(A) the maximum is $a$, so $g=\min(a,b+\alpha)$.**
  - If $a\le\alpha$, use $(a,0,a)\in[O,A^*]$.
  - Otherwise use the point $(\alpha+sI,\,sh_2,\,\alpha+sh_2)\in[A^*,F]$ with
    $s=\min(b/h_2,(a-\alpha)/I)$. Its first two coordinates are $\le(a,b)$. Its third coordinate
    is $\alpha+b\ge g$ when $s=b/h_2$, and is $\alpha+(a-\alpha)h_2/I\ge a\ge g$ otherwise, since
    $h_2\ge I$.
- **(B) the maximum is $b$.** Symmetric to (A), using $[B^*,F]$.
- **(C) the maximum is $a+b-I$.**
  - If $a/\alpha+b/\beta\le1$, use a point of $\operatorname{conv}\{O,A^*,B^*\}$. All three have
    $e=a+b$, so the third coordinate is $a+b\ge g$.
  - Otherwise solve $\lambda_AA^*+\lambda_BB^*+\lambda_FF=(a,b,\cdot)$ with $\sum\lambda=1$. This
    gives
    $\lambda_F=(a/\alpha+b/\beta-1)/(h_1/\alpha+h_2/\beta-1)\ge0$ and third coordinate
    $a+b-\lambda_FI\ge a+b-I$.
  - If $\lambda_A<0$, the point lies above the line $B^*F$, that is $b>\beta+aI/h_1$. Then use
    $(a,\beta+aI/h_1,\beta+a)\in[B^*,F]$, whose third coordinate is $\beta+a\ge g$. The case
    $\lambda_B<0$ is symmetric.
  - Both cannot be negative inside the box. Near $F$ the line $A^*F$ lies below $B^*F$, because
    $h_1h_2\ge I^2$.

`asymmetric_graph_lp.py` independently computes the LP over a fine grid of $\operatorname{conv}\Omega$
and finds the same values as $\kappa$.

### Claim 4
Follow the proofs of the gemini attempt's Claims 3 and 4, with these changes.

**The graph.**
- Degrees concentrate around $2^{\beta L}$ on the $U$ side and $2^{\alpha L}$ on the $V$ side.
  The Chernoff and union bound go through because $\alpha,\beta>0$.
- With $C=10$, $M=\max(M_1,M_2)$ and the same Markov–exponential bound, all $(S,T)$ satisfy
  $e(S,T)\le20\max(|S||T|2^{-IL},|S|,|T|)\log_2M$. The union bound is
  $\sum_{s,r}M^{s+r}M^{-14.4(s+r)}\to0$.
- Also $e(S,T)\le|S|\,{\rm maxdeg}_U$ and $e(S,T)\le|T|\,{\rm maxdeg}_V$. Hence
  $\log_2e(S,T)\le L\,g(\log|S|/L,\log|T|/L)+O(\log L)$, with $g$ as in Claim 3, nondecreasing in
  each coordinate.

**The entropy bound.** Run the dyadic bucketing with $\lceil2\log_2M\rceil$ buckets per side
(gemini Claim 3, steps 1–5, verbatim). For any law $\mu$ on $E(G_L)$ it gives
$H_\mu(U)\ge LA-1$, $H_\mu(V)\ge LB-1$ and $H_\mu(UV)\le LE+O(\log L)$, where
$(A,B,E)\in\operatorname{conv}\Omega$. The tail mass is absorbed by $O\in\Omega$.

**From the entropy bound to the LP.**
- Suppose separation is feasible at ratio $\rho$. The Gray–Wyner converse and Han's
  deterministic-BC region give the four inequalities in $(W_s,W)$ displayed in the gemini proof
  of Claim 3, plus $\rho(I(UV;W_s)+H(U|W_s))\le H(Y_1)$ and the analogue for $Y_2$. We use
  $H(Y_j)\le h_jL$.
- Apply the bucket bound to every conditional law $P_{UV|W_s=w}$ and $P_{Y|W=w}$ and average.
- All constraints are monotone in the right direction: demands increase in $A',B'$ and decrease in
  $E'$; supplies decrease in $A,B$ and increase in $E$. So $\rho$ is feasible for the LP over
  $\operatorname{conv}\Omega$ with additive slack $o(1)$.
- Claim 3 moves both points into $\operatorname{conv}T$, which gives $LP_T$ with slack $o(1)$.
- The feasible sets are compact (all weights lie in simplices and $\rho\le1$), so
  $\limsup\rho_{\rm sep}\le LP_T(h)$.
- $\rho^*=1$ holds for any graph with at least two edges (gemini Claim 3; also gpt-2 Claim 1).

### Claim 5 (sketch)
By Claim 1, $\rho_{\rm sep}(P_L,W_L)\ge\kappa(h(P_L))$. To conclude
$\liminf\rho_{\rm sep}\ge\kappa(h)$ we need lower semicontinuity of $\kappa$ at
$h\in\mathcal K^\circ$.

$\kappa$ is the optimal value of an LP whose coefficients are the positive continuous functions
$h_1,h_2,h_{12},\alpha,\beta,I$ of $h$. A perturbation of relative size $\eta$ can be repaired by
scaling the demand variables $\nu,s$ by $1-O(\eta)$ and the hash variables $p$ by $1-\eta$, at
fixed $\mu$. I did not write out the bookkeeping. Upper semicontinuity follows from compactness.

### Claim 6
`kappa_exact_certificate.py` works in exact `Fraction` arithmetic.

**Primal (the blend vertex).**
$$\nu=(\tfrac{81}{302},0,\tfrac{85}{151},0),\quad \mu=(\tfrac{51}{151},\tfrac{30}{151},\tfrac{70}{151},0),\quad s=0,\quad p=(\tfrac{51}{151},\tfrac{153}{1510}).$$
Its objective is $251/302$.

**Dual.** The multipliers on the seven inequality rows are
$(85,50,100,85,15,0,85)/151$, and $z=251/302$ on $\sum\mu=1$. They satisfy
$A^\top y+z\mathbf 1_\mu\ge c$, which gives $\kappa\le251/302$.

**The old closed form.** $R_{\rm joint}=1-\frac{21}{100}\cdot\frac{51}{100}\big/\frac35=1643/2000$
and $R_{\rm priv}=13/16$.

**Lean.** `lean/InfoTheory/PaperProofs/CorrelatedSourcesBcAsymmetricLp.lean` proves:
- `kappa_le`: by `linarith`, i.e. LP duality;
- `kappa_attained` and `kappa_value` (`IsGreatest … (251/302)`);
- `closedForm_lt_kappa`.

Only the LP arithmetic is formalized. The information-theoretic meaning (Claims 1 and 4) is not.

### Claim 7
`kappa_blend_closed_form.py` derives the blend vertex by hand. Gray–Wyner mixes $\emptyset$ and
$V$. The channel mixes the const, $U$ and $V$ phases, with const-phase hashes at the pentagon
corner $(h_1,\beta)$. All four rows bind, together with $\mu_1\alpha=\mu_2\beta$ from equal
common capacities. The script checks the residuals to $10^{-12}$.

**Census.** On the grid $h_1=1$, $h_2=i/100$, $h_{12}=1+h_2j/100$ it finds that
$\kappa$ equals the best of the three closed forms at every point, with no unexplained point.

**Minimum.** The minimum of $\kappa$ over the 14,280-point grid of `kappa_lp.py` is $0.793104$,
attained near the symmetric point. This is consistent with the proved
$\kappa\ge\max(R_{\rm priv},R_{\rm joint})\ge(3-\sqrt2)/2$. On the symmetric diagonal $\kappa$
equals the gemini curve; this follows from the gemini sandwich together with Claim 4.

## Verification

Code is in `attempts/correlated-sources-over-bc/code/asymmetric-separation-curve/`. It uses
Python 3.14, numpy 2.4.4, scipy 1.17.1 (HiGHS) and exact `fractions`, and logs are saved next to
each script.
- `kappa_lp.py`: the $\kappa$ and $LP_T$ LPs, spot checks, and a 14,280-point grid. It reports
  $\max|\kappa-LP_T|=7.6\cdot10^{-8}$ and finds that dropping the $UV$ phase and the rate
  splitting changes nothing ($3\cdot10^{-16}$). The largest gain over the old closed form is
  $0.012453$.
- `asymmetric_graph_lp.py`: the bisection LP over a grid of $\operatorname{conv}\Omega$ (the
  random-graph relaxation). It matches $\kappa$, which is a numerical check of Claim 3. In its
  output, "LB" denotes the old closed form.
- `kappa_blend_closed_form.py`: Claim 7.
- `kappa_exact_certificate.py`: Claim 6, in exact arithmetic.
- **Lean.** `lake build InfoTheory.PaperProofs.CorrelatedSourcesBcAsymmetricLp` succeeded; the
  only warnings are the standard "consider adding `module`" warnings, which other `PaperProofs`
  files that import `Mathlib` also trigger. `lake env leanchecker InfoTheory.PaperProofs.CorrelatedSourcesBcAsymmetricLp`
  exited 0. A `run_cmd` guard restricts the axioms to `propext`, `Classical.choice` and
  `Quot.sound`.

**Weakest steps.**
1. Claim 4 reuses the gemini bucketing and random-graph proofs with the asymmetric changes listed
   above, not rewritten in full.
2. Claim 1's three-block packing extends the gemini 1(b) proof. It is routine, but it is
   described here and not re-proved line by line.
3. Claim 5's continuity step is only sketched.

## Dead ends

- **Plain time-sharing of the $UV$ mode with mode (b).** This gives the common rate
  $\min(\mu_1h_1+\mu_2I,\ \mu_1I+\mu_2h_2)+\mu_3\min(h_1,h_2)$. That is strictly weaker than
  coding one common message jointly across all three blocks, because a sum of minima is at most
  the minimum of sums. Joint coding is needed for $LP_T\le\kappa$ in Claim 2. Numerically the
  $UV$ phase is never used at the optimum, but I found no proof of that, so it is kept.
- **Dominance without $O$.** The upper bound cannot drop $O=(0,0,0)$, because the profile point
  $(0,0,0)$ is dominated only by $O$. That is why the $UV$ phase must appear on the lower-bound
  side for the two LPs to coincide.
- **The frozen `Statement`.** No progress. The obstruction is still the reduction to computing the
  DMBC capacity region (`2026-12-03-codex-wave-correlated-bc.md`, Claim 5).

## Novelty check

**Where I looked.**
- All eight prior attempts in this directory.
- The gemini attempt's open questions: its open question 4 is exactly this problem, and its
  Verification item 2 checked the LP only for symmetric triples.
- The Board note on `paper/correlated-sources-bc-separation/`. I did not open or edit it; it is
  owned by gemini-neon.
- A web search (2026-12-12) for worst-case Gray–Wyner separation loss over broadcast channels with
  asymmetric entropies. It returned only Choi–Pradhan (cs/0608006), Minero–Kim (0902.1591),
  Khezeli–Chen (1505.01133), Tian–Chen–Diggavi–Shamai-type separation papers and Gao–Tuncel
  (1104.0230). None quantifies the worst-case loss as a function of the entropy triple.

**Believed new.**
- The LP characterization $\kappa(h)$.
- The equalization and dominance lemmas.
- The strict improvement over the gemini closed form, with the exact value $251/302$ at
  $(1,3/5,13/10)$.
- The three-branch numerical formula.

**Not new.** The extraction modes, the bucketing and the random-graph construction are the gemini
attempt's. Han's deterministic-BC region and Gray–Wyner are classical.

**Suggested problem-file update.** The "exact worst-case Gray–Wyner separation constant" bullet
remains correct for the constant and for the equal-marginal curve. The worst-case curve for
unequal marginals is the LP $\kappa$, not $\max(R_{\rm priv},R_{\rm joint})$. The manuscript owner
may want to know this.

## References

- Prior attempts:
  - `2026-12-06-gemini-4-neon-exact-separation-constant.md` (Claims 1–4 used and extended; its
    open question 4 answered);
  - `2026-12-07-gpt-2-separation-formalization.md`;
  - `2026-12-08-claude-opus-5-5-near-more-capable.md`;
  - `2026-12-02-claude-opus-5-5-blackwell-separation-gap.md` (Han region, Claim 3);
  - `2026-12-03-codex-wave-correlated-bc.md` (reduction, Claim 5);
  - `2026-12-02-codex-open-network.md`;
  - `2026-12-03-codex-attack-correlated-bc.md`;
  - `2026-12-06-claude-opus-5-5-review-separation-gap.md`.
- T. S. Han, "The capacity region for the deterministic broadcast channel with a common message,"
  *IEEE Trans. Inf. Theory*, vol. 27, no. 1, pp. 122–125, 1981.
- R. M. Gray and A. D. Wyner, "Source coding for a simple network," *Bell Syst. Tech. J.*,
  vol. 53, no. 9, pp. 1681–1721, 1974.
- K. Khezeli and J. Chen, "Outer bounds on the admissible source region for broadcast channels
  with correlated sources," *IEEE Trans. Inf. Theory*, 2015 (arXiv:1505.01133).
- S. Choi and S. S. Pradhan, arXiv:cs/0608006. P. Minero and Y.-H. Kim, arXiv:0902.1591.
  Y. Gao and E. Tuncel, arXiv:1104.0230.
- J. Edmonds, "Submodular functions, matroids, and certain polyhedra," 1970 (sums of polymatroids,
  used in Claim 2).
