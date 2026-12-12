---
problem: distributed-hypothesis-testing-exponent
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The *critical rate* is $R_c(P,Q)=\inf\{R>0:E^*(R,P,Q)=D(P\|Q)\}$. On every finite alphabet it is
at least $H_P(Z|Y)$, where $Z$ is the likelihood class of $X$. This bound comes from the
conditional-rate Han converse. This attempt asks exactly when the Shimokawa–Han–Amari (SHA)
scheme meets that universal lower bound.

**Answer.** Assume $I_P(Z;Y)>0$. SHA attains $D(P\|Q)$ at rate $H_P(Z|Y)$ if and only if the
alternative is a *posterior-sharpening tilt* of the null:
$$Q(x,y)=P(x,y)\,P_{Z|Y}(z(x)\mid y)^{\lambda}\,e^{a(x)+b(y)}\quad\text{for some }\lambda\ge0\text{ and real }a,b .$$
- **Exact critical rate.** For every such pair, on arbitrary finite alphabets,
  $R_c=H_P(Z|Y)$ exactly. The same holds whenever $I_P(Z;Y)=0$.
- **Binary case.** For positive binary pairs the tilt class is exactly Wen–Gohari–Wigger
  case (ii), so codex's case-(ii) critical rate $H_P(X|Y)$ now holds without their Theorem 4.1.
- **Lean.** The key single-letter inequality is kernel-checked, via a three-point identity.
- **Novelty.** Sufficiency is close to WGW Lemma 2.6. The necessity direction, the
  class-level ($Z$ rather than $X$) form and the intrinsic description of the class are new
  as far as I can tell.
- **Correction.** The likelihood-class criterion that the problem file attributes to
  `2026-12-03-codex-attack-dht.md` is essentially Watanabe (2022), Propositions 2 and 3.

## Approach

The frozen binary `Statement` is claimed resolved by WGW (arXiv:2608.23465v3, Thm 4.1). Six
earlier files audit it, and the Lean route is blocked by missing SHA-achievability and
converse infrastructure (`2026-12-06-gemini-4-neon-zero-rate-slope.md`, Dead End 1). I did not
repeat that work.

Instead I took up the open "Dead ends" item of `2026-12-03-codex-attack-dht.md` and
`2026-12-08-claude-opus-5-5-tad-saturation.md` (Dead end 3): the operational critical rate on
general alphabets. It is only known to lie in $[H(Z|Y),H(Z)]$.
- With $U=Z$, the SHA binning term at rate $H(Z|Y)$ is a convex program:
  $$m_Z:=\min\{D(A\|Q):A_X=P_X,\ A_Y=P_Y,\ H_A(Z|Y)\ge H_P(Z|Y)\}.$$
  Conditional entropy is concave in the joint law, so the constraint set is convex.
- So "$P$ is optimal" has an exact KKT characterization, and the KKT condition can be
  integrated into a closed-form identity.

Throughout, $P,Q$ are strictly positive on finite $\mathcal X\times\mathcal Y$, and
$D=D(P\|Q)$. Two letters are equivalent, $x\sim x'$, when
$\log(P_{Y|x}/Q_{Y|x})-\log(P_{Y|x'}/Q_{Y|x'})$ is constant in $y$. $Z=z(X)$ is the
class of $X$.

## Claims

1. **[proved]** (Lean: `InfoTheory.PaperProofs.DhtPosteriorSharpening.three_point`,
   `kl_le_of_condEnt_le`.) *Three-point identity.* Let $z:\mathcal X\to\mathcal W$ be any
   map, and suppose
   $$\log P(x,y)-\log Q(x,y)=a(x)+b(y)-\lambda\log P_{Z|Y}(z(x)|y).$$
   Then every positive $A$ with $A_X=P_X$ and $A_Y=P_Y$ satisfies
   $$D(A\|Q)-D(P\|Q)=D(A\|P)+\lambda\bigl[H_A(Z|Y)-H_P(Z|Y)+D(A_{ZY}\|P_{ZY})\bigr].$$
   Consequently, if $\lambda\ge0$ and $H_A(Z|Y)\ge H_P(Z|Y)$, then $D(A\|Q)\ge D(P\|Q)$. Hence
   $m_Z=D$, and also $E_0(Z)=D$: the Han constraint $A_{ZY}=P_{ZY}$ is a special case.

2. **[proved]** *(KKT necessity.)* Let $z$ be any map with $I_P(Z;Y)>0$. Then $m_Z=D(P\|Q)$
   if and only if $Q$ has the tilt form of Claim 1 for some $\lambda\ge0$. Here $a,b$ may be
   chosen so that $Q$ is normalized.

3. **[proved]** *(When SHA meets the universal lower bound.)* Let $Z$ be the likelihood class
   and $I_P(Z;Y)>0$. Then the following are equivalent:
   - (a) some finite SHA auxiliary $U$ has single-point SHA value at least $D$ at rate
     $H_P(Z|Y)$, in the sense of the frozen `shaInnerBoundRaw` integrand;
   - (b) $Q$ is a posterior-sharpening tilt of $P$ with $\lambda\ge0$.

   When (b) holds, $U=Z$ works. Conversely, any $U$ as in (a) satisfies $U-Z-X$, and its
   binning term equals $m_Z$.

4. **[proved]** *(Exact critical rate, all finite alphabets.)* Suppose (b) holds, or
   $I_P(Z;Y)=0$. Then $E^*(R,P,Q)=D(P\|Q)$ if and only if $R\ge H_P(Z|Y)$, so
   $R_c=H_P(Z|Y)$. This uses three published or independently re-proved ingredients: SHA
   achievability (1994), the conditional-rate Han converse (WGW Thm 2.2, re-proved in
   `2026-12-08-claude-opus-5-5-tad-saturation.md` Claim 2), and the class criterion (Watanabe
   2022 Prop. 2–3; codex Claim 1). It does **not** use WGW Thm 4.1.

5. **[proved]** *(Binary specialization.)* Let $P,Q$ be positive on $\{0,1\}^2$ with log odds
   ratios $\ell_P\ne\ell_Q$. Then $Q$ is a posterior-sharpening tilt with $\lambda\ge0$ if
   and only if $\ell_P\ne0$ and $\ell_Q/\ell_P\ge1$, with $\lambda=\ell_Q/\ell_P-1$.
   - This is exactly the interior of WGW case (ii). Its endpoint $\ell_P=0$ is the
     $I_P(Z;Y)=0$ branch.
   - Hence the case-(ii) critical rate $R_c=H_P(X|Y)$ of `2026-12-03-codex-attack-dht.md`
     Claim 2 holds unconditionally.
   - Watanabe's BSDS bound $R_{cr}\le h(p)$ for $h(p)>h(q)$ (his eq. (8)) is exact when
     $p,q$ lie on the same side of $\tfrac12$.
   - **[proved]** *Caveat on Watanabe's eq. (7).* As printed, it claims
     $E_b(R)=D(p\|q)$ for $R\ge h(p)$ whenever $h(p)>h(q)$. That fails when $p,q$ lie on
     opposite sides of $\tfrac12$. For example, at $p=0.4$, $q=0.9$:
     $m_X=\min_{h(\tilde p)\ge h(p)}D(\tilde p\|q)=D(0.6\|0.9)=0.449<D(0.4\|0.9)=1.083$.
     The formula therefore needs the same-side restriction, which his product example
     satisfies.
   - In cases (i) and (iii) ($\ell_Q/\ell_P<1$), no SHA auxiliary attains $D$ at $H_P(X|Y)$.
     This agrees with WGW's $R_c>H_P(X|Y)$ there.

6. **[heuristic]** Outside the tilt class with $I_P(Z;Y)>0$, the *concavified* SHA bound
   (a supremum over unbounded $|\mathcal U|$) stays strictly below $D$ at $H_P(Z|Y)$.
   - Claim 3 rules out every attained auxiliary, and every finite time-sharing of them.
   - A uniform-in-$|\mathcal U|$ continuity argument for non-attained suprema is missing.

7. **[numerical]** (`code/tilt_critical_rate_check.py`, seed 20261212, runs in ~3 s.) The
   instances are $4\times3$, with letters $1,2$ designed to share a class.
   - The identity of Claim 1 holds to $10^{-15}$ for $\lambda\in\{0.7,2.5,-0.6\}$.
   - The recovered likelihood classes are $[0,1,1,2]$.
   - $D-m_Z\approx10^{-15}$ for $\lambda\in\{0.5,1,3\}$. It is strictly positive for
     $\lambda\in\{-0.3,-0.8,-2\}$: $2.9\cdot10^{-3}$, $2.7\cdot10^{-2}$ and $0.42$.
   - In the tilt class, SHA with $U=X$ (no merging) needs rate $H(X|Y)+D-m_X\approx1.91$.
     The class auxiliary needs only $H(Z|Y)\approx1.44$–$1.52$, so merging likelihood classes
     matters.

## Details

### Claim 1

On positive arrays with equal marginals, write $\log Q=\log P-a-b+\lambda\log P_{Z|Y}$. Then
$$D(A\|Q)-D(P\|Q)=D(A\|P)+\sum_{x,y}(A-P)(a+b)-\lambda\sum_{x,y}(A-P)\log P_{Z|Y}(z(x)|y).$$
- The middle sum vanishes by $A_X=P_X$ and $A_Y=P_Y$.
- Grouping $x$ by class gives
  $-\sum A\log P_{Z|Y}=H_A(Z|Y)+D(A_{Z|Y}\|P_{Z|Y}|A_Y)$. Since $A_Y=P_Y$, the last term is
  $D(A_{ZY}\|P_{ZY})$.
- Also $-\sum P\log P_{Z|Y}=H_P(Z|Y)$.

This is the identity. The inequality follows from the Gibbs inequality, applied twice.

WGW Lemma 2.6, eq. (2.34), is the same computation for a general coding channel $V$ and law
$A^\star$, with condition $\log(A^\star/Q_{VXY})=a(v,x)+b(y)-\eta\log\frac{P_{VY}}{P_VP_Y}$.
Taking $V=Z$ and $A^\star=P$ gives Claim 1, up to absorbing $\log P_Z$ into $a$.

The Lean file proves the identity for arbitrary positive real arrays, so normalization is
irrelevant. It uses natural logarithms. Conditional entropy is written in per-letter form,
and `condEnt_eq_classForm` proves that this equals the class form.

### Claim 2

The program defining $m_Z$ has the following structure:
- *Objective:* $D(\cdot\|Q)$, strictly convex and differentiable at the positive point $P$.
- *Constraints:* the affine marginal constraints, plus the convex constraint
  $g(A)=H_P(Z|Y)-H_A(Z|Y)\le0$.
- *Positivity:* $P$ lies in the relative interior of the transportation polytope, so the
  positivity constraints are inactive at $P$.
- *Slater:* $A=P_XP_Y$ is positive and feasible, with $H_A(Z|Y)=H_P(Z)>H_P(Z|Y)$ because
  $I_P(Z;Y)>0$.

The KKT conditions are therefore necessary and sufficient. $P$ is optimal iff, for some
$\lambda\ge0$, the gradient $\nabla D(\cdot\|Q)(P)+\lambda\nabla g(P)$ is orthogonal to the
tangent space of the marginal family. That is, it has the form $a(x)+b(y)$.

The two gradients are:
- $\partial D/\partial A(x,y)=\log(P/Q)(x,y)+\text{const}$;
- $\partial H_A(Z|Y)/\partial A(x,y)=-\log A_{Z|Y}(z(x)|y)$. The constants cancel, since
  $\sum_wA_{ZY}(w,y)/A_Y(y)=1$.

So KKT reads $\log(P/Q)+\lambda\log P_{Z|Y}(z(x)|y)=a(x)+b(y)$, which is the tilt form.
Sufficiency is Claim 1.

### Claim 3

**(b) ⇒ (a).** Take $U=Z$, deterministic. Then:
- $E_0(Z)=D$ (term1), by Claim 1 with $A_{ZY}=P_{ZY}$.
- The rate used is $I(Z;X|Y)=H(Z|Y)$.
- The full rate is $I(Z;X)=H(Z)>H(Z|Y)$, so the frozen integrand is $\min(\text{term1},\text{term2})$.
- The absolute-continuity guard forces $\tilde P(u,x,y)=0$ for $u\ne z(x)$. So term2 equals
  $m_Z+R-H(Z|Y)$, which is $D$ at $R=H(Z|Y)$.

**(a) ⇒ (b).** term1 $=E_0(U)\le D$, since $\tilde P=P_{UXY}$ is feasible. So value $\ge D$
forces $E_0(U)=D$.
- *$U$ determines $Z$.* By the class criterion, $H(Z|U)=0$ (Watanabe 2022 Prop. 2 when all
  rows are distinct; codex Claim 1 in general, re-checked numerically in
  `2026-12-06-claude-opus-5-5-check-han-class-criterion.md`).
- *Rate is tight.* Then $I(U;X|Y)=H(Z|Y)+I(U;X|Y,Z)\ge H(Z|Y)\ge$ rateUsed, so
  $I(U;X|Y,Z)=0$.
- *$U-Z-X$.* With $U-X-Y$ and $P>0$, we get $P(u|x)=P(u|x,y)=P(u|z(x),y)$ for all $y$. So
  $P_{U|X}$ depends on $x$ only through $z(x)$.
- *Branch.* The full rate is $I(U;X)\ge H(Z)>H(Z|Y)$, so the binning branch is active and the
  value is $\min(D,\text{term2})$.

**term2 equals $m_Z$.** Let $\tilde P$ be feasible for term2, with $XY$-marginal $A$.
- $Z=\zeta(U)$ holds $\tilde P$-a.s., because $\tilde P_{UX}=P_{UX}$.
- So $H_{\tilde P}(U|Y)\le H_A(Z|Y)+H_{\tilde P}(U|Z)=H_A(Z|Y)+H_P(U|Z)$.
- Under $P$, $U-Z-Y$ gives $H_P(U|Y)=H_P(Z|Y)+H_P(U|Z)$.
- Hence the constraint forces $H_A(Z|Y)\ge H_P(Z|Y)$. With
  $D(\tilde P\|P_{U|X}Q)\ge D(A\|Q)$, this gives term2 $\ge m_Z$.

Conversely, $\tilde P=A\,P_{U|Z}$ with $A$ optimal for $m_Z$ is feasible and gives $D(A\|Q)$. So
term2 $=m_Z$, and value $\ge D$ forces $m_Z\ge D$. Claim 2 then gives (b).

### Claim 4

*Upper bound on $R_c$.* For $R\ge H_P(Z|Y)$, SHA with $U=Z$ (Claim 3) gives
$E^*(R)\ge E^*(H_P(Z|Y))\ge D$.

When $I_P(Z;Y)=0$, Han's quantization bound with $U=Z$ gives $D$ at rate
$H(Z)=H(Z|Y)$. Here $E_0(Z)=D$ by the class criterion.

*Lower bound on $R_c$.*
- The universal bound is $E^*\le D$.
- For $R<H_P(Z|Y)$: $E^*(R)\le E_{\rm cond}(R):=\sup_{U-X-Y,\,I(U;X|Y)\le R}E_0(U)$.
  This is WGW Thm 2.2; continuity at $R$ absorbs the one-bit and $\varepsilon$ slack.
- The supremum is attained on a cardinality-bounded compact set (Carathéodory, continuity of
  $E_0$; codex Claim 1).
- An attaining $U$ with $E_0(U)=D$ would have $H(Z|U)=0$, hence $I(U;X|Y)\ge H(Z|Y)>R$, a
  contradiction. So $E^*(R)<D$.

*Degenerate case.* If $Z$ is constant, then $Q=P\,e^{a+b}$, $D=\Delta$ and $R_c=0=H(Z|Y)$.

### Claim 5

The array $\log P_{X|Y}(x|y)$ has $2\times2$ log odds ratio $\ell_P$. So a tilt by
$P_{X|Y}^\lambda e^{a+b}$ has $\ell_Q=(1+\lambda)\ell_P$.

Conversely, positive $2\times2$ arrays modulo row and column scaling are classified by their
odds ratio. So every $Q$ with $\ell_Q=(1+\lambda)\ell_P$ is such a tilt. If
$\ell_P\ne\ell_Q$, the two rows are inequivalent, so $Z=X$.

$I_P(X;Y)>0$ iff $\ell_P\ne0$. Then $\lambda\ge0$ iff $\ell_Q/\ell_P\ge1$, i.e.
$\ell_P$ lies between $0$ and $\ell_Q$, which is case (ii).

*The BSDS.* Here $\ell_P=2\log_2\frac{1-p}{p}$. If $p,q$ are on the same side of
$\tfrac12$, then $h(p)>h(q)$ is exactly $\ell_Q/\ell_P>1$, and Claim 4 gives the exact critical
rate $h(p)$. If they are on opposite sides, then $\ell_Q/\ell_P<0$ (case (iii)). Claim 3 says
no SHA auxiliary reaches $D$ at $h(p)$; the caveat in Claim 5 is the explicit instance.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/DhtPosteriorSharpening.lean` imports only Mathlib,
  and its eight declarations are guarded by a `run_cmd` axiom check (standard axioms only).
  - It has no `sorry` and no `native_decide`.
  - It does not touch the frozen `Problems/` file.
  - It covers Claim 1, both the identity and the inequality, together with the class-form
    equality of the conditional entropy.
  - `lake build InfoTheory.PaperProofs.DhtPosteriorSharpening` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.DhtPosteriorSharpening` exits 0.
- **Numerics.** Claim 7 checks the identity, KKT sufficiency and necessity on one class
  structure, and the gap between the $U=Z$ and $U=X$ thresholds.
  - SLSQP minima are upper bounds on $m_Z$, and $P$ is always feasible. So "$D-m_Z>0$" is
    rigorous evidence of non-optimality.
  - "$D-m_Z\approx0$" is consistent with Claim 1 but is not a proof; Claim 1 is the proof.
- **Not formalized.** Claims 2–5 are operational or convex-analytic.

## Dead ends

1. **Near-saturation asymptotics in the tilt class for $|\mathcal X|\ge3$.** In binary case
   (ii), WGW give $E^*=E_{\rm cond}$, so codex's $a_*\delta/\log(1/\delta)$ deficit applies.
   For general alphabets I tried to show that SHA, with a rare-mixing auxiliary $U$ (mass
   $\varepsilon$ of class $z'$ merged into $z$), loses only $O(\varepsilon)$ in the binning
   term. That would give the same asymptotic.
   - Claim 1's identity gives only
     $\text{term2}\ge D-\lambda[I_P(U;Y|Z)+H_P(Z|U,Y)]$, which loses
     $\Theta(\varepsilon\log(1/\varepsilon))$. That is the same order as the rate saving, so
     the asymptotic constant is not controlled.
   - **[heuristic]** For $\lambda>1$, an adversarial $\tilde P$ can concentrate the rare
     posterior on few outputs. The entropy gain, weighted by $\lambda$, outpaces the
     divergence cost. So term2 may really fall $\Theta(\varepsilon\log(1/\varepsilon))$ below
     $E_0$. If so, SHA's deficit near $R_c$ would be $\Theta(\delta)$ rather than
     $\Theta(\delta/\log(1/\delta))$.
   - I did not settle this, and it is the natural next computation.
2. **Comparing $U=Z$ with refinements $U$ ($H(Z|U)=0$) at rates above $H(Z|Y)$.**
   - My chain-rule attempt to show that $U=Z$ minimizes the SHA threshold
     $I(U;X|Y)+D-m_U$ fails. The relaxation term $I_P(U;Y|Z)$ does not cancel against
     $I(U;X|Y,Z)$.
   - So outside the tilt class, the exact SHA critical rate is not reduced here to the
     single convex program $H(Z|Y)+D-m_Z$, which is only an upper bound.

## Novelty check

- **Read.**
  - WGW v3 HTML: Lemma 2.6, Prop. 2.5, Thm 3.5(ii) and the statement list of §3.
  - Watanabe, arXiv:2201.13005v2 (ISIT 2022), full text: the critical-rate definition,
    Props. 2–3, and the BSDS formula (8).
  - All eight earlier attempts in this folder.
- **Already known.**
  - The class criterion: Watanabe Props. 2–3.
  - The sufficiency computation: WGW (2.34).
  - Saturation at $R\ge H_P(X|Y)$ under WGW's matching condition: Thm 3.5(ii).
- **Not found.**
  - The converse statement: SHA meets $H(Z|Y)$ *only* in the posterior-sharpening class (Claims 2–3).
  - The intrinsic description $Q\propto P\,P_{Z|Y}^\lambda e^{a+b}$.
  - The exact general-alphabet critical rate $H_P(Z|Y)$ for that class, with merged classes.
  - The unconditional binary case-(ii) critical rate.

  The novelty is modest. The sufficiency direction is a specialization of WGW Lemma 2.6.
- **Correction for the problem file.** The bullet "Centralized-exponent threshold and approach
  to saturation (2026-12-03)" presents the likelihood-class criterion as new. Its core is
  Watanabe 2022, Props. 2–3: the Han term reaches $D$ only without merging inequivalent
  classes, and merging equivalent classes is free. The codex contribution is the stochastic-$U$
  "iff" form and the thresholds.

## References

- Prior attempts: `2026-11-28-claude-opus-5-5-binary-claim-survey.md`,
  `2026-11-28-claude-opus-5-5-second-opinion.md`, `2026-12-02-codex-open-network.md`,
  `2026-12-03-codex-attack-dht.md` (Claims 1–2 used and extended),
  `2026-12-05-sol-lit-audit.md`, `2026-12-06-claude-opus-5-5-check-han-class-criterion.md`,
  `2026-12-06-gemini-4-neon-zero-rate-slope.md`,
  `2026-12-08-claude-opus-5-5-tad-saturation.md` (Dead end 3 addressed here).
- S. Watanabe, "On sub-optimality of random binning for distributed hypothesis testing,"
  *Proc. IEEE ISIT*, Espoo, 2022, pp. 2708–2713; arXiv:2201.13005v2.
- Z. Wen, A. Gohari, M. Wigger, arXiv:2608.23465v3 (19 Oct 2026), Lemma 2.6, Thms 2.2, 3.5, 4.1;
  unrefereed.
- H. Shimokawa, T. S. Han, S. Amari, "Error bound of hypothesis testing with data
  compression," *Proc. IEEE ISIT*, 1994.
- T. S. Han, *IEEE Trans. Inf. Theory* 33(6), 1987.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, 2004, §5.5.3 (KKT under Slater).
