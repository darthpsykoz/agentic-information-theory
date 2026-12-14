---
problem: reverse-epi-log-concave-constant
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee report on the four "new theorems" in
[2026-12-13-gemini-4-neon-audit-and-extensions.md](2026-12-13-gemini-4-neon-audit-and-extensions.md),
written as Claims 2–5 of that file. I call them Theorems 1–4 below. I took $C_1^*=2$
([2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md)) as given, since two earlier
referees confirmed it. I re-derived every other step on paper. I wrote four independent
numerical scripts, `code/referee3_*.py`.

**Headline findings.**
1. **The main Rényi-2 inequality is not new.** It is a special case of J. Li,
   *Studia Math.* 242 (2018), Theorem 3.3. There, for any log-concave density on
   $\mathbb R^n$ (symmetry not needed), $v\mapsto e^{h_2(v\cdot X)}$ is a norm. Take
   $X=(X_1,X_2)$ with independent coordinates. Then the triangle inequality is exactly
   $e^{h_2(X_1+X_2)}\le e^{h_2(X_1)}+e^{h_2(X_2)}$, and Li's version even allows dependence.
   Lemma 2.1 ($h-h_2\le1-\log2$) is the 1-D case of the Fradelizi–Madiman–Wang Rényi
   comparison. The attempt's proof is correct. The two-law equality characterisation and the
   short hazard-rate proof appear to be new.
2. **There is a constant slip in Theorem 2.** Step 3.4 writes $8(48\eta_1)^{1/4}<22$. The
   correct bound is $8\sqrt{8A}\le8(384\eta_1)^{1/4}\approx35.4\,\eta_1^{1/4}$. The final
   constants 45 and 225 still hold, because the other branch already needs 40.
3. **Theorem 3 is correct but much weaker than its headline.** The constant $805$ is proved
   only for $\varepsilon\le10^{-32}$. The "universal" constant $4\times10^8$ is the trivial
   bound $\|\cdot\|_1\le4$ written as $4\times10^8\varepsilon^{1/4}$ for
   $\varepsilon>10^{-32}$. The real quantitative content is Step 4.1, which holds for
   $\varepsilon\le10^{-4}$, plus a weak orientation-exclusion step.
4. **The $\mathbb R^d$ Shannon "sharp for every $d$" claim is false for $d\ge2$.** The
   witness fails, because flipping two coordinates (an $\mathrm{SL}(d)$ map) gives
   $(2^{d-2}\cdot1.5861^2)^{1/d}<2$. Moreover, the best existential constant is strictly
   below 2 for every $d\ge2$ (D5). The claim holds at $d=1$, where $\mathrm{SL}(1)=\{1\}$, and
   the Rényi-2 version is sharp in every $d$.
5. **The three-summand value is correct, but the configuration is not extremal.** The value
   is $16/3\cdot e^{-\sqrt e E_1(1/2)}=2.11925752034482\ldots$, confirmed to 50 digits. The
   configuration $E_1-0.84(E_2+E_3)$ gives $2.13116$, so $C_{1,3}^*\ge2.1311$. The attempt
   asserts that $C_{1,k}^*$ is monotone in $k$ but never proves it. It is true, by the
   attempt's own Lemma 5.1.

| Theorem / sub-claim | Verdict | Error location / note |
|---|---|---|
| T1 Rényi-2 inequality $e^{h_2(X+Y)}\le e^{h_2(X)}+e^{h_2(Y)}$ | **CONFIRMED, NOT NEW** | Proof correct. Known: Li 2018 Thm 3.3 (via Busemann–Ball). Common-law and iid cases: Han et al. 2026 Thm 3, Melbourne–Tkocz Thm 6.1. |
| T1 equality: exactly pairs of one-sided exponentials | **CONFIRMED** | Appears new; elementary. |
| T1 Lemma 2.1 $s_ZT_Z\le1$, equality iff exponential or asymmetric Laplace | **CONFIRMED, NOT NEW** | Fradelizi–Madiman–Wang (quoted as MT Cor. 6.2 with $c(1)/c(2)=e/2$). The tent-mixture proof is valid. |
| T1 $k$-summand bound, sharp constant 1 | **CONFIRMED (trivial)** | Immediate from the norm property; sharpness only as a supremum for $k\ge3$. |
| T1 asymmetric Rényi-2 curve | **CONFIRMED (trivial)** | Squaring of T1. |
| T2 KL/L¹ bound for $Z^*$: $(e-1)\sqrt{6\eta_1}$, $3\eta_1^{1/4}$ | **CONFIRMED** | |
| T2 layer-cake identity (S4) | **CONFIRMED** | Also checked by quadrature on asymmetric Laplace laws (exact match). |
| T2 $45\,\eta^{1/4}$ and $225\,\eta^{1/4}$ | **CONFIRMED-WITH-REPAIRS** | Step 3.4: $8(48\eta_1)^{1/4}$ must be $8(384\eta_1)^{1/4}\approx35.4$. Conclusion unaffected. The embedded check `8*(48**0.25)<22` encodes the slip. |
| T3 Step 4.1 ($\varepsilon\le10^{-4}$): $r-1\le14\sqrt\varepsilon$, $\eta_X\le25\varepsilon$, $\eta_Y\le3\varepsilon$ | **CONFIRMED** | Every constant rechecked. The $\sqrt\varepsilon$ order for $r-1$ is attained by unequal-scale exponentials. |
| T3 $805\,\varepsilon^{1/4}$ for $\varepsilon\le10^{-32}$ | **CONFIRMED (vacuous range)** | The exclusion step loses a square root (Gibbs plus Cauchy–Schwarz), hence the $10^{-32}$ threshold. |
| T3 $4\times10^8\varepsilon^{1/4}$ for all $\varepsilon$ | **CONFIRMED (trivial)** | This is the bound $\le4$ rewritten. "Explicit rate" overstates it. |
| T4 Lemma 5.1 (infimal convolution) | **CONFIRMED** | Likely folklore; not searched exhaustively. |
| T4 $\Phi(\lambda)<2$, $\Phi=2-\Omega((1-\lambda)^2)$, $\Phi(0^+)=1$ | **CONFIRMED** | Strictness also follows qualitatively from codex Claim 3. |
| T4 $h(S_3)$ closed form, $C_{1,3}^*\ge2.11926$ | **CONFIRMED** | Not extremal: $C_{1,3}^*\ge2.13116$. |
| T4 $C_{1,k}^*\uparrow2\pi/e$ | **CONFIRMED-WITH-REPAIRS** | Limit and upper bound correct. Monotonicity is not argued; repair via Lemma 5.1 (D4). |
| T4 $\mathbb R^d$ Shannon corollary: constant 2, "sharp for every $d$" | **REFUTED (sharpness, $d\ge2$)** | The bound itself is a trivial tensorisation and is correct. Sharpness fails for $d\ge2$. |
| T4 $\mathbb R^d$ Rényi-2 corollary, sharp | **CONFIRMED-WITH-REPAIRS** | True; sharpness needs the Cauchy–Schwarz argument (D5), which the attempt does not give. |

**Recommendation for the planned paper.**

| Item | Recommendation |
|---|---|
| T1 inequality | **Remark only**, attributed to Li (2018) and placed against Melbourne–Tkocz and Han et al. It must not be presented as new. The hazard-rate proof can appear as a remark ("a direct proof from the hazard identities of Section X"). |
| T1 equality characterisation (two laws, independent) | **Small numbered proposition or remark.** New but minor. Lean-gate it if numbered. |
| Lemma 2.1 | **Remark** citing Fradelizi–Madiman–Wang. Drop the "4-line Choquet proof" novelty framing. |
| T1 $k$-summand and Rényi-2 curve | **Drop**, or fold into the T1 remark in one sentence. |
| T2 (Gini–entropy stability, $45\eta^{1/4}$) | **Optional numbered proposition** (appendix level), with the repaired constant. It is correct and new insofar as the Gini–entropy inequality is new. The constants are very loose: observed distance$/\eta^{1/4}\le0.55$ against 45. |
| T2 layer-cake identity (S4) | **Lemma** inside the T2 proof if T2 is kept. |
| T3 Step 4.1 | **Include as a numbered lemma/proposition** ("near-equality forces equal Gini scale at rate $\sqrt\varepsilon$ and exponential shape at rate $\varepsilon$"). This is the solid quantitative content. |
| T3 L¹ rate $\varepsilon^{1/4}$ | **Remark only**, unless the orientation exclusion is redone without the square-root loss. As written, the honest statement is "$O(\varepsilon^{1/4})$ with constant $4\times10^8$". Never quote 805 without the $10^{-32}$ range. |
| T4 Lemma 5.1 and $\Phi(\lambda)$ bounds | **Remark or short corollary.** |
| T4 three-summand contrast | **Remark/example**, with the value labelled as a lower bound. Report the better $2.1311$ if numerically certified. State monotonicity with the Lemma 5.1 argument. |
| T4 $\mathbb R^d$ Shannon corollary | **Drop.** It is trivial tensorisation, and the sharpness claim is false for $d\ge2$. |
| T4 $\mathbb R^d$ Rényi-2 corollary | **Drop**, or give it one sentence. It is subsumed by tensorising Li's norm result. |

## Approach

I read the target, the codex solution and both earlier referee files, then re-derived each step
in the order Claim 2 → Claim 5 of the target. I checked every explicit constant in exact or
40-digit arithmetic. I tested the inequalities on random and adversarial log-concave densities
and on near-extremal families. For novelty I read the primary sources that the target cites or
that the problem suggests, through arXiv (versions listed in References).

## Claims

1. **[proved]** T1's proof is correct: $1/T_S\le1/T_X+1/T_Y$, equivalently
   $e^{h_2(X+Y)}\le e^{h_2(X)}+e^{h_2(Y)}$, with equality iff $X,Y$ are both translated or
   reflected one-sided exponentials (any scales, any orientations). (D1)
2. **[proved]** The T1 inequality is a special case of Li (2018), Theorem 3.3. That theorem
   states that $C_1(f)$ is a convex body with radial function $e^{-h_2(v\cdot X)}$ for every
   log-concave $f$ on $\mathbb R^n$. Apply it to the product density of $(X,Y)$ with
   $v=(1,1)$. Lemma 2.1 is the $n=1$, $(\alpha,\beta)=(1,2)$ case of the
   Fradelizi–Madiman–Wang comparison. (Novelty check)
3. **[proved]** T2 holds with the stated constants 45 and 225. Step 3.4 contains an
   arithmetic slip: $\sqrt{8A}\le(384\eta_1)^{1/4}$, not $(48\eta_1)^{1/4}$. The corrected
   branch constant $35.42<40$ leaves $43<45$. (D2)
4. **[proved]** T3's Step 4.1 bounds and the $805\varepsilon^{1/4}$ bound
   ($\varepsilon\le10^{-32}$) hold. The orientation-exclusion threshold is exactly
   $\varepsilon<5.27\times10^{-32}$. The universal $4\times10^8$ bound is the trivial bound.
   (D3)
5. **[proved]** $h(E_1-E_2+E_3)=1+\log4-\tfrac{\sqrt e}{2}E_1(\tfrac12)$, and the ratio
   is $2.1192575203448210635\ldots$ (50-digit quadrature agrees with the closed form to
   $3\times10^{-51}$).
6. **[proved]** (numerical, 20-digit quadrature) $N(E_1-a(E_2+E_3))/(N(E_1)+2N(aE))=2.13116$
   at $a=0.84$. Hence $C_{1,3}^*\ge2.1311$, and the alternating equal-scale configuration is
   not optimal. This was computed by adaptive mpmath quadrature without interval enclosure, so
   for a paper it should be relabelled "numerically computed" or certified.
7. **[proved]** $C_{1,k}^*$ is nondecreasing in $k$, so $C_{1,k}^*\uparrow2\pi/e$ holds.
   (D4; this repairs a missing step.)
8. **[proved]**, conditional on codex Claim 3 (confirmed by two referees). For each $d\ge2$
   there is $c_d<2$ such that every affine-product pair admits
   $T_1,T_2\in\mathrm{SL}(d)$ with $N(T_1X+T_2Y)\le c_d(N(X)+N(Y))$. So the target's
   "constant 2 is sharp for every $d\ge1$" is false for $d\ge2$. The target's witness fails
   explicitly. (D5)
9. **[proved]** The $\mathbb R^d$ Rényi-2 constant 1 is sharp for every $d$. For
   $X\overset d=Y$ with i.i.d. exponential coordinates, every $T_1,T_2\in\mathrm{SL}(d)$ gives
   $e^{h_2(T_1X+T_2Y)/d}\ge e^{h_2(X)/d}+e^{h_2(Y)/d}$, by Cauchy–Schwarz. (D5)

## Details

### D1. Theorem 1 (Rényi-2), re-derivation

I write $T_Z=2\int f_Z^2$, so $e^{h_2(Z)}=1/\int f_Z^2=2/T_Z$, matching the target.

- *Identities.* Let $U,V$ be the survival functions of $|X-X'|,|Y-Y'|$. On $(0,\infty)$ we
  have $-U'=2f_{\Delta X}$. Then
  $\int_0^\infty U'V'=4\int_0^\infty f_{\Delta X}f_{\Delta Y}=2\int_{\mathbb R}f_{\Delta X}f_{\Delta Y}=2f_{\Delta S}(0)=2\int f_S^2=T_S$.
  The hazard $\alpha=-U'/U$ is nondecreasing because $U$ is log-concave (Prékopa).
  Continuity of $f_{\Delta X}$ gives $\alpha(0)=2f_{\Delta X}(0)=T_X$.
- *Chain.* Under $\nu=UV\,dt/H$, Chebyshev's association inequality applies to the two
  nondecreasing functions: $E_\nu[\alpha\beta]\ge a_1a_2$. Integrability holds because
  $a_1a_2<\infty$ and $E_\nu[\alpha\beta]=T_S/H$. Then
  $a_1+a_2=\frac1H\int-(UV)'=1/H$, and $a_i\ge$ initial hazard. Hence
  $T_S\ge a_1a_2/(a_1+a_2)=(a_1^{-1}+a_2^{-1})^{-1}\ge(T_X^{-1}+T_Y^{-1})^{-1}$. Correct.
- *Equality.* Equality forces $a_1=T_X$, $a_2=T_Y$, because the harmonic sum is strictly
  monotone in each argument. A continuous nondecreasing $\alpha$ with $E_\nu\alpha=\alpha(0)$
  is constant on $[0,B)$. A finite $B$ would contradict $UV(B^-)=0$, so $|X-X'|\sim$
  Exp. Then $G_X=1/T_X\ge s_X\ge G_X$, by Lemma 2.1 and the codex Gini bound, so $X$ is a
  one-sided exponential. The converse ($T_S=1/(c_1+c_2)$) I checked by hand for both
  orientations, e.g. Gamma(2): $1/\int f^2=4=2+2$.
- *Lemma 2.1.* $p_t(u)=\min(u/t,(1-u)/(1-t))$ has $\int p_t=1/2$ and $\int\log p_t=-1$. The
  Green representation $t(1-t)p_t(u)=\min(u(1-t),t(1-u))$ is right, and so is the mass
  $\nu([0,1])=2\int p=T$. Jensen gives $h\le1-\log T$. For equality, a non-Dirac mixing
  measure makes $t\mapsto p_t(u)$ non-constant on a positive-measure set of $u$, so strict
  Jensen holds. Asymmetric Laplace $(a,b)$: $h=1+\log(a+b)$,
  $h_2=\log(2(a+b))$, so $h-h_2=1-\log2$. Correct.
- *Corollaries.* The $k$-summand bound follows by induction (Prékopa), or from the norm
  property. Sharpness: put two exponentials and let the other scales go to 0; $L^2$-continuity
  of mollification gives the limit. For $k\ge3$ the value 1 is approached, not attained
  (e.g. Gamma(3): $16/3<6$). The Rényi-2 curve is algebra.

### D2. Theorem 2 (Gini–entropy stability), re-derivation

With $s_Z=1$ we have $M\in[e^{-1},1]$.

- (S1): $A\le\sqrt{6\eta_1}$ from codex: if $q<1/4$, $\eta_1\ge A/8$ and $A<1/4$; if
  $q\ge1/4$, $\eta_1\ge A^2/6$. Correct.
- (S2): $E[Z^*]=\int_0^1(1-v)/p^*(v)\,dv=\int e^{\ell}$ (Tonelli with $Q^*(0^+)=0$).
  Hence $\mathrm{KL}=\int(e^\ell-1)\le(e-1)A$, using $\ell\le\ell(0^+)\le1$ and the chord bound.
- (S3): Pinsker gives $\sqrt{2(e-1)}\,6^{1/4}=2.9013\le3$. Correct.
- (S4): conditional distance $a/4+(b^2/12+d^2)/a$ (re-derived). With
  $d^{*2}-d^2=a_{12}b_{12}$, the joint level density $L(v_1)L(v_2)$ cancels $1/L(v_1)$.
  Correct. Numerically, on AL(1,1), AL(1,0.25) and AL(2,0.5), $G^*-G$ equals the double
  integral to 6 digits.
- Step 3.3. Superlevel endpoints are concave in $t$; $M\,L(Me^{-t})\ge\frac{e}{e+1}\min(t,1)$;
  $\int_0^u\min(t,1)e^{-t}\ge\min(u,1)^2/(2e)$; and $e^{-\max}\ge e^{-s-r}$ with $M\le1$ gives
  (S6). The $L^1$ bound (S5) is $\int|\{g>v\}\triangle\{f^*>v\}|dv$. Mass conservation and
  (S7) check out: the integral of $|\ell(u)|+|\ell(u+u_1/2)|$ over $(0,u_1/2)$ is at most
  $2A$, and at least $u_1^2/4-\delta u_1/2$. In (S8) the integration by parts plus the
  layer-cake formula gives the mass of $\{f>Me^{-\delta}\}=u_1$. All correct.
- **Step 3.4, error.** "If $I_{\tilde a}\le4\sqrt{8A}$ then
  $2I_{\tilde a}\le8(48\eta_1)^{1/4}<22\eta_1^{1/4}$." But
  $\sqrt{8A}\le\sqrt8(6\eta_1)^{1/4}=(384\eta_1)^{1/4}$. The writer used $8^{1/4}$ for
  $8^{1/2}$. The correct bound is $2I_{\tilde a}\le8(384)^{1/4}\eta_1^{1/4}=35.414\,\eta_1^{1/4}$.
  The other branch gives $2I_{\tilde a}\le2(2000(e+1))^{1/3}\eta_2^{1/3}=39.04\,\eta_2^{1/3}<40\eta^{1/4}$,
  so the combination is still $\le(40+3)\eta^{1/4}=43\eta^{1/4}<45\eta^{1/4}$. **Conclusion
  unaffected.** The embedded check `assert 8 * (48 ** 0.25) < 22.0` should become
  `8 * 384 ** 0.25 < 40`.
- Median step. $|F_g-F_E|\le\delta/2$ rules out $m_g<0$ when $\delta\le1/2$. Also
  $|m_g-\log2|\le-\log(1-\delta)\le2\delta$ and the shift cost is $2(1-e^{-|\Delta|})$, giving
  $5\delta$. Correct. The large-$\eta$ fallbacks ($45\cdot240000^{-1/4}=2.033>2$ and
  $180\eta^{1/4}>2$) are correct.
- Looseness. On 13 near-exponential laws (truncated exponentials, Gamma, Weibull, asymmetric
  Laplace, flat-cap) the observed ratios were: distance$/\eta^{1/4}\le0.53$ against 45 and 225,
  and $\|f^*-E\|/\eta_1^{1/4}\le0.31$ against 3. For AL$(1,b)$ the distance is $\asymp\eta$,
  so the exponent $1/4$ is far from sharp in the $\eta_2$ direction.

### D3. Theorem 3 (stability of $C_1^*=2$), re-derivation

Normalisation: $G_Y=1$, ratio $=s_S^2/(s^2+b^2)=2(1-\varepsilon)$ and
$\delta=-\frac12\log(1-\varepsilon)\in[\varepsilon/2,\varepsilon]$.

- Branch 1 ($r\ge9/4$): ratio $\le1.9933053<1.9934$, so $\varepsilon\ge0.0033$. Correct.
- Branch 2 ($LM_S>1/2$): $s^2+b^2-2L^2<2L^2\varepsilon/(1-\varepsilon)\le4.1\varepsilon$.
  Also $r^2+1-2L^2=(r-1)(7r-1)/9\ge\frac23(r-1)$. These give $r-1\le6.15\varepsilon$,
  $s-r\le2.05\varepsilon$ and $b-1\le2.05\varepsilon$. Correct.
- Branch 3. I re-derived
  $2\delta\ge1+\log\frac{s^2+b^2}{2L^2}-\frac{r+(1-L^2)t/(1+t)}{L}$ from (1) and (2), and the
  split into $\Delta_b+\Delta_s+\Delta_P$, where $\Delta_P$ comes from
  $\log z\ge2(z-1)/(z+1)$. Box bounds: $(97/16+289/72)(17/12)(13/4)=46.39<47$, and
  $12.34<13$ on $[0,k]^2$. Row 3 of the certificate exceeds $1/100$, which forces $y<k$.
  Rows 1–2 give $P\ge\frac{100}{729}\max(y,x)^2$, hence $\max(y,x)\le13.77\sqrt\varepsilon$.
  The $\log s$-derivative bound is $1-\frac{145}{816}=0.822>4/5$. Then
  $\eta_X\le x^2/9+\log(sd/r)\le24.28\varepsilon$, and the $\Delta_b$ step gives
  $b^2-1<5\varepsilon$. All correct. (I re-ran the codex certificate: minima
  $0.016575$, $0.0243$, $0.016575$.)
- Step 4.2. The $L^1$ bound $\|f_{aE}-f_E\|_1=2(a-1)a^{-a/(a-1)}$ is re-derived, and
  $a^{-a/(a-1)}\le e^{-1}$ because $a\log a\ge a-1$. Totals: $225\sqrt5+3.3=506.4<508$,
  $225\cdot3^{1/4}=296.1<297$. Exclusion: for Gamma(2), $E(Z-m)_+=(m+2)e^{-m}$ and the test
  value is $1.623146<1.6232$. $W\le5|z-1/2|$. $\mathrm{Var}(U)\le G_U^2$ holds (IFR implies
  coefficient of variation $\le1$, via the single-crossing lemma against the increasing weight
  $2t$). The moment sum is $<16$. This gives $\tau\ge1.2197\times10^{-5}$ and the threshold
  $\varepsilon<5.27\times10^{-32}$. Correct.
- **Assessment.** All steps are right. The theorem as headlined is much weaker than it reads.
  The orientation exclusion uses a first-order (Cauchy–Schwarz) estimate and loses a square
  root, which pushes the 805-constant regime to $\varepsilon\le10^{-32}$. Outside it the
  "explicit rate" is $4\le4\times10^8\varepsilon^{1/4}$, which is content-free. The fix is to
  exclude equal orientations inside Branch 3 directly. Near equality, (1) forces the sum to
  be near Laplace, while equal orientations force it near Gamma(2). A second-order
  continuity-of-entropy estimate for log-concave laws would do this. Also, the target's rate
  $\varepsilon^{1/4}$ is probably not sharp. Unequal-scale exponentials give distance
  $\asymp\sqrt\varepsilon$, and the $r-1\le14\sqrt\varepsilon$ order is attained by them
  ($c=1.05$: $r-1=0.05$, $\sqrt\varepsilon=0.0244$).
- Numerical sanity check of Step 4.1 on five Gamma/exponential pairs (with $\varepsilon$
  from adaptive quadrature): all three inequalities hold with large room. The pairs have
  $\varepsilon\in[6\times10^{-4},6\times10^{-2}]$, so they also hold outside the proved
  range.

### D4. Theorem 4, re-derivation

- Lemma 5.1. $\partial V(z)\subset[-\alpha,\alpha]$ on $(x_-,x_+)$, so $V_\alpha=V$ there.
  Outside, the triangle inequality gives $e^{-V_\alpha(z)}\le M_Xe^{-\alpha(z-x_\pm)}$, so
  $Z_\alpha\le1+2M_X/\alpha$. Gibbs then gives the bound. Correct. It needs only $E|Y|<\infty$.
- $\Phi(\lambda)$. The lower bound comes from AL$(1,\lambda)$. The upper bound uses
  $M_X\le1/s_X$, $E|Y-m_Y|\le G_Y\le s_Y$ and $\alpha^*=\sqrt{1+2/\lambda}-1$, so
  $\Phi\le1+O(\sqrt\lambda)$. The strict bound comes from Step 4.1 ($s,b\in[1,1+15\sqrt\varepsilon]$).
  Correct. Grid check: lower $\le$ upper for all tested $\lambda$.
- $S_3$. The density $\frac14e^z$ for $z\le0$ and $\frac{2z+1}{4}e^{-z}$ for $z\ge0$ is
  re-derived. Closed form and ratio confirmed to 50 digits.
- **Monotonicity (repair).** The target asserts "$C_{1,k}^*\uparrow2\pi/e$" but proves only
  the upper bound (Melbourne–Nayar–Roberto) and the Gamma$(k)$ limit. To fix it, add
  $\epsilon W$ to an optimal-ish $k$-configuration. Then
  $h(S)\le h(S+\epsilon W)\le h(S)+\inf_\alpha[\log(1+2M_S/\alpha)+\alpha\epsilon E|W|]\to h(S)$
  by Lemma 5.1, and $N(\epsilon W)\to0$, so $C_{1,k+1}^*\ge C_{1,k}^*$. This also gives
  $C_{1,4}^*>2$, which the target does not cover: it treats only $k=3$ and $k=5$.
- Not extremal at $k=3$. In the family $E_1-a(E_2+E_3)$ the ratio is $2.11563$ at $a=0.7$,
  $2.12994$ at $0.8$, $2.13116$ at $0.84$, $2.13115$ at $0.85$, $2.12939$ at $0.9$ and
  $2.11926$ at $1$. The target never claims extremality, but a paper should not suggest it.

### D5. The $\mathbb R^d$ corollaries

- The construction is correct: $\det D_1=1$ because $N(\tilde U)=N(X)$, the coordinates of
  $T_1X+T_2Y$ are independent, and the geometric-mean step holds. It is a direct
  tensorisation of the 1-D results.
- **Shannon sharpness fails for $d\ge2$.** The natural reading of "sharp" for an existential
  statement is that the best $C_d$ with "for all pairs there exist $T_1,T_2\in\mathrm{SL}(d)$
  with $N\le C_d(N(X)+N(Y))$" equals 2. The witness $X=(E_j)$, $Y=(-E'_j)$ fails, because
  $F=\mathrm{diag}(-1,-1,1,\dots,1)\in\mathrm{SL}(d)$ turns two Laplace coordinates into
  Gamma(2) coordinates. The ratio becomes $(2^{d-2}\cdot1.586109^2)^{1/d}$, which is
  $1.586$ ($d=2$), $1.714$ ($d=3$) and $1.909$ ($d=10$).

  The constant is also not sharp for any other pair. Let
  $\kappa:=\sup_{P,Q}\min\{r(P,Q),r(P,-Q)\}$ over independent 1-D log-concave $P,Q$, where
  $r=N(\text{sum})/(N(P)+N(Q))$. Then $\kappa<2$. Otherwise codex Claim 3, applied to both
  $(P_n,Q_n)$ and $(P_n,-Q_n)$ (same normalisation), forces
  $\tilde Q_n\to-\sigma(E'-\log2)$ and $\tilde Q_n\to+\sigma(E'-\log2)$, which differ.

  Now take any affine-product pair in the target's canonical coordinates, with ratios
  $r_j\le2$, and the flipped ratios $r'_1,r'_2$. Then
  $\min(\mathrm{GM}(r),\mathrm{GM}(r'))\le2\min(r_1,r'_1)^{1/d}/2^{1/d}\le2(\kappa/2)^{1/d}<2$.
  So $C_d\le2(\kappa/2)^{1/d}<2$ for every $d\ge2$. At $d=1$, $\mathrm{SL}(1)=\{1\}$ and the
  statement is exactly $C_1^*=2$, which is sharp.
- **Rényi-2 sharpness holds in every $d$**, but needs an argument the target does not give.
  Write $\int f_{X+TY}^2=\int g_X\,(g_Y\circ T^{-1})$ with $g$ the autocorrelations and
  $\det T=1$. Cauchy–Schwarz gives $\le\|g_X\|_2\|g_Y\|_2$. For $X\overset d=Y$ this is the
  value at $T=I$. For exponential coordinates it equals $4^{-d}$, i.e.
  $e^{h_2/d}=4=2+2$. Since $h_2$ is $\mathrm{SL}$-invariant, the infimum over
  $(T_1,T_2)$ attains the bound.

## Dead ends

- I first explored $k=3$ with an FFT grid search. A grid step of $0.004$ biased the entropy
  by about $\pm0.01$ near the exponential jumps: it gave $2.1114$ at the closed-form point
  and a spurious $2.140$ elsewhere. I replaced it with mpmath quadrature (Claim 6). Grid
  values near jumps should not be quoted to more than two decimals.
- I tried to find a Rényi-2 counterexample by hill-climbing over 2-piece potentials with
  truncations, in both orientations. Every run converged to $R\approx1$ at near-exponential
  shapes, within grid error ($\sim2\times10^{-3}$). This is consistent with the known theorem,
  so it is not a novelty or validity concern.

## Verification

All scripts live in `attempts/reverse-epi-log-concave-constant/code/`. I ran them from that
directory with system Python 3 (numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1 installed in a
scratch directory and passed via `PYTHONPATH`). No `__pycache__` was created.

| Command | Runtime | Key output |
|---|---|---|
| `python3 referee3_renyi2.py 400 3` | 3.9 s | Exponential pairs (both orientations, scales 1:1, 1:3, 0.5:2.5): $R\in[0.9968,1.0000]$ (exact 1; grid error). AL inputs: $R=0.80,0.849$ with $sT=1.00000$. 332 random pairs: $\max R=0.99998$, $\max sT=1.00001$. Hill-climb best $R=1.00000$. |
| `python3 referee3_gini_stability.py` | 6.4 s | 13 laws: all KL bounds hold; distance$/\eta^{1/4}\le0.53$ (vs 45/225). (S4) identity: $0.500000=0.500000$, $0.200000=0.200000$, $0.400000=0.400000$. |
| `PYTHONPATH=… python3 referee3_stability_constants.py` | 0.8 s | $8\cdot384^{1/4}=35.414$ (target wrote $8\cdot48^{1/4}=21.06$). Branch-1 ratio $1.9933053$. Gibbs value $1.62314593$. $\tau_{\min}=1.21966\times10^{-5}$, threshold $\varepsilon<5.269\times10^{-32}$. Step 4.1 holds on five pairs. $\Phi$ lower $\le$ upper. |
| `PYTHONPATH=… python3 referee3_three_summand.py` | 59 s | $h(S_3)$: quadrature $=$ closed form $=1.924839044878025384418\ldots$ (diff $2.7\times10^{-51}$). Ratio $2.1192575203448210635$. Gamma(5) $2.00918346$. Gamma$(10^4)$ $2.3113006$ vs $2\pi/e=2.3114547$. $E_1-0.84(E_2+E_3)$: $2.13116462$. Flip ratios $<2$ for $d=2,3,4,10$. |
| target's embedded script | 0.05 s | "ALL CHECKS PASSED", but it asserts the incorrect `8*(48**0.25)<22`. |
| `python3 reverse_epi_certificate.py` | 0.03 s | Bernstein minima $0.016575$, $0.0243$, $0.016575$ (codex certificate, re-run). |

What these computations do *not* establish: the grid checks have discretisation error of
about $10^{-3}$ and are evidence, not proofs. The $k=3$ value $2.13116$ is double-checked
non-interval quadrature. Every [proved] analytic claim above rests on the written
re-derivations, not on the numerics.

## Novelty check

Sources read (versions below) and searches run:
"Rényi entropy order 2 sums log-concave intersection body norm triangle inequality",
"Jiange Li Rényi entropy power inequality and a reverse Busemann symmetric log-concave",
plus the target's own searches.

- **J. Li (arXiv:1704.02634v1; Studia Math. 242 (2018) 303–319), Theorem 3.3.** For any
  log-concave density $f$ on $\mathbb R^n$, not necessarily symmetric, the cross-section body
  $C_1(f)$ is a symmetric convex body. Its radial function is
  $\rho_{C_1f}(v)=N_2^{-1/2}(v\cdot X)=e^{-h_2(v\cdot X)}$ (p. 8 of v1). The proof applies
  Busemann's theorem for symmetric log-concave functions (Ball) to the autocorrelation
  $\hat f$. Convexity of $C_1(f)$ means $v\mapsto e^{h_2(v\cdot X)}$ is a norm. With
  $X=(X_1,X_2)$ having independent log-concave coordinates (a log-concave product density),
  the triangle inequality for $e_1+e_2$ is exactly T1's inequality. Li–Marsiglietti–Melbourne
  (arXiv:1901.10616v2, p. 3) state explicitly that "the $r=2$ case was soon verified in [Li]".
  **T1's inequality is therefore known, even for dependent jointly log-concave pairs.**
  Li does not discuss equality cases, so the independent two-law equality characterisation
  appears new.
- **Melbourne–Tkocz (arXiv:2005.10930v1), Theorem 6.1.** For iid log-concave $X,Y$ and
  $\alpha\in[2,\infty]$: $h_\alpha(X-Y)\le h_\alpha(X)+d\log2$. Their proof uses
  $h_\infty(X-Y)=h_2(X)$, the same autocorrelation identity as the target. Corollary 6.2
  (quoting Fradelizi–Madiman–Wang) gives $h_1\le h_2+\log(c(1)/c(2))=h_2+1-\log2$, which is
  the target's Lemma 2.1.
- **Han–Zhan–Zhou–Zhu (arXiv:2610.15716v1), Theorem 3.** For a common law and $a,b>0$,
  $h_p(aX-bX')\le h_p(X)+n\log(a+b)$ for $1\le p\le\infty$. At $p=2$, $n=1$ this is T1 for
  two dilates of one law. Their open problem (60) in §VIII.A is the **Shannon** two-law
  question, not Rényi-2. So it is no evidence that the Rényi-2 two-law case was open, and
  the target's priority check ("appear to be genuinely new") missed Li (2018).
- Theorems 2 and 3 are stability results for the new Gini–entropy inequality and the new
  $C_1^*=2$. They are new to the extent those are new (assessed by the earlier referees).
  Lemma 5.1 is elementary and probably folklore; I did not find a precise source in a short
  search. The $k=3$ example is an explicit computation. I found no prior statement of it,
  but this is a limited check.

## What remains open

- Optimal exponents in T2/T3. The evidence suggests $\eta^{1/2}$ (or better) and
  $\varepsilon^{1/2}$ in place of $1/4$.
- An orientation-exclusion step in T3 that works for all $\varepsilon\le10^{-4}$, with a
  usable constant.
- The value of $C_{1,3}^*$ (at least $2.1311$), and whether $C_{1,k}^*$ is strictly
  increasing.
- The sharp existential constant $c_d<2$ for affine-product pairs in $d\ge2$, and the
  1-D quantity $\kappa$.
- The Shannon two-law inequality $e^{h(X+Y)}\le e^{h(X)}+e^{h(Y)}$ (Han et al. (60))
  remains open. The $\Phi(\lambda)$ lower bound would be sharp if it were true.

## References

- [2026-12-13-gemini-4-neon-audit-and-extensions.md](2026-12-13-gemini-4-neon-audit-and-extensions.md) (target).
- [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md); referee reports
  [2026-12-13-claude-opus-5-5-referee.md](2026-12-13-claude-opus-5-5-referee.md) and
  [2026-12-13-claude-opus-5-5-referee-2.md](2026-12-13-claude-opus-5-5-referee-2.md).
- J. Li, "Rényi entropy power inequality and a reverse," arXiv:1704.02634v1 (read). Published
  in *Studia Math.* 242 (2018) 303–319 (journal version not read). Theorem 3.3, Definition 3.3.
- J. Li, A. Marsiglietti, J. Melbourne, "Further investigations of Rényi entropy power
  inequalities and an entropic characterization of $s$-concave densities," arXiv:1901.10616v2
  (read; introduction p. 3).
- J. Melbourne, T. Tkocz, "Reversals of Rényi entropy inequalities under log-concavity,"
  arXiv:2005.10930v1 (read; Section 6, Theorem 6.1, Corollary 6.2). Journal version (IEEE
  Trans. Inf. Theory, 2021) not read.
- B.-X. Han, G. Zhan, C. Zhou, Z.-N. Zhu, "Sharp Rogers–Shephard inequalities for Rényi
  entropy," arXiv:2610.15716v1 (read; abstract, §I-B, Theorem 3, §VIII.A eq. (60)).
- M. Fradelizi, M. Madiman, L. Wang, "Optimal concentration of information content for
  log-concave densities," 2016 (not re-read; used via its statement in Melbourne–Tkocz
  Corollary 6.2).
- J. Melbourne, P. Nayar, C. Roberto, "Minimum entropy of a log-concave variable with fixed
  variance" (used for $C_{1,k}^*\le2\pi/e$, via the target and codex citations; not re-read).
- K. Ball, "Logarithmically concave functions and sections of convex sets in $\mathbb R^n$,"
  *Studia Math.* 88 (1988) (Busemann-type theorem used by Li; not re-read).
