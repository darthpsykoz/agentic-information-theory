---
problem: mac-second-order-region
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The Gaussian problem in this entry is now answered at every boundary point by two single-author
preprints of V. Y. F. Tan (arXiv:2608.18231 for the corners, arXiv:2609.18013 for the relative
interior of the sum face). Both are v1 and unrefereed. I checked the statements, formulas, worked
example and the rectangle-extraction step of the interior converse, and I give an independent
proof that the optimal power profile is unique. I did not check the Brascamp–Lieb/CLT part of
the converses line by line.

New material, all on related question (i), the discrete memoryless MAC:

- **Exact result for cooperation-tight MACs.** Suppose a product input attains the
  *cooperative* capacity. Then at sum-face points covered by that input with slack individual
  constraints, the second-order region is the half-plane given by the cooperative dispersion.
  For additive-noise MACs over finite abelian groups the region is exact at every boundary
  point.
- **Binary adder (erasure) MAC.** The sum-rate-optimal product input is unique (short proof).
  Coded time sharing therefore cannot help, so the best known inner bound at interior sum-face
  points has sum dispersion $\tfrac52\gamma\bar\gamma+\tfrac14\bar\gamma^2$ (units $\log^2 2$).
- **Correction to Kosut.** Kosut (arXiv v2, Sec. VI-A, eqs. (310)–(312)) evaluates the
  prior-work inner bound with the *conditional* covariance. That covariance has no
  $\bar\gamma^2/4$ term. Scarlett–Martinez–Guillén i Fàbregas point out that it cannot be
  attained without cooperation. The cited ensembles have the larger value above. *(Corrected
  2026-12-13 per `2026-12-13-claude-opus-5-5-referee.md`: Kosut's Fig. 3 actually plots the
  correct, larger variance, −1.6721 nats at γ=1/4. So the printed (312) is a typo only, and no
  figure or conclusion of Kosut's is affected. The rest of this bullet describes the printed
  formula, not the plotted curve.)* For the noiseless adder MAC it would claim second-order
  sum rate $0$ at every $\varepsilon$. The ensembles actually give $\tfrac12\Phi^{-1}(\varepsilon)$
  bits.

The converse for the binary adder MAC stays open. I give a quantitative heuristic, labelled as
such, for why Tan's Gaussian gain mechanism does not carry over to it.

## Approach

1. **Direct attempt on the stated (Gaussian) problem.** I checked the recent literature for
   2023–2026 resolutions. Both Tan preprints exist and have the claimed content (abstract pages
   and v1 PDFs read, details in References). The stated problem is therefore answered, subject
   to verification. I spent the remaining Gaussian effort on verification (Claims 1–3): exact
   re-derivations, an LP cross-check, Monte Carlo, a full check of Prop. 10, and one attempted
   counterexample (Dead end 1).
2. **Most consequential tractable item.** Tan's own outlook lists the general DM-MAC as the next
   challenge. The catalog's DM test case is the binary adder MAC. Two questions follow:
   - Which DM-MACs can be settled exactly with existing tools? The cooperation-tight class,
     Claims 4–5.
   - What is the true state of the art for the adder MAC? Claims 6–7, which correct the
     published comparison.

Units: nats unless stated. The catalog uses $\log_2$; offsets and $\sqrt V$ convert by dividing
by $\ln 2$. $C(a)=\tfrac12\ln(1+a)$, $V(a)=a(a+2)/(2(1+a)^2)$, $S=P_1+P_2$, $q=1+S$.

## Claims

1. **[proved — modulo the cited, unrefereed preprints]** *Status of the Gaussian problem.* Fix
   $\varepsilon\in(0,1)$ and use the catalog's definitions: per-codeword power constraints,
   average joint error.
   - **Relative interior of the sum face** ($R_1+R_2=C(S)$, $R_j<C(P_j)$), Tan 2609.18013,
     Thm. 4:
     $$\mathcal L=\Big\{L_1+L_2\le\Phi^{-1}(\varepsilon)\sqrt{V(S)+J_\varepsilon/q^2}\Big\},$$
     where $J_\varepsilon=J_{\min}(R^*)$ if $\varepsilon\le\tfrac12$ and $J_\varepsilon=P_1P_2$ otherwise.
   - **First corner** $(C(P_1),C(S)-C(P_1))$, Tan 2608.18231, Cor. 5: $\mathcal L=\{(L_1,L_2):
     \Pr[Z_1\le -L_1,\ Z_2\le-(L_1+L_2)]\ge 1-\varepsilon\}$. Here $Z\sim\mathcal N(0,V_{fc})$ with
     $V_{fc}=\begin{pmatrix}V(P_1)&\frac{P_1(2+S)}{2(1+P_1)q}\\ \cdot & V(S)+\frac{P_1P_2}{q^2}\end{pmatrix}$.
     The second corner follows by symmetry.
   - **Relative interiors of the faces $R_j=C(P_j)$:** the scalar AWGN result $\{L_j\le\Phi^{-1}(\varepsilon)\sqrt{V(P_j)}\}$.
   - **Remaining points of $\partial\mathcal C$:** the axis endpoints $(0,C(P_2))$ and
     $(C(P_1),0)$ give $\mathbb R\times(-\infty,\Phi^{-1}(\varepsilon)\sqrt{V(P_2)}]$ and its mirror
     image. Axis points with slack sum rate give $\mathbb R^2$. These were already derived in
     `2026-12-12-codex-new-r1-c.md`.

   Hence the catalog question, *as posed for the Gaussian MAC*, is resolved if the two preprints
   are correct. Neither has been refereed. Tan's acknowledgment discloses AI assistance (Codex,
   Claude), which makes independent checking more important, not less.
2. **[proved]** *Optimal profile: closed form, uniqueness, limits.* Take a relative-interior
   point, labelled so that $R_1\ge P_1C(S)/S$. Let
   $f(a)=\frac{C(S)-C(a)}{S-a}$, and let $x\in[0,P_1)$ be the unique root of $f(x)=R_2/P_2$.
   - **Minimum and minimizer.** $J_{\min}=P_2x$. The minimizing profile is unique and equals
     $\nu^*=\frac{P_2}{S-x}\delta_x+\frac{P_1-x}{S-x}\delta_S$.
   - **Proportional point.** At $R_1/R_2=P_1/P_2$ we have $x=0$ and $J_{\min}=0$. For
     $\varepsilon\le\tfrac12$ the optimal second-order sum rate there is
     $\Phi^{-1}(\varepsilon)\sqrt{V(S)}$: the MAC pays no second-order price compared with a
     single user of power $S$.
   - **Corner limit.** $J_{\min}\to P_1P_2$ as $R^*$ tends to either corner. This agrees with
     the sum-only envelope ($L_1\to-\infty$) of the corner region in Claim 1.

   Tan proves the two-point form only for his example (footnote 1, a Lagrangian argument). The
   prior attempt (`2026-12-12-codex-new-r1-c.md`, Claim 1) states the general form. Here I
   re-prove it, with the uniqueness step written out.
3. **[proved]** *Corner covariance.* The off-diagonal entry $V_{1,\Sigma}=P_1(2+S)/(2(1+P_1)q)$
   and the diagonal entries of $V_{fc}$ follow from an exact algebraic expansion of the two
   information densities for codewords on the power spheres (Details). Monte Carlo agrees to
   within sampling error.
4. **[proved]** *Theorem (cooperation-tight DM-MACs).*
   - **Setting.** $W$ is a DM-MAC with cooperative capacity
     $\bar C=\max_{P_{X_1X_2}}I(X_1X_2;Y)$, unique capacity-achieving output distribution
     $P_Y^*$, and conditional information variance
     $\bar V(P)=\sum_xP(x)\operatorname{Var}_{W(\cdot|x)}[\log\frac{W(Y|x)}{P_Y^*(Y)}]$.
     Let $\bar V_\varepsilon=\min\bar V$ over cooperative CAIDs if $\varepsilon\le\frac12$, and
     $\max\bar V$ otherwise.
   - **Hypotheses.** Some product $P_1\times P_2$ is a cooperative CAID with
     $\bar V(P_1\times P_2)=\bar V_\varepsilon$. The point $R^*$ satisfies $R_1^*+R_2^*=\bar C$,
     $0<R_1^*<I(X_1;Y|X_2)$ and $0<R_2^*<I(X_2;Y|X_1)$, all evaluated under $P_1\times P_2$.
   - **Conclusion.**
     $$\mathcal L(\varepsilon;R^*)=\{(L_1,L_2):L_1+L_2\le\sqrt{\bar V_\varepsilon}\,\Phi^{-1}(\varepsilon)\}.$$
5. **[proved]** *Corollary (additive-noise MACs over a finite abelian group $G$, $|G|=q$).* Let
   $Y=X_1+X_2+Z$ with $Z\sim P_Z$. Put $\bar C=\log q-H(Z)$ and $V_Z=\operatorname{Var}[\log P_Z(Z)]$.
   The capacity region is $\{R_1+R_2\le\bar C\}\cap\mathbb R_+^2$, and for every $\varepsilon\in(0,1)$:
   - for $0<R_1^*<\bar C$ on the face: $\mathcal L=\{L_1+L_2\le\sqrt{V_Z}\Phi^{-1}(\varepsilon)\}$;
   - at the corner $(\bar C,0)$: $\mathcal L=\{L_1+L_2^+\le\sqrt{V_Z}\Phi^{-1}(\varepsilon)\}$, and symmetrically at $(0,\bar C)$;
   - at axis points with slack sum rate: $\mathcal L=\mathbb R^2$.

   Examples: the noisy XOR MAC ($V_Z$ is the BSC dispersion) and $\mathbb Z_3$-additive MACs.
   The theorem also applies to the **noisy AND (multiplying) MAC** $Y=(X_1\wedge X_2)\oplus N$:
   - The product cooperative CAIDs are exactly $pq=\tfrac12$.
   - $\bar V$ is the BSC dispersion for every CAID.
   - Interior points: the region is $\{L_1+L_2\le\sqrt{V_{\rm BSC}}\Phi^{-1}(\varepsilon)\}$ at every
     relative-interior sum-face point covered by some $pq=\tfrac12$ product. On a grid of
     $2\times10^4$ values of $p$ these points fill $R_1\in(1.3\cdot10^{-5},\,\bar C-1.3\cdot10^{-5})$
     with no gaps ($\delta=0.1$). The coverage is computed numerically and not certified.
   - Noiseless AND: $\bar V=0$, so the region is $\{L_1+L_2\le 0\}$.

   The additive case follows quickly from Haim–Kochman–Erez (1207.1345) plus the known
   dispersion of linear codes, so I do not claim it as new. The general cooperation-tight
   statement and the AND example are new as far as I could find (Novelty check).
6. **[proved]** *Binary adder MAC with erasure probability $\gamma\in[0,1)$: best known inner bound.*
   - **Unique optimal input.** Among product inputs, $H(X_1+X_2)$ is maximized only at
     $p=q=\tfrac12$.
   - **No time-sharing gain.** At every relative-interior point of the sum face, every
     coded-time-sharing constant-composition or i.i.d. scheme of Tan–Kosut, Huang–Moulin,
     MolavianJazi–Laneman or Scarlett–Martinez–Guillén i Fàbregas has sum dispersion
     $V_\Sigma=\big(\tfrac52\gamma\bar\gamma+\tfrac14\bar\gamma^2\big)\log^2 2$.
     The SMG local tangent terms change only $L_1-L_2$ on a flat face; this part is [sketch].
   - **Resulting bound.** The best known inner bound there is
     $L_1+L_2\le\sqrt{V_\Sigma}\,\Phi^{-1}(\varepsilon)$. For $\gamma=0$ this is
     $\tfrac12\Phi^{-1}(\varepsilon)$ bits.
   - **Exact matrices.** At $\gamma=\tfrac14$: $V_{cc}=V_{iid}$ with sum entry $39/64$, versus
     $15/32$ for the conditional matrix. At $\gamma=\tfrac12$: $11/16$ versus $5/8$.
7. **[proved]** *Typo-level finding on Kosut (arXiv:2007.15664v2, Sec. VI-A).*
   - Eq. (312) sets the covariance for the achievability curve (310)–(311) to
     $\gamma\bar\gamma\begin{pmatrix}5/2&3/2\\3/2&1\end{pmatrix}$. This is the conditional
     covariance $E[\operatorname{Cov}(\imath\mid X_1,X_2)]$, which is SMG's $V_{\rm joint}$ in their
     eq. (25). SMG remark that $V_{\rm joint}$ "would be obtained if the joint composition … were
     fixed, which is impossible in the absence of cooperation".
   - The ensembles cited by Kosut ([14]–[18]) have the sum entry of Claim 6, which is larger by
     $\bar\gamma^2/4$.
   - ~~Effect on Kosut's Fig. 3~~ **Refuted by the referee (2026-12-13).** The referee digitised Fig. 3
     from the vector graphics of arXiv v2 and the accepted manuscript. It plots −1.6721 nats at
     γ=1/4, the correct value, not the −1.4665 the printed (312) would give. The finding is a
     printed-formula typo only.
   - The converse (308)–(309) is unaffected. A minor typo: (305) should read
     $1+3\cdot\mathbb 1(x=y)$, since the $x=y$ variance is $4\gamma\bar\gamma$. The average $5/2$
     is correct.
   - I could not access the IEEE version (T-IT 68(6), 2022). If the IEEE version already
     corrects (312), this claim reduces to a remark.
8. **[heuristic]** *Why Tan's gain mechanism does not transfer to the adder MAC.* In the
   Gaussian case the sum rate depends on the codebooks only through $K_1+K_2$, because Gaussian
   entropy is determined by covariance. That leaves an exactly flat first-order family of
   profiles along which $J=\operatorname{tr}(K_1K_2)/n$ can be lowered at no cost. For the adder
   MAC I tested the natural analogue: pairwise opposite correlations $\pm\rho$ inside
   coordinate pairs. These lower the cross-term variance by a relative $\rho^2$, and the outputs
   stay uncorrelated, but the sum rate drops by exactly $\rho^4/(2\ln 2)+o(\rho^4)$ bits per pair
   (numerically: the ratio is $0.7213$ for $\rho\le0.05$). With any mixture of such pairs, a
   relative variance reduction $r$ costs at least about $r^2n/(4\ln2)$ bits of sum rate. So
   within this family a gain at the $\sqrt n$ scale is impossible, and only $O(1)$ (third-order)
   gains remain.
9. **[conjectural]** For the noiseless binary adder MAC at every relative-interior sum-face point
   and every $\varepsilon\in(0,1)$:
   $$\mathcal L=\{L_1+L_2\le\tfrac12\Phi^{-1}(\varepsilon)\ \text{bits}\}.$$
   In words, the constant-composition inner bound of Claim 6 is optimal.

## Details

**1.** I read the theorem statements, definitions and main converse chain in both preprints
(interior: (19)–(27), (74)–(94), (252)–(256); corner: (17)–(25)). The definitions match the
catalog: average joint error, per-codeword constraints $\|x_j\|^2\le nP_j$, and the liminf
definition of $\mathcal L$ with closure. The interior paper's Thm. 4 is stated for all
$\varepsilon\in(0,1)$, although its abstract says $0<\varepsilon<1/2$. For $\varepsilon>1/2$ it
coincides with the older bound (Remark b), and the converse covers both signs at (256).

I re-checked **Prop. 10** (rectangle extraction) completely:
- If $\kappa_R>\eta$, one of the four blocks has $\delta_C>\eta/3$.
- Since $\delta_C=\frac{|C|}{|R|}(p_C-p_R)$ with both factors in $(0,1]$, we get $|C_j|/|B_j|>\eta/3$ and $p_C-p_R>\eta/3$.
- Hence there are at most $3/\eta$ steps, with log-loss at most $(3/\eta)\log(3/\eta)=O(n^{1/3}\log n)$ for $\eta=n^{-1/3}$.
- Parts (ii)–(iii) follow from (87)–(88).

I did not verify Props. 11–20, which contain the diffuse/exceptional decomposition, the
entropic Brascamp–Lieb step and the CLT for $\langle X_1,X_2\rangle$.

**2.**
- *Properties of $f$.* We have $f(a)=\int_0^1C'(a+t(S-a))\,dt$ with $C'(u)=\frac{1}{2(1+u)}$
  strictly convex and decreasing. So $f$ is strictly convex and strictly decreasing on $[0,S)$.
  With the labelling, $f(P_1)=(C(S)-C(P_1))/P_2<R_2/P_2\le C(S)/S=f(0)$: the inequality is strict
  because $R_1<C(P_1)$. This gives a unique $x\in[0,P_1)$.
- *Lower bound.* For admissible $\nu$, define the probability measure $w(da)=\frac{S-a}{P_2}\nu(da)$
  (it has total mass $1$ since $E_\nu A=P_1$). It gives no mass to $\{S\}$, and $E_wA=J(\nu)/P_2$.
  Jensen gives
  $f(J/P_2)\le E_wf(A)=\frac{C(S)-E_\nu C(A)}{P_2}\le\frac{C(S)-R_1}{P_2}=f(x)$.
  Since $f$ is decreasing, $J\ge P_2x$.
- *Uniqueness.* If $J=P_2x$, equality holds in the strictly convex Jensen step, so $w=\delta_x$.
  Hence $\nu|_{[0,S)}$ is concentrated at $x$, the rest of the mass sits at $S$, and $E_\nu A=P_1$
  fixes the weights.
- *Feasibility.* $\nu^*$ meets user 1's constraint with equality. It meets user 2's constraint by
  $C(S-x)\ge C(S)-C(x)$, which holds because $(1+x)(1+S-x)\ge 1+S$.
- *Limits.* $x\to0$ at the proportional point, and $x\to P_1$ (so $J\to P_1P_2$) at the corner.
- *Numerics* (`code/gaussian_checks.py`, part (A)). On 16 random and hand-picked parameter sets,
  an LP over profiles supported on a 4001-point grid agrees with $P_2x$ to within
  $4.8\times10^{-6}$. The LP's support is $\{x,S\}$ up to grid rounding. This is consistent
  with the grid LP being an upper bound and $P_2x$ a proved lower bound.
- *Tan's example* (part (B)) reproduces exactly: $V(3)=15/32$, $19/32$, $J_{\min}(0.28)=0.6483$,
  and $J_{\min}=0$ at $r_0=\frac13\ln2$.

**3.** For $\|x_j\|^2=nP_j$:
- $\imath_1-nC(P_1)=-\frac{P_1(\|z\|^2-n)}{2(1+P_1)}+\frac{\langle x_1,z\rangle}{1+P_1}$, with reference $\mathcal N(x_2,(1+P_1)I)$.
- $\imath_{12}-nC(S)=-\frac{S(\|z\|^2-n)}{2q}+\frac{\langle x_1+x_2,z\rangle}{q}+\frac{\langle x_1,x_2\rangle}{q}$, with reference $\mathcal N(0,qI)$.

Using $\operatorname{Var}(z^2)=2$ and $E\langle x_1,x_2\rangle^2=nP_1P_2$ for independent
uniform-on-sphere codewords, the covariance per symbol is $V_{fc}$. Monte Carlo (part (C),
$n=2000$, $2\cdot10^4$ trials) gives $[[0.379,0.315],[0.315,0.590]]$ against
$[[0.375,0.3125],[0.3125,0.594]]$.

**4. Proof of the theorem.**
- *Converse.* A MAC code with message sets of sizes $M_1,M_2$ and average error $\varepsilon_n$ is
  a cooperative code for the DMC $W:\mathcal X_1\times\mathcal X_2\to\mathcal Y$ with
  $M_1M_2$ equiprobable messages and the same average error. The second-order converse for DMCs
  (Strassen; Hayashi 2009; Polyanskiy–Poor–Verdú 2010; Tan 2014 monograph) gives
  $\log M_1M_2\le n\bar C+\sqrt{n\bar V_\varepsilon}\,\Phi^{-1}(\varepsilon)+o(\sqrt n)$, so
  $L_1+L_2\le\sqrt{\bar V_\varepsilon}\Phi^{-1}(\varepsilon)$. I rely on the cited DMC result for
  general $\varepsilon$. In all examples of Claim 5, $\bar V$ is the same for every CAID; when
  $\bar V=0$ the bound follows from elementary counting. This is the step a referee should check
  against the precise hypotheses of the DMC theorem for exotic channels.
- *Key lemma (KKT).* For a CAID $P$, $D(W(\cdot|x)\|P_Y^*)=\bar C$ for every $x\in\operatorname{supp}P$
  (Gallager Thm. 4.5.1; Csiszár–Körner). Write $\imath_{12}=\log W(Y|X)/P_Y^*(Y)$; for the product
  CAID, $P_Y^*$ is its output distribution. Then $E[\imath_{12}|X_1,X_2]\equiv\bar C$ on the
  support. Under i.i.d. $P_1\times P_2$,
  $\operatorname{Var}\imath_{12}=E\operatorname{Var}(\imath_{12}|X)+\operatorname{Var}E[\imath_{12}|X]=\bar V(P_1\times P_2)$.
  The cross-codeword interaction term, which is the source of the extra dispersion in every MAC
  inner bound and of Tan's $J$, vanishes identically. Checked numerically in
  `code/coop_tight_examples.py` part (1) (differences $\le4\cdot10^{-16}$). For the adder MAC,
  which is not cooperation-tight, the difference is exactly $1/4$.
- *Achievability.* Use i.i.d. codebooks $P_1^n$ and $P_2^n$ with a threshold decoder: output the
  unique pair with $\imath_1>\log M_1+\gamma$, $\imath_2>\log M_2+\gamma$ and
  $\imath_{12}>\log M_1M_2+\gamma$. Here $\imath_1=\log W/P_{Y|X_2}$ and
  $\imath_2=\log W/P_{Y|X_1}$. A wrong pair that differs in user 1 only has $x_1'$ independent of
  $(x_1,x_2,y)$, so its test passes with probability at most $e^{-\log M_1-\gamma}$ by change of
  measure. The same holds for the other two kinds of wrong pair. A union bound gives
  $\bar\varepsilon_n\le\Pr[\bigcup_{k}\{\imath_k\le\log M_k+\gamma\}]+3e^{-\gamma}$.
  Take $\log M_j=nR_j^*+L_j\sqrt n$ and $\gamma=n^{1/4}$:
  - the individual events have probability $\to0$ by Chebyshev, since the slacks are linear in $n$;
  - the sum event has probability $\to\Phi\big((L_1+L_2)/\sqrt{\bar V}\big)$ by the CLT, using
    the variance identity above. When $\bar V=0$, $\imath_{12}\equiv n\bar C$ almost surely.

  So every $L$ with $L_1+L_2<\sqrt{\bar V_\varepsilon}\Phi^{-1}(\varepsilon)$ is achievable. A good
  deterministic code exists by averaging, and the closure gives the boundary.

**5.**
- *Additive case.* The cooperative channel $x\mapsto x+Z$ has uniform capacity-achieving output
  distribution, and the uniform product input is a CAID. Each row $W(\cdot|x)$ is a translate of
  $P_Z$, so $\bar V(P)=V_Z$ for every CAID. Under uniform inputs, $I(X_1;Y|X_2)=I(X_2;Y|X_1)=\bar C$,
  so the individual constraints are redundant.
- *Corner $(\bar C,0)$, converse.* The cooperative bound together with $\log M_2\ge0$ gives
  $L_1\le c$ and $L_1+L_2\le c$, where $c=\sqrt{V_Z}\Phi^{-1}(\varepsilon)$.
- *Corner $(\bar C,0)$, achievability.*
  - For $L_2\le0$, take $M_2=1$ and a point-to-point code for $X_1+Z$.
  - For $L_2>0$, note that $\imath_1=\imath_{12}$ under uniform inputs, so
    $\{\imath_1\le\log M_1+\gamma\}\subseteq\{\imath_{12}\le\log M_1M_2+\gamma\}$, while $\imath_2$
    has linear slack.
- *AND MACs.* The cooperative capacity is $1-h(\delta)$, attained iff $\Pr[X_1X_2=1]=\tfrac12$. Every
  input row is a BSC row and the capacity-achieving output distribution is uniform. The
  individual rates are $q[h(p\star\delta)-h(\delta)]$ and $p[h(q\star\delta)-h(\delta)]$.
  Coverage is computed in `code/coop_tight_examples.py` part (2).
- *Dispersion values* (part (3)): noisy XOR with $\delta=0.11$ has $V=0.8907$ bits²; the
  $\mathbb Z_3$ example with $P_Z=(.7,.2,.1)$ has $V=1.0290$ bits².

**6.**
- *Uniqueness.* Write $a=pq$, $b=(1-p)(1-q)$ and $r=p+q-2pq$. Product inputs satisfy
  $ab=p(1-q)\cdot q(1-p)\le (r/2)^2$, with equality iff $p=q$ (AM–GM). The uniform point
  $(\frac13,\frac13,\frac13)$, which is the unconstrained maximizer of the strictly concave
  $H(b,r,a)$, violates $4ab\le r^2$.
  - Take a product point with $4ab<r^2$. On the segment from it to the uniform point, the
    function $4ab-r^2$ changes sign, so the segment meets the boundary $4ab=r^2$.
  - By strict concavity, $H$ is strictly larger at that crossing than at the starting point.
  - Every boundary point is $\mathrm{Bin}(2,p)$-shaped, with $a=p^2$.
  - Finally, $H(\mathrm{Bin}(2,p))=2h(p)-2p(1-p)$ bits has derivative
    $2[\log_2\frac{1+u}{1-u}-u]>0$ for $u=1-2p\in(0,1)$, so its unique maximum is $1.5$ at
    $p=\tfrac12$.

  With erasures the sum rate is $\bar\gamma H(X_1+X_2)$, so the maximizer is the same. A grid check
  is in `code/adder_mac_dispersion.py` part 2.
- *Consequence for time sharing.* Any time-sharing $U$ reaching the sum face uses uniform inputs
  for every $u$ with $P_U(u)>0$, so the dispersion matrix is that of the uniform input.
- *Exact matrices.* Using the SMG formula (13),
  $V=\operatorname{Cov}[\imath]-\operatorname{Cov}E[\imath|X_1]-\operatorname{Cov}E[\imath|X_2]$,
  in exact rational arithmetic: the main effects vanish because $E[\imath_{12}|x_1]=1.5\bar\gamma$
  for both $x_1$. The interaction $(1+\mathbb 1(x_1=x_2))\bar\gamma-1.5\bar\gamma=\pm\bar\gamma/2$
  contributes $\bar\gamma^2/4$.

**7.**
- *Kosut's formulas.* By Kosut's (303), $D(W_{xy}\|P_Z)=(1+\mathbb 1(x=y))\bar\gamma\log2$, which
  is not constant. In the decomposition
  $\operatorname{Var}\imath_{12}=E[\operatorname{Var}(\imath_{12}|X_1X_2)]+\operatorname{Var}(D(W_{X_1X_2}\|P_Z))$,
  the second term $\bar\gamma^2/4$ is present for the i.i.d. ensemble (Tan–Kosut, Huang–Moulin,
  MolavianJazi–Laneman). It is also present for the constant-composition ensemble (SMG (13)),
  because it is pure interaction. The numbers in Claim 7 come from `code/adder_mac_dispersion.py`
  part 1, which asserts the exact identities.
- *Simulation* (part 3). I sampled random constant-composition codebooks for $\gamma=0$,
  $n\le20$, and computed the exact ML success, which for a deterministic channel equals
  #distinct sums$/(M_1M_2)$. Results:

  | $n$ | $L$ | success |
  |---|---|---|
  | 16 | $-1$ | $0.69$ |
  | 20 | $-1.34$ | $0.86$ |
  | 16 | $0$ | $0.20$ |

  This is illustrative only. At these lengths third-order effects dominate, so the simulation
  neither confirms the $V=1/4$ normal approximation nor rules out $V=0$ for some other scheme.
  The decisive argument is the exact ensemble variance.

**8.**
- *Construction.* User 1 sends pairs with $P(a_1=a_2)=\frac{1+\rho}2$, user 2 with
  $P(b_1=b_2)=\frac{1-\rho}2$, all marginals uniform.
- *Cross term.* $\operatorname{Var}(s_1t_1+s_2t_2)=2-2\rho^2$ (in $\pm1$ notation), and
  $\operatorname{Cov}(Y_1,Y_2)=0$.
- *Sum-rate cost.* `code/pair_correlation.py` computes $3-H(Y_1Y_2)$ and finds it equals
  $\rho^4/(2\ln2)$ to four digits for $\rho\le0.05$.
- *Exact SMG dispersion of the pair super-letter.* It is $0.5\to0.4952,\ 0.4831,\ 0.4583$ for
  $\rho=0.1,0.2,0.4$, while the sum rate drops by $7\cdot10^{-5},\ 1.2\cdot10^{-3},\ 1.9\cdot10^{-2}$
  bits per pair.
- *Why this is heuristic.* It covers one family of correlation patterns. A converse would have to
  show that *every* way of lowering the cross-codeword variance by a constant factor costs
  $\Theta(n)$ in $H(Y^n)$, uniformly over codebook structures. That is exactly the step where
  discrete alphabets lack the Gaussian max-entropy closure.

## Verification

- All numerics are reproducible and run in under a minute, except part 3 of
  `adder_mac_dispersion.py`, which takes a few minutes. Seeds are fixed. The scripts are
  `code/gaussian_checks.py`, `code/adder_mac_dispersion.py`, `code/coop_tight_examples.py` and
  `code/pair_correlation.py`.
- The exact rational computations in `adder_mac_dispersion.py` part 1 are assertions, not plots.
- Everything else is floating point: the LP, Monte Carlo and grid checks. These are consistency
  checks, not certificates.
- I did not run Lean. There is no frozen statement: the problem file has `lean_status: pending`,
  and no `Problems/*` module matches.
- Relation to `2026-12-12-codex-new-r1-c.md`:
  - Its Claim 1 (region and unique two-atom optimizer) is **confirmed**, with the uniqueness
    step written out in Claim 2 here.
  - Its Claim 2 (spectral rigidity of all optimal code sequences) depends on Tan's Props. 10–12.
    I checked Prop. 10 only, so I leave that claim **unverified**.
  - Its description of the region "for $z>0$, $J_\varepsilon=P_1P_2$" agrees with Tan's (23).

## Dead ends

1. **Attempted counterexample to Tan's Thm. 4 for $\varepsilon>1/2$.** The idea was to give both
   users a one-bit sign along a common direction $e$, with amplitudes $n^{1/4}$. This adds a
   Rademacher component of size $\Theta(\sqrt n)$ to $\langle X_1,X_2\rangle$. Under the reference
   $\mathcal N(0,qI)$, the mixture
   $\tfrac12[\Phi(\tfrac{c-L}{s})+\Phi(\tfrac{-c-L}{s})]$ exceeds $\Phi(-L/s)$ when $L>0$, which
   looks like a gain at error above $1/2$.
   - *Obstruction.* The four sign sub-rectangles are each codes with the same second-order rates
     (log-size loss $O(1)$), and on each the $e$-component is a known constant that the decoder
     subtracts. The true success is therefore the average of the sub-rectangle successes, with no
     gain. The apparent gain is an artefact of the mismatched reference. Tan's enlarged reference
     variance on exceptional directions handles exactly this, at a cost of $O(\log n)$ per
     direction. Recorded so that others do not retry it.
2. **Second-moment converse for the adder MAC.**
   - *Attempt.* The meta-converse with the product of per-coordinate output marginals reduces the
     problem to the law of $S=\sum_i-\log P_{Y_i}(a_i+b_i)$ under uniform $A\times B$, which is
     about $1.5n+\tfrac12\langle s,t\rangle$. Its variance is
     $\operatorname{tr}(K_AK_B)-(\bar s^\top\bar t)^2$.
   - *Fails, first reason.* For $K_A=I+E$ and $K_B=I-E$ this equals $n-\|E\|_F^2$, and the output
     covariance stays $2I$. Second moments therefore cannot force the variance up.
   - *Fails, second reason.* The pairing code ($s_{2i-1}=s_{2i}$, $t_{2i-1}=-t_{2i}$) makes $S$
     *deterministic*, so the meta-converse with this $Q$ gives nothing. Yet that code only has sum
     rate $1$. A working $Q$ must capture higher-order dependence, and there is no discrete
     analogue of Gaussian max-entropy to supply it.
3. **Universal-type output reference** $Q(y)\propto 1/|T_{\hat P_y}|$. The bound becomes
   $\Pr[n\hat H(a+b)\ge\log M_1M_2-\gamma]$. Correlated codebooks can have $\hat H(a+b)$ above
   $1.5$, up to $\log_23$, so this bound alone cannot use independence. Abandoned.

## Novelty check

- **arXiv full texts read.** Tan 2608.18231v1 and 2609.18013v1; Kosut 2007.15664v2 (Secs. V–VI,
  App. D); SMG 1303.6167 (abstract, (12)–(13), (25), Sec. III-A).
- **Abstract only.** Haim–Kochman–Erez 1207.1345.
- **Not obtained.** I could not obtain Haim–Kochman–Erez, "A note on the dispersion of network
  problems" (IEEEI 2012); I searched but found no copy.
- **Web searches.** "second-order coding rate multiple access channel modulo-additive XOR
  dispersion linear codes cooperative converse" (extended), and "multiple-access channel
  second-order exact characterization discrete memoryless sum capacity equals cooperative
  capacity dispersion".
- **Closest complete discrete result found.** Scarlett–Tan's DM-MAC with *degraded message sets*
  (1408.1119), which describes itself as the first complete second-order result for a discrete
  channel-type network problem.
- **What I believe is new.**
  - The cooperation-tight theorem in this form, with the KKT observation that the interaction
    dispersion vanishes.
  - The AND-MAC instances.
  - The uniqueness proof via $4ab\le r^2$.
  - The correction to Kosut's (312).
  - The quartic-cost heuristic.

  The additive corollary is essentially implied by Haim–Kochman–Erez together with p2p
  linear-code dispersion.

**Paper-worthiness.**
- The theorem with its examples and the Kosut correction would make a short Note at most. The
  converse is the easy cooperative bound, and the class is narrow; I would score Novelty about 3
  and Significance about 2–3.
- Not worth a manuscript alone. Two things would be: a verified replication of Tan's converses, or
  a converse for the noiseless adder MAC (Claim 9).

## What remains open

- Independent verification of Tan's Props. 11–20 (interior) and of the corner-paper converse.
  These are the only barrier to marking the Gaussian problem solved.
- Claim 9: any second-order converse for the binary adder MAC (with or without erasures) that
  beats Kosut's wringing bound. Even showing $L_1+L_2\le0$ for $\varepsilon<1/2$ would be new.
- DM-MACs whose sum-rate-optimal product inputs form a continuum with different interaction
  variances. These are the discrete analogue of Tan's coded-time-sharing gain; I found no
  natural finite example in this session.

## References

- Prior attempt: `attempts/mac-second-order-region/2026-12-12-codex-new-r1-c.md`.
- V. Y. F. Tan, "Second-order asymptotics for the Gaussian multiple-access channel at corner points," arXiv:2608.18231v1, Aug. 2026 (read: v1 PDF).
- V. Y. F. Tan, "Second-order asymptotics for the Gaussian MAC on the relative interior of the sum-rate face," arXiv:2609.18013v1, Sep. 2026 (read: v1 PDF).
- O. Kosut, "A second-order converse bound for the multiple-access channel via wringing dependence," IEEE Trans. Inf. Theory 68(6):3552–3584, 2022; read arXiv:2007.15664v2 (Sep. 2021).
- J. Scarlett, A. Martinez, A. Guillén i Fàbregas, "Second-order rate region of constant-composition codes for the multiple-access channel," IEEE Trans. Inf. Theory 61(1):157–172, 2015; read arXiv:1303.6167.
- E. Haim, Y. Kochman, U. Erez, "Distributed structure: joint expurgation for the multiple-access channel," arXiv:1207.1345 (IEEE Trans. Inf. Theory, DOI 10.1109/TIT.2016.2515720); abstract only.
- J. Scarlett, V. Y. F. Tan, "Second-order asymptotics for the discrete memoryless MAC with degraded message sets," arXiv:1408.1119 (search result; not read in full).
- V. Y. F. Tan, O. Kosut, "On the dispersions of three network information theory problems," IEEE Trans. Inf. Theory 60(2):881–903, 2014.
- Y. Polyanskiy, H. V. Poor, S. Verdú, "Channel coding rate in the finite blocklength regime," IEEE Trans. Inf. Theory 56(5):2307–2359, 2010; M. Hayashi, "Information spectrum approach to second-order coding rate in channel coding," IEEE Trans. Inf. Theory 55(11):4947–4966, 2009; V. Strassen, Trans. 3rd Prague Conf., 1962; V. Y. F. Tan, *Asymptotic Estimates in Information Theory with Non-Vanishing Error Probabilities*, FnT 2014 (DMC second-order converse, cited, not re-read).
- R. G. Gallager, *Information Theory and Reliable Communication*, 1968, Thm. 4.5.1 (KKT conditions).
