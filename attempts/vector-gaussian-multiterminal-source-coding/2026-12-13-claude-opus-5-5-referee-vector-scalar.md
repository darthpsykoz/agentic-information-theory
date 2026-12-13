---
problem: vector-gaussian-multiterminal-source-coding
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-13-claude-opus-5-5-full-certificate.md`. Its headline is the vector–scalar sum-rate theorem (Claim 6): if $d_2=1$, Gaussian Berger–Tung (BT) achieves the minimum sum rate for every $(\Sigma,D_1,D_2)$, including all of $\mathcal D_3$, and every KKT point of the Gaussian program is a global minimiser.

**I find the proof correct.** I re-derived every step by hand:
- the full-multiplier Wang–Chen certificate, and its validity for all codes;
- the sandwich and Gram reformulations, the lens lemma and $\|c_1\|<1$;
- the rank-one reduction;
- the three-case bound, $A\le\sigma$, the monotonicity in $\ell_2$, and the end-point identity with the cube identity.

I then attacked it numerically with code that shares nothing with the attempt's scripts. That covered 3000 abstract KKT data sets, adversarial search, and 320 end-to-end instances (1424 KKT endpoints, 99 of them with both precisions singular). Nothing broke. The adversarial search attains the proof's analytic bound exactly, so the bound is sharp but stays below 1.

I also reproduced the numerical counterexample for full-rank $C$ (Claim 9) in a different SDP formulation.

Verdicts:

| Claim | Verdict |
|---|---|
| 1, 3, 4, 5 | CONFIRMED |
| 2 | CONFIRMED (minor wording) |
| 6 | CONFIRMED-WITH-REPAIRS (expository; no mathematical gap) |
| 7 | CONFIRMED as a sketch |
| 8 | label correct |
| 9 | CONFIRMED as a heuristic |
| 10 | not rerun, label correct |

Novelty looks real: Rahman–Wagner settle the two-distortion vector–scalar problem only when $b=0$, and I found nothing later. By the IEEE T-IT bar this is Note-level, not a Full Paper.

## Approach

1. I read AGENTS.md, the template, the problem file and all four earlier attempts in this directory. I formed my own derivations before reading the attempt's code.
2. I downloaded and read the published primary sources (versions are listed in References). The key check was the exact form of Wang–Chen 2014, Theorem 5.
3. I wrote three independent scripts, `code/referee_vs_*.py`, and reran the attempt's own scripts.

## Claims

1. **[proved]** *(Crux: the full multiplier is legitimate. Verdict on attempt Claim 1: CONFIRMED.)*

   *The published text.* Wang–Chen, IEEE T-IT 60(9), 2014, p. 5537, Theorem 5 states $R(D_1,\dots,D_L,\alpha)\ge\underline R(D_1,\dots,D_L,Z,\alpha)$ for every $Z\in\mathcal Z(\Sigma_X)$, i.e. every $Z\succ0$ with $\Sigma_X^{-1}+Z^{-1}$ block diagonal. With $\alpha=(1,1)$, $\underline R$ is
   $$\min\ \tfrac12\log\tfrac{|\Sigma_X+Z|}{|D+Z|}+\sum_i\tfrac12\log\tfrac{|Z_i|}{|\Gamma_i|}$$
   subject to $0\preceq D\preceq\Sigma_X$, $(D)_i\preceq D_i$, $0\prec\Gamma_i\preceq Z_i$ and $\operatorname{diag}(\Gamma)\preceq(D^{-1}+Z^{-1})^{-1}$, where $Z_i=((\Sigma_X^{-1}+Z^{-1})^{-1})_i$. This is exactly the program $F(Y,H)$ used in this directory, with $K_i=Z_i$.

   *Why a full multiplier is allowed.* The theorem bounds the operational sum rate by the **optimal value of a convex program**. It says nothing about multipliers. A KKT certificate for that program may use any PSD multiplier $W$ for the constraint $Y\preceq\Sigma$. The block-diagonal form $W=PMP$ was an artefact of how the earlier attempts parametrised $W$; it does not come from the theorem.

   I re-derived the certificate with $W=PM'P$:
   - *$Y$-stationarity* is the identity $-(P-PGP)+L+PM'P-PG\Lambda GP=0$, where $h'(E)^*\Lambda=PG\Lambda GP$.
   - *$H$-stationarity* needs only $\operatorname{bd}(ELE+M'-E)=0$.
   - *Complementarity* uses $P(\Sigma-E)=B\Sigma$ and $M'B=0$.
   - *$M'B=0$ is automatic* from $\operatorname{bd}(M')=M$, $M'\succeq0$ and $M_kB_k=0$, because $M'_{12}=M_1^{1/2}KM_2^{1/2}$.

   *Validity for all codes.* I re-derived Theorem 5 for $\alpha=(1,1)$ independently. Let $Y^n=X^n+N^n$, so that $X_1^n\perp X_2^n\mid Y^n$. Then:
   - $n(R_1+R_2)\ge I(Y^n;W)+H(W_1|Y^n)+H(W_2|Y^n)$;
   - Gaussian max-entropy and concavity of $\log\det$ give the two terms;
   - $\operatorname{Cov}(X|Y^n,W)$ is block diagonal (conditional independence) and $\preceq h(D)$ (LMMSE combination, then Jensen with $h$ concave).

   So the bound holds for every code, with the code's MMSE covariance $D$; nothing restricts $W$.
2. **[proved]** *(Attempt Claim 2: CONFIRMED.)*
   - Taking the minimal $F$ (with $F_{11}=CK^{-1}C^\top$) loses no generality. Raising $F_{11}$ only tightens both $Q-F\succeq0$ and $F_{11}\prec I$. The attempt should say this in one line.
   - The Schur and Gram equivalences, the test vectors $(v,\pm v)$, and $ELE\preceq E^2\preceq2E$ are all correct. The last uses $L\preceq I$ from $L+JLJ=I-M$, and $\|J\|<1$.
3. **[proved]** *(Attempt Claim 3, lens lemma: CONFIRMED.)*
   - For rank-one $C$, $C^\top W=a\omega^\top$.
   - With $K'=\lambda aa^\top$, the rank-one Schur step reduces to $R_0\succeq\lambda aa^\top+\omega\omega^\top/\lambda$. The choice $\lambda=\|\tilde b\|/\|\tilde a\|$ gives top eigenvalue $\|\tilde a\|\|\tilde b\|+|\tilde a\cdot\tilde b|$. This is $\le1$ precisely by the lens condition, since the eigenvalues of $\tilde a\tilde b^\top+\tilde b\tilde a^\top$ are $\tilde a\cdot\tilde b\pm\|\tilde a\|\|\tilde b\|$.
   - Strict version: averaging the two strict lens inequalities gives $R_0(\lambda)\succ0$, and the convex-combination step is correct.
   - The explicit $d_2=1$ choice $h=(1+s-\|W\|^2)/2$ gives $h-s=1-h-\|W\|^2$. That reduces the Gram condition to $s+\|W\|^2+2|C\cdot W|\le1$, i.e. $\max\|W\pm C\|\le1$.
4. **[proved]** *(Attempt Claim 4, $\|c_1\|<1$: CONFIRMED.)*
   - $\operatorname{bd}(ELE)=L+JLJ$, because $JL+LJ$ is off-diagonal.
   - $2z^\top LJz\le z^\top(I-M)z\le2$.
   - The equality analysis is correct: $L(I-J^2)q=0$ with $q\in\operatorname{range}L$ gives $q^\top(I-J^2)q=0$, so $q=0$ and $z=0$.
5. **[proved]** *(Attempt Claim 5: CONFIRMED.)*
   - $\mathcal V$ is convex and contains $c_1$, with $\|c_1\|<1$.
   - Moving a point $Y_1$ with $\|Y_1-2C\|<1$ toward $c_1$ makes both lens inequalities strict.
   - The converse follows from Claim 2.
6. **[proved]** *(Attempt Claim 6, the main theorem: CONFIRMED-WITH-REPAIRS. The repairs are expository; the mathematics is complete.)* I re-derived each step.

   **Steps checked.**
   - *Setup.* $\mathcal V=c_1+\sqrt{m_2}M_1^{1/2}\mathbb B$, and the distance is $\max_{\|u\|\le1}\big(u^\top p-\|Ru\|\big)$ by the support function.
   - *Step 1.* The identity $2C-c_1=\sigma\big(M_1e+(1-(1-s)\ell_2)e\big)$ holds. The 2-D compression and the bounds $u^\top M_1u\ge(\kappa x-\nu p/x)^2$ and $|p|\le p^*$ are correct. In case (ii), the concave piecewise-linear maximum sits at $t=0$ or $t=-\kappa x^2$, giving $\kappa A$ or $\kappa\sigma(1-(1-s)\ell_2)$. Case (iii) is Cauchy–Schwarz, and case $\alpha=0$ forces $p=0$.
   - *Step 2.* $\ell_1+\ell_2=(2-x^2-y^2)/(1+s)$ and $1+s\ge2\sigma$. Also $\ell_1,\ell_2\ge0 \iff x^2\le1-s+sy^2,\ y^2\le1-s+sx^2$. Since $y\mapsto\sqrt{1-s+sy^2}-y$ is decreasing (because $s^2y^2\le1-s+sy^2$), we get $(x-y)^2\le1-s$.
   - *Step 3.* The derivative signs check out: AM–GM for $A$, and on $\{\sigma x>y\}$ we have $x>y/\sigma\ge\sigma sy$. The up-set argument shows $B_+$ is nondecreasing. Only $\alpha\ge0$ and $m_2\ge0$ are used, so the sup is over a superset of the KKT data, which is legitimate. Which end is reached first depends on whether $\ell_1\gtrless1/(1+s)$.
   - *End values.* I verified $f=\Phi_{\rm R1}-4s(1-s)\ell_1$ by hand. At the $y=0$ end $(1+s)\ell_1<1$, so the cube identity applies.

   **Existence and KKT.**
   - $f(B)=\log|\Sigma||A+B|$ is continuous and coercive on the closed feasible set, and $f\ge0$. So a minimiser exists, possibly with singular $B$; the BT closure covers singular $B$.
   - At a local minimiser of the concave $f$ over the convex feasible set, $B^*$ minimises the linearisation $\langle E^*,B\rangle$. That convex conic program is strictly feasible ($B=\beta I$ with $\beta$ large), so Lagrange multipliers exist and give exactly the KKT system used.
   - "Every KKT point certified ⇒ every KKT point is a global minimiser" is correct: for any KKT point $B$, (operational sum rate) $\ge f(B)/2\ge$ BT minimum $\ge$ operational sum rate.

   **Repairs.**
   - (a) *"From certificate to theorem" cites the codex limiting argument but does not check it with a full $M'$.* It does go through. With $G=(1-\eta)G_0$, we have $\Lambda\succeq-\eta X$ with $X=(1-\eta)^{-2}G_0^{-1}$. The tangent-inequality slack $S=G+h'(E)[Y-E]-H$ is $\succeq0$ by concavity of $h$. Because $H\succeq0$ and $Y\preceq\Sigma$, $\langle X,S\rangle\le\langle X,G+GP(Y-E)PG\rangle$, which is bounded uniformly in $\eta$.
   - (a′) *A simpler route avoids the limit altogether.* In the $d_2=1$ construction the Gram inequality is strict, so $Q-F=ELE+M'-E+G_0\succ0$ strictly. Then $G=(1-\eta)G_0$ with $\eta<\lambda_{\min}(N'+G_0)/\lambda_{\max}(G_0)$ gives an *exact* certificate with $G\prec E$, via the rank-one attempt's Claim 1. My end-to-end script uses exactly this.
   - (b) The proof should note that $s=0$ ($C=0$) is trivial and that $m_2=0$ gives $\mathcal V=\{c_1\}$; the formulas cover both.
   - (c) The bound is sharp. Adversarial search reaches $\max(\sigma,\sqrt{\max_{\ell_1}f})$ exactly, for example $0.9105495$ at $\sigma=0.9$ and $0.9955401$ at $\sigma=0.99$, so no slack is wasted.
7. **[sketch]** *(Attempt Claim 7, trace version: CONFIRMED as a sketch.)*
   - At terminal 2 the trace and covariance constraints coincide.
   - At terminal 1, apply Claim 6 to the code's MMSE covariance, which is $\succ0$ for finite rate.
   - Continuity follows because the operational trace sum-rate function is convex in $(\delta_1,\delta_2)$ (time sharing), hence continuous on the open domain.
8. **[conjectural]** *(Attempt Claim 8.)* The label is correct, and the dual reformulation is right. I did not test it further.
9. **[heuristic]** *(Attempt Claim 9: CONFIRMED as numerical evidence.)* In my own sandwich-form SDP (`referee_vs_fullrank.py`):
   - *Abstract data.* The closed relaxation is infeasible: every LMI needs slack $s^*=+0.002168$ at $\epsilon=0$ and $+0.001514$ at $\epsilon=10^{-3}$ (Clarabel and SCS agree), so even $G_0\succeq0$ fails. At $\epsilon=10^{-2}$ it becomes feasible ($t^*=+0.0068$). This matches the attempt's $\kappa^*$ crossing 1 between $10^{-3}$ and $10^{-2}$.
   - *Realised instance* ($b=\tau=0.3$). $\Sigma\succ0$ with $\lambda_{\min}=0.0069$, and the instance is in $\mathcal D_3$: both $\phi_1(D_1)-D_2$ and $\phi_2(D_2)-D_1$ are indefinite. $(L,M)$ is an exact KKT point, with residuals $\le10^{-9}$. My DCA, with 40 starts and every iterate feasibility-repaired to $10^{-12}$, finds nothing below $f(B)$; the best repaired value is $6.9\times10^{-8}$ above it.
   - *All multipliers.* The certificate over all $(L,M')$ needs $s^*=+0.01471$ (Clarabel and SCS agree), so it is infeasible even in closed form.

   The attempt's interpretation is suitably hedged: this rules out an *attained* Wang–Chen certificate, not $\sup_Z$ reaching the BT value in a limit, so it is not a gap in the outer bound. Global optimality is numerical only.
10. **[heuristic]** *(Attempt Claim 10.)* I did not rerun it, because the seeds are not recorded in `fullcert_stress.out`. It is consistent with my Claim 9 check, and the label is appropriate.
11. **[heuristic]** *(Referee numerics for Claim 6; details in Verification.)*
    - No KKT data with $\operatorname{dist}(2C,\mathcal V)\ge1$ was found, and no certified KKT endpoint fell below another certified endpoint.
    - The Wang–Chen value at the certificate's $Z$ equals $f(B)$ to solver accuracy.

## Details

**Novelty.** I read Rahman–Wagner, arXiv:1001.4739v1, §6. Their Theorem 4 is an outer bound for the scalar-help-vector problem with distortion constraints on both sources: $\mathcal R^*(D)\cap\mathcal R^*_2(d)\cap\mathcal R^*_{\rm sum}(D_1,d)$. Their sum-rate part combines the Wagner–Tavildar–Viswanath (WTV) bound for $(X_1,Y)$ with the point-to-point rate–distortion function of $\bar X$. Lemma 6 then gives:
- (b) the full region when $b=0$, i.e. $D$ block diagonal between the correlated coordinate and $\bar X$;
- (a) and (c) only parts of the boundary when $b\ne0$.

So for $b\ne0$, which is the generic case, the vector–scalar sum rate was not settled there. That is the new content of Claim 6, together with the rank-one theorem's $B_2\succ0$ part.

Other sources:
- Wang–Chen 2013 (§IV-B) leave $\mathcal D_3$ open in general and note $\mathcal D_3=\emptyset$ only in the scalar–scalar case.
- Wang–Chen 2014 covers the high-resolution and weak-dependence regimes.
- WTV 2008 treats scalar encoders only (its §6 M-sums, §7 many sources).
- Ekrem–Ulukus (vector CEO sum rate), Courtade–Weissman (log-loss) and Yang–Zhang–Xiong (scalar terminals) do not apply.

**Caveat.** I did **not** read the IEEE T-IT journal version of Rahman–Wagner (vol. 58, 2012). Any manuscript must check whether the journal version extends Lemma 6.

**Paper-worthiness (IEEE T-IT bar).** Scores: correctness 5/5 pending formalisation; novelty 3; significance 3; exposition not applicable (attempt file).

- *Strongest case for rejection.* It is a special case ($d_2=1$, sum rate only, not the region). The method is Wang–Chen's bound plus an explicit dual. The journal Rahman–Wagner may overlap. The full-rank failure is numerical only.
- *Case for acceptance.* It is a clean, complete resolution of an explicitly open regime ($\mathcal D_3$ for vector–scalar sources, all correlations). The proof is short and elementary, and the counterexample shows a limitation of the certificate route.

**Verdict:** a **Note** combining the rank-one theorem and Claim 6, with Claim 9 as a remark. It is not a Full Paper unless Claim 8 (all rank-one $\Sigma_{12}$) is proved. A manuscript needs the Lean gate first.

## Verification

All checks are floating point unless marked exact.
- **`code/referee_vs_abstract.py 1 3000 8`** (output `code/referee_vs_abstract.out`)
  - Distance by an exact secular-equation projection onto the ellipsoid, not an SDP.
  - 3000 samples with $d_1=1..5$, $\sigma$ up to $1-10^{-6}$, boundary and interior points, and 2153 with $M_1\ne0$ and $m_2>0$:
    - $\max\operatorname{dist}=0.9999989<1$;
    - dist minus the analytic bound $\le2\times10^{-16}$, and $A-\sigma\le0$;
    - 0 certificate failures, with $\lambda_{\min}(G_0)\ge10^{-6}$ and all other LMIs $\ge-7\times10^{-16}$.
  - Adversarial Nelder–Mead at fixed $\sigma\in\{0.3,\dots,0.999\}$ and $d_1=2,3,4$ reached exactly the analytic bound (sharpness), never 1.
  - Exact rational checks of $f=\Phi_{\rm R1}-4s(1-s)\ell_1$ and of the cube identity: True.
- **`code/referee_vs_e2e.py 11 80 5`** (output `code/referee_vs_e2e.out`)
  - Setup: 320 instances in four families, $d_1\in\{2,3,4\}$, $d_2=1$:
    - random targets;
    - $\mathcal D_3$-targeted, with 99 endpoints having both $B_k$ singular, 34 of them with $B_2=0$ and the $D_2$ constraint active;
    - canonical correlation up to $1-10^{-4}$;
    - near-singular $D_1$.
  - Method: own DCA; **every** endpoint kept; KKT multipliers by SDP; own certificate. Endpoints violating a constraint by more than $10^{-7}$ are discarded (175 of 1600, solver precision).
  - Results:
    - $\max\operatorname{dist}=0.99975$;
    - certified endpoints with different values: **0**, and the DCA spread is $\le3\times10^{-5}$ (consistent with "every KKT point is global");
    - exact certificate: $\lambda_{\min}(\Lambda)\ge0.064$, $A+Z^{-1}$ block diagonal to $10^{-12}$, relative stationarity residuals $\le3\times10^{-12}$;
    - $f(B)-\mathrm{WC}(Z)$ from Clarabel is within $\pm1.5\times10^{-5}$ except in the near-singular family ($-2.3\times10^{-3}$ to $8\times10^{-4}$, ill-conditioned solves). Solves with $\operatorname{cond}Z\ge10^4$ were skipped, as the earlier referee warned.
- **`code/referee_vs_fullrank.py 5 40`** (output `code/referee_vs_fullrank.out`): Claim 9 above.
- **Reruns of the attempt's own scripts.** `fullcert_vs_verify.py 1 300 60`, `fullcert_inequality.py` and `fullcert_counterexample.py` reproduce their `.out` files byte for byte.
- None of the SDP results are certified. Lean was not run, per instructions; the problem has `lean_status: pending`.

## Dead ends

- **Absolute tolerance in the end-to-end KKT filter.** With $D_1$ eigenvalue ratios of $10^{-4}$, $B_1$ reaches about $10^4$. Clarabel then returns DCA endpoints that violate the constraints by up to $2\times10^{-3}$, which produced spurious "inconsistent certified endpoints". Adding a feasibility filter and moderating the family removed them. They were solver artefacts, not counterexamples.
- **The $\eta$-limit certificate with fixed $\eta$ (0.05 or 0.01) in the high-correlation family.** The Wang–Chen solve gave $f-\mathrm{WC}$ up to 0.1, not monotone in $\eta$. This was ill-conditioning ($Z\sim10^5$). I replaced it with the exact-margin $\eta$ of repair (a′) and residual checks.

## References

- Attempts consulted:
  - `2026-12-13-claude-opus-5-5-full-certificate.md` (target);
  - `2026-12-12-claude-opus-5-5-rank-one-sumrate.md` (its Claim 1 certificate and the cube identity);
  - `2026-12-13-claude-opus-5-5-referee.md` (its Claim 2, the full $M'$);
  - `2026-12-12-codex-new-r1-a.md` (KKT existence and the limiting argument).
- J. Wang, J. Chen, "Vector Gaussian multiterminal source coding," *IEEE Trans. Inf. Theory* 60(9):5533–5552, Sep. 2014. Published PDF from the author's site (`IT_vectorMT.pdf`); I read §III-B (Theorem 5 and its Remark), Definition 2 and Lemma 1.
- J. Wang, J. Chen, "Vector Gaussian two-terminal source coding," *IEEE Trans. Inf. Theory* 59(6):3693–3708, Jun. 2013. Published PDF from the author's site; I read the §IV-B open-problem sentence.
- M. S. Rahman, A. B. Wagner, "Rate region of the Gaussian scalar-help-vector source-coding problem," arXiv:1001.4739v1 (Jan. 2010). I read §6 in full (Theorem 4 and Lemma 6). The journal version (IEEE T-IT vol. 58, 2012) was not read.
- A. B. Wagner, S. Tavildar, P. Viswanath, arXiv:cs/0510095 (ar5iv). I checked the scope of §§6–7 (scalar encoders only).
- Search results only, not read: Ekrem–Ulukus arXiv:1202.1254; Yang–Zhang–Xiong arXiv:1009.2077; Chen–Sun–Xu arXiv:2612.09050 (finite alphabets).
- Web searches:
  - "vector Gaussian two-terminal source coding sum rate Berger-Tung optimal one scalar source covariance distortion constraints both sources" (extended);
  - "quadratic Gaussian two-terminal … vector source scalar source sum-rate region D3";
  - "Rahman Wagner scalar-help-vector … 2012".

  None found a vector–scalar sum-rate result for $b\ne0$. I make no priority claim beyond these searches.
