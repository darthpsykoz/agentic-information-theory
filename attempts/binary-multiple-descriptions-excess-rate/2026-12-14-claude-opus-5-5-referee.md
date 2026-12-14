---
problem: binary-multiple-descriptions-excess-rate
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent referee audit of `2026-12-13-gemini-4-neon-audit-and-sharpening.md` (called "neon" below). It also checks the parts of `2026-12-12-codex-new-r1-b.md`, `2026-12-12-gemini-b1.md` and `attempts/multiple-descriptions-general/2026-12-03-codex-wave-md.md` that neon relies on. Each step was re-derived by hand and then checked with exact arithmetic (rationals and $\mathbb Q(\sqrt2)$), with interval arithmetic, and with floating-point optimisation.

**Verdicts.**

| # | Claim (neon numbering) | Verdict |
|---|---|---|
| 1 | Multiscale martingale converse for all $D_0=d\in[0,1/2)$ (neon Claim 2) | **PASS** |
| 2a | Reflected-product log-Sobolev sharpening, constant $(1-s^2)\operatorname{arsinh}1$ (neon Claim 3(a)) | **PASS** |
| 2b | $\mathrm{DSBS}(s^2)$ sharpness and "barrier" (neon Claim 3(b)) | **PASS after repair** |
| 3 | El Gamal–Cover (EGC) vs Zhang–Berger (ZB) factor 2 for all $d$ (neon Claim 4) | **PASS, as an asymptotic statement** |
| 4 | $\sqrt2$ Wyner-type bound on equal-marginal binary pairs and the boundary limit (neon Claim 5) | **PASS** |

The repairs and caveats are stated claim by claim below. No new theorem is claimed in this file.

**Recommendation:** Draft as Note. The theorem list is at the end.

## Claim-by-claim audit

Notation as in neon: $s=\sqrt2-1$, $k=1/\sqrt2$, $q=1-k$, $b=(1-k)/2$, $A_d=1-2d$, $D_*(d)=d+A_ds/2$, $K=1/(\ln2\,q^2)$, $\kappa=(1-s^2)\operatorname{arsinh}1$.

### 1. All-$D_0$ multiscale martingale converse (neon Claim 2): PASS

**[proved] Every step re-derived.**

- **Joint budget.** The budget $\omega+z\le\rho_1+\rho_2-1+h(d')$ holds. It needs $H(M)=n-H(X^n\mid M)$ and averaged cross-entropy $\le h(d')$ when $\bar d_0\le d'<1/2$.
- **Posterior replacement.** The identity $\bar d_1+\bar d_2=2d'+A'd_Y-\langle e,(A+B)/2\rangle$ is exact. In sign notation, $1-Y_0\frac{A+B}{2}=\mathbf 1\{Y_0\ne A\}+\mathbf 1\{Y_0\ne B\}$.
- **Filtration and Pinsker.** The filtration is built from $(A,B)$ and fresh randomness, so $W_L-(A,B)-M-X^n$ holds. This gives both $\Sigma\eta_j I(AB;W_j\mid W_{j-1})\le I(M_1;M_2)$ and $x_L=A'y_{0,L}+\mathbb E[e\mid W_L]$. Pinsker for fair signs gives $\|x_l\|^2\le 2\ln2\,I(X^n;W_l)/n$, and Abel summation then gives (2).
- **Transport step.** It needs only two facts: $|Y_0-A|+|Y_0-B|\ge|2Y_0-A-B|$, and that the side-distortion sum is at least $P(A\ne B)$. The cubic identity $kr^2+(1-kr)\frac{1-r^2}{2}=s+\frac k2(r-s)^2(1+r+s)$ was verified exactly in $\mathbb Q(\sqrt2)$; a cubic that vanishes at 6 points vanishes identically. Also $(k/2)(1+s)=1/2$ exactly.
- **Pythagoras step.** $\|\frac{A+B}2-km_L\|^2=\|\frac{A+B}2\|^2-(2k-k^2)\|m_L\|^2\le1$ is correct.
- **$Z$-optimisation.** This is elementary concave maximisation. For $d>0$, the Cauchy–Schwarz merge $\sqrt{\omega T}+\sqrt{2z}\le\sqrt{(T+2)(\omega+z)}$ is correct.
- **Edge cases.**
  - At $d=0$ the argument runs at reference $d'=\gamma$, where $z\le h(\gamma)\to0$.
  - As $d\to1/2$ the bound stays valid but becomes vacuous, since $D_*(d)\to1/2$. The closed-form $Z=0$ branch needs $\delta\ge\sqrt{\ln2\,\sigma/T}/(2A_db)$, which degenerates there.
  - At the boundary of the $\delta$-condition one must let $\gamma\downarrow0$ in the general max-over-$Z$ bound before taking the $Z=0$ branch. This is a one-line repair of the order of limits; the result is unaffected.
- **Numerical claim.** The "$1.33$–$1.37\times$" tightening at $d=0$ was reproduced: $1.327$–$1.373$ for $\sigma\in[10^{-8},10^{-1}]$, both bounds optimised over $\delta$ (`code/referee_md_numerics.py` [A]).
- **Scope caveat.** At $d=0$ this is the earlier codex bound with the square root left unsplit, which is a routine refinement. The substantive new content is the extension to $d\in(0,1/2)$.

### 2a. Reflected-product LSI sharpening (neon Claim 3(a)): PASS

**[proved]**

- **Test (7).** Take the binary $V$ with $P(V=1\mid x,y)=\epsilon Q/P$. Then data processing applied to $I(A;V)\ge I(A_i;V)$, together with $I(AB;V)=I(A_iB_i;V)$, gives (7).
- **Cell computation (8).** The identities $D(Q\|P)=D_A+D_B-\mathbb E_Q\ln(1+t)$, $D_A=2a\operatorname{artanh}a$ and $\mathbb E_Qt=4abc/((1-a^2)(1-b^2))$ are correct. So are $\ln(1+t)\ge t-t^2$ for $t\ge-1/2$ and the bound $|t|<1/2$ on good cells.
- **Leading coefficient.** At $(s,s)$ it is $(1-s^2)\cdot2\operatorname{artanh}s=\kappa$. This was checked exactly using $(1+s)/(1-s)=1+\sqrt2$.
- **Only upper bounds on $C_j$ are needed.** Summation by parts multiplies $C_j$, $j<L$, by positive weights. Only $C_L$ carries a negative weight, and $|C_L|\le\delta$ covers it.
- **Bad-cell Markov bound.** The ingredients are the parallelogram identity, $\||m_j|-s\|\le\|m_j-m_L\|+\sqrt{M_{\rm eq}}$, and $\|m_L-m_j\|^2\le Z+\eta_j+\delta$. All are correct.
- **Coupling of $T'$ and $Z$.** $T'$ now depends on $Z$, but only through a term $O(Z\ln(1/\delta)/\gamma_0^2)\ll Z/\delta$, so the $Z$-maximisation still costs $O(\sqrt\sigma)$. Neon does not spell this out; it should be one sentence in a manuscript.
- **Constants.**

  | Quantity | Interval value |
  |---|---|
  | $\kappa$ | $0.7301537865\ldots$ |
  | $1/\operatorname{arsinh}1$ | $1.1345926571\ldots$ (so "+13.46%" is correct) |

  The gain constant improves by $\sqrt{\operatorname{arsinh}1}=0.93881\ldots$.
- **Caveat on significance.** This is a constant-factor improvement in front of a $\sqrt{\ln(1/\sigma)}$ that is not known to be needed: the inner bound is $\Theta(\sqrt\sigma)$. The constant is not tight for the operational problem.

### 2b. $\mathrm{DSBS}(s^2)$ sharpness and barrier (neon Claim 3(b)): PASS after repair

The expansion within the symmetric one-parameter family is correct, all checked exactly: $I_m'(s)=0$, $H_m'(s)=-\operatorname{arsinh}1$, $I_m''(s)=1$, giving $C(\eta)=\kappa\eta+O(\eta^2)$. There are three defects.

1. **Global optimality not proved.** The text calls the symmetric split "the LCE minimizer" but proves only first-order stationarity within the family. Lower-convex-envelope optimality is a global double-tangency condition on the whole 3-simplex.
   - *Repair:* prove $F_\eta(Q)\ge\ell(Q)$ for the tangent plane $\ell$ at $P_+$, or label this step numerical.
   - I checked it numerically for $\eta\in\{0.05,0.02,0.01,0.003,0.001\}$ (`code/referee_md_numerics.py` [B]).
     - The gradients agree at $P_\pm$ to $4\times10^{-16}$ modulo constants.
     - The minimum of $F_\eta-\ell$ is $\ge-8\times10^{-16}$ over a step-$1/160$ grid of the simplex plus Nelder–Mead refinement, and is attained at $P_\pm$.
   - Nestedness across scales then follows, because $P_+(\eta_1)$ lies on the segment $[P_-(\eta_2),P_+(\eta_2)]$.
2. **Sign slip.** The integration-by-parts display has the boundary terms with the wrong sign. It should read $\int_\delta^{s^2}C'(\eta)\,\frac{d\eta}{\eta}=\frac{C(s^2)}{s^2}-\frac{C(\delta)}{\delta}+\int_\delta^{s^2}\frac{C}{\eta^2}\,d\eta$, with the energy oriented along decreasing $\eta$. The leading term $\kappa\ln(1/\delta)$ is unaffected. Numerically, $E(\delta)-\kappa\ln(1/\delta)\to-0.437$ along the geometric schedule, which is consistent with $\kappa\ln(1/\delta)+O(1)$.
3. **The "barrier" is overstated.** The example shows that inequality (3), the bound on the $m$-energy, is tight to leading order. It does **not** show that the full converse inequality (4) is tight. That would need an $X^n$ for which the weighted Cauchy–Schwarz pairing with $\Delta x_j$ is also tight, and neon's own Dead end 3 shows no such construction is known.
   - *Repair:* restate as "the per-scale covariance bound used in step (3) cannot be improved."

### 3. EGC vs ZB factor 2 (neon Claim 4): PASS, as an asymptotic statement

- **Converse at $d=0$** **[proved]**. Every EGC slice has fair $X$ and $Y_0=X$. Closure needs no $d'\downarrow0$ argument, since finite-alphabet laws form a compact set. The local transport inequality (1) of codex-wave-md at $t=0$ plus Jensen gives $\sigma\ge(2K-o(1))\Delta^2$.
- **Converse at $d>0$** **[sketch]**, inherited. It reuses the compactness lemma (2) of codex-wave-md with $t_X\equiv0$. The dual-norm identity $A^2/(2K)+q^2/L_d=1/(2K)$ reduces exactly to $A^2+4d(1-d)=1$, and $\operatorname{Var}_*(B)=q^2$ reduces to $1-s=2q$; both were checked exactly.
- **Achievability.** The OR construction gives covariance exactly $\sqrt2\Delta-\Delta^2$ and $\sigma=2K\Delta^2+O(\Delta^3)$. For $d>0$, the perturbation has derivative $A^2+4d(1-d)=1$ and cost $2K(A^2+4d(1-d))=2K$.
- **Numerical cross-check** (`code/referee_md_numerics.py` [C], [D]). Multi-start optimisation of $\sigma/(K\Delta^2)$ at $\Delta=0.01,0.005,0.0025$:

  | Case | $\Delta=0.01$ | $\Delta=0.005$ | $\Delta=0.0025$ | Trend |
  |---|---|---|---|---|
  | EGC, $d=0$ (with time-sharing envelope) | $1.870$ | $1.931$ | $1.965$ | $\to2$ linearly in $\Delta$ |
  | EGC, $d=0.1$ (all 16-cell laws with fair $X$) | $1.851$ | $1.922$ | $1.960$ | $\to2$ |
  | EGC, $d=0.3$ (all 16-cell laws with fair $X$) | $1.744$ | $1.864$ | $1.930$ | $\to2$ |
  | ZB with a fair common bit, $d=0.1$ | $1.005$ | $1.003$ | $1.001$ | $\to1$ |
  | ZB with a fair common bit, $d=0.3$ | $1.016$ | $1.008$ | $1.004$ | $\to1$ |

  These are local optimisations, so they are evidence for the converse, not proof.
- **Caveats.**
  - "Exact factor 2" means $\lim_{\Delta\downarrow0}\sigma_{\rm EGC}/\sigma_{\rm ZB}=2$. It is a statement about first-order behaviour at the no-excess line, not a global gap.
  - The ZB side, $\sigma_{\rm ZB}=(K+o(1))\Delta^2$ for $d>0$, is codex-wave-md Claim 3, which this audit did not fully re-prove. A manuscript must prove it in full.
  - The VKG$=$ZB remark for two descriptions is correct. It is stated as Corollary 2 in Wang–Chen–Zhao–Cuff–Permuter (2011).

### 4. $\sqrt2$ Wyner-type statement (neon Claim 5): PASS

**[proved] Every step re-derived.**

- **Identities.** The three $g$-identities in odds coordinates, the Cauchy–Schwarz weights summing to 1, and the reduction to (9) are all correct.
- **Lemmas.** Lemmas I1–I3 are correct, including all subcases. The exact checks covered the SOS identity, $Q_1(w,1)$, $A(3/4)=31/384$ and $13/384$.
- **Tight AM–GM constant.** The AM–GM constant is $0.6667902\ldots$, only $1.24\times10^{-4}$ above $2/3$, and was confirmed with intervals. The $t\ge1.5$ constant is $0.679353\ldots$.
- **Coefficient inequality, Claim 5(b).** $c_n\le2/(n(n-1))$ was checked exactly for $n\le400$. The analytic tail bound at $n=16$ is $1.84902<1.851$.
- **Grid evidence.** A 3721-point grid at 40 digits gives a maximum of $I(AB;Z)/\sqrt{2I(A;B)}$ of $1-3\times10^{-11}$, approached only as $\rho\to0$ (`code/referee_claim5_grid.py`).
- **Significance.** This is tangential to the problem. It only sharpens a lemma of the exponent-3 approach of gemini-b1, which the exponent-2 multiscale converse supersedes. It also covers only equal marginals, while gemini-b1's application needs all binary pairs. For the doubly symmetric binary source the bound already follows from Wyner's 1975 closed form.

## Literature and novelty triage

**Versions read.**
- Full text: Witsenhausen–Wyner 1981 (BSTJ OCR); Song–Shao–Chen 2014; Wang–Chen–Zhao–Cuff–Permuter 2011 (arXiv:0909.3135); El Gamal–Kim lecture notes (arXiv:1001.3404v1, ch. 14).
- About 55%: arXiv:2612.16425 v1 (Brolin–Chen–Liu, Dec 2026).
- Abstract or bibliographic data only: Berger–Zhang 1983, Ahlswede 1985, Zhang–Berger 1987 and 1995, Fu–Yeung 2002, VKG 2003, Ozarow 1980, EGC 1982, Witsenhausen 1976.
- Wolf–Wyner–Ziv 1980: via an OCR summary only.

**What is known.**
- **At $D_0=0$, $R=1/2$:**
  - Wolf–Wyner–Ziv proved $D\ge1/6$, and Witsenhausen–Wyner improved this to $D>1/5$.
  - EGC achieves $(\sqrt2-1)/2$, and Berger–Zhang 1983 proved the matching converse.
  - The problem file currently credits the attainment to "Zhang–Berger 1983", which reverses the roles. This is a catalog fix for the owner of `problems/`.
- **No excess rate:** Ahlswede 1985 and Zhang–Berger 1987 characterise the no-excess line for $D_0>0$.
- **EGC vs ZB:** the only quantitative EGC-vs-ZB number found is a single point, $(0,0.1,0.1)$, where EGC needs sum rate $1.2564$ and ZB $1.2057$ (quoted in El Gamal–Kim).
- **Excess-rate converses:** the known converses (Witsenhausen–Wyner; Song–Shao–Chen) are vacuous near $D_*$.
- **Brolin–Chen–Liu 2026:** works on general finite alphabets (ZB is not tight for a ternary example). It contains no binary or excess-rate scaling result in the part read.

**Searches** (by a delegated literature pass): arXiv API and the web for "binary multiple descriptions excess rate", "Zhang-Berger region tightness", "multiple description binary symmetric source outer bound", "hypercontractivity multiple descriptions converse", and "Wyner common information binary square root".

**Novelty conclusion.** Within the sources checked, none of the following appears in print:
- a $\sqrt{\sigma\log(1/\sigma)}$ outer bound;
- the stability exponent $1/2$ near the no-excess line;
- the local EGC/ZB factor 2.

The Zhang–Berger 1987 full text was not accessible, so a local EGC computation there cannot be excluded. A manuscript must check it.

**Scores (IEEE T-IT rubric) for a manuscript built from the PASS items.**

| Axis | Score | Reason |
|---|---|---|
| Correctness | 4/5 | Capped while Lean is pending. Two inherited ingredients are sketch-level: the local compactness lemma and the ZB coefficient $K$ for $d>0$. |
| Novelty | 3/5 | The exponent $1/2$ and the factor 2 appear new. The multiscale converse at $d=0$ is due to the earlier codex attempt. Neon's additions are the extension to $d>0$, a constant factor, and a local EGC computation. |
| Significance | 3/5 | Fixes the stability exponent of a classical 1980 problem up to a $\sqrt{\log}$ factor and quantifies the role of the common codeword. It does not settle $D^{\rm bin}(R)$ or ZB optimality. |
| Exposition | 2/5 | Attempt-file prose dense with references to the repository, and an overstated "barrier". Needs a full rewrite. |

**Strongest case for rejection.** The main theorem leaves an unexplained $\sqrt{\log(1/\sigma)}$ gap. The headline 13% gain is a constant in front of a factor that is probably an artefact of the proof. The factor 2 is a first-order local computation. Two load-bearing local lemmas are currently only sketched.

## Recommendation: Draft as Note

A manuscript may include only these:

1. **Theorem (operational stability converse, all $d\in[0,1/2)$).** Neon Claim 2, with the $d=0$ multiscale machinery of codex-new-r1-b proved in full, and the corollary $\lim_{\sigma\downarrow0}\ln G_d(\sigma)/\ln\sigma=1/2$.
2. **Theorem (sharpened asymptotic constant).** Neon Claim 3(a), constant $(1-s^2)\operatorname{arsinh}1$, with the $T'$–$Z$ coupling remark added.
3. **Theorem (local EGC coefficient and factor 2).** Neon Claim 4, conditional on including complete proofs of the local compactness inequality and of $\sigma_{\rm ZB}=(K+o(1))\Delta^2$ for $d>0$. Otherwise state it for $d=0$ only.

Neon Claim 3(b) may appear only as a remark with the numerical certificate, unless the global double-tangent inequality is proved. Neon Claim 5 should be left out of this note because it is off-topic.

## Dead ends

None new. I tried to see whether the $\mathrm{DSBS}(s^2)$ tightness of step (3) propagates to the full converse. It does not: tightness of the pairing step requires an $X^n$ aligned with the martingale increments of $m$, and none is known. This matches neon's Dead end 3.

## Verification code

All files are in `attempts/binary-multiple-descriptions-excess-rate/code/`.

| File | Run with | Runtime | What it does |
|---|---|---|---|
| `referee_exact_checks.py` | `.venv/bin/python` (mpmath) | <1 s | Exact arithmetic in $\mathbb Q(\sqrt2)$ and rationals, and interval checks for every constant above. All asserts pass. |
| `referee_claim5_grid.py` | `.venv/bin/python` (mpmath) | ~4 s | 40-digit grid for Claim 5 and its lemmas. |
| `referee_md_numerics.py` | `python3` (numpy, scipy) | ~2.5 min | Floating-point evidence for [A] Claim 2 ratios, [B] $\mathrm{DSBS}$ LCE certificate and energy, [C] and [D] EGC/ZB local coefficients. |
