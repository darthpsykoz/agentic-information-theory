---
problem: communication-constrained-closeness-testing
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee pass with fresh context over the two full-solution claims of
2026-12-12, `2026-12-12-codex-new-r1-c.md` (codex) and `2026-12-12-gemini.md` (gemini). The two
files state **the same theorem** in every regime, by largely independent proofs. I checked every
step of both upper bounds and all three lower-bound components line by line, and found **no
mathematical gap**. The repairs needed are editorial: one overreaching side claim in gemini
(Claim 5, blackboard), novelty attributions, and a misattribution in the problem file. The
surviving theorem is:

> For public-coin $\ell$-bit protocols, all $k\ge 3$, $\varepsilon\in(0,1)$ and $1\le\ell<\log_2k$,
> with absolute constants,
> $$n^*_{\rm NI}(k,\varepsilon,\ell)\asymp n^*_{\rm SI}(k,\varepsilon,\ell)\asymp
> \max\Big\{\frac{k^{2/3}(1-\varepsilon)^{1/3}}{\varepsilon^{4/3}},\ \frac{k}{\varepsilon^2 2^{\ell/2}}\Big\}.$$

So sequential interaction gives only a constant-factor gain. No frozen Lean statement exists for
this problem (`lean_status: pending`, and `grep -ril closeness lean/InfoTheory/Problems/` returns
nothing), so a formal resolution is not yet possible.

## Approach

1. Reconcile the two formulas in every regime.
2. Re-derive each inequality in both proofs, with particular care over: the overlap term near
   $\varepsilon\to1$; the hashing reduction; Poissonization and flattening; the interactive
   lower bound (correlation through the transcript); constants uniform in $(k,\varepsilon,\ell)$;
   and whether the bounds answer the problem exactly as written.
3. Run brute-force and Monte-Carlo checks of the load-bearing identities
   (`code/referee_checks.py`).
4. Novelty search: read the primary sources directly (texts below).

## Claims

1. **[proved]** *(Agreement.)* The two formulas are identical. Codex writes
   $A+B$ with $A=k/(\varepsilon^2\sqrt{2^\ell})$ and $B=(k^2(1-\varepsilon)/\varepsilon^4)^{1/3}$;
   gemini writes $\max\{R,M\}$ with $R=B$ and $M=A$. They agree in every regime: $\varepsilon\to0$;
   $\varepsilon\to1$, where $R\to0$ and the rate tends to $\asymp k/2^{\ell/2}$; $2^\ell\uparrow k$,
   where $M\downarrow\sqrt k/\varepsilon^2$, the centralized Paninski term; and small $k$, since
   $\ell\ge1$ and $\ell<\log_2k$ force $k\ge3$. No regime discrepancy exists.
2. **[proved]** *(Upper bound.)* $n^*_{\rm NI}\lesssim A+B$. Both protocols are correct as written:
   gemini Claim 2 (random hash to $L=2^{\lfloor\ell\rfloor}$ buckets, then DK flattening, then a
   self-normalized CDVV statistic) and codex Claim 1 (bucket plus public random sign, with a
   signed-collision statistic calibrated by the observed repeat count). The step-by-step checks
   are in Details §2.
3. **[proved]** *(Communication lower bound, all $\varepsilon\in(0,1)$.)* $n^*_{\rm SI}\gtrsim A$.
   Both proofs are correct: codex Claim 2 (a direct closeness prior, with a martingale potential
   $V_r$ and an active-point counting argument) and gemini Claim 3 (Prop. 3.1, plus the public-coin
   simulation of the $Q$-side for $\varepsilon\le1/2$ and the pair-swap involution for
   $\varepsilon>1/2$). For $\varepsilon\le1/2$ this is a direct corollary of
   Acharya–Canonne–Liu–Sun–Tyagi, Corollary 8 (see Claim 6).
4. **[proved]** *(Centralized overlap lower bound.)* $n^*_{\rm SI}\ge n^*_{\rm central}\gtrsim B$
   whenever $B$ dominates. Both heavy/light Poissonized constructions are correct: gemini Claim 4
   (i.i.d. coordinates, with exact cancellation at $(0,0),(1,0),(0,1)$) and codex Claim 3 (pair
   blocks, a random heavy mass of $\rho$, and the closed-form Poisson $\chi^2$).
5. **[proved]** *(Theorem.)* Claims 2–4 give the displayed theorem with absolute constants.
   Interaction helps by at most a constant factor. As a by-product, centralized closeness testing
   satisfies
   $n^*_{\rm central}(k,\varepsilon)\asymp\max\{k^{2/3}(1-\varepsilon)^{1/3}/\varepsilon^{4/3},\ \sqrt k/\varepsilon^2\}$
   uniformly over $\varepsilon\in(0,1)$. The upper bound is gemini's tester with $h=\mathrm{id}$;
   the lower bounds are Claim 4 and codex Claim 2 with full messages.
6. **[proved]** *(Novelty and attribution corrections.)*
   - (a) The background bullet in the problem file says ACLST show that "sequential interaction
     strictly improves closeness testing and high-dimensional Gaussian testing". The arXiv text
     2007.10976 does not support this. Its only separation (Theorem 9) is for **uniformity**
     testing under **leaky-query channels**: $\Theta(k/\varepsilon^2)$ non-interactive versus
     $\Theta(k^{3/4}/\varepsilon^2)$ interactive. The word "closeness" occurs in that paper only in
     a reference title. Both attempts flagged this correctly. The problem file should be fixed by
     its owner; it lies outside this attempt's write scope.
   - (b) For $\varepsilon$ bounded away from 1, the theorem follows quickly from published tools.
     Upper bound: domain compression (ACHST, COLT 2020) shrinks TV by a factor of
     $\sqrt{L/k}$, and the CDVV tester on $[L]$ then needs
     $L^{2/3}(\varepsilon\sqrt{L/k})^{-4/3}+\sqrt L(\varepsilon\sqrt{L/k})^{-2}=k^{2/3}/\varepsilon^{4/3}+k/(\varepsilon^2\sqrt L)$
     samples. Lower bound: ACLST Corollary 8 (interactive uniformity testing
     $\Omega(k/(\varepsilon^22^{\ell/2}))$, via public-coin simulation of the $Q$-users) together
     with the CDVV centralized lower bound.
   - (c) What appears to be unrecorded is the **overlap-sensitive term
     $k^{2/3}(1-\varepsilon)^{1/3}/\varepsilon^{4/3}$**, both centralized and under communication
     constraints, together with the $\varepsilon\in(1/2,1)$ case of the communication lower bound.
     I found neither in the sources listed under References. That is not a priority claim.

## Details

### 1. Scope versus the problem statement

- The problem file has no frozen Lean `Statement`, so the question "exactly as written" refers to
  the markdown statement. Both proofs match it on every point:
  - $2n$ users, one sample each, with group membership known;
  - public coins, and messages that are deterministic given $(U,\text{sample})$ in the
    non-interactive case;
  - a fixed speaking order in the sequentially interactive case;
  - success probability $2/3$ on both sides, and the full range $\varepsilon\in(0,1)$.
- Private encoder randomness can be folded into $U$ without loss. Gemini does this explicitly;
  codex does it implicitly when it fixes the public coins.
- Real versus integer $\ell$: both attempts use $2^{\lfloor\ell\rfloor}$ symbols. The rate changes
  by at most $\sqrt2$.

### 2. Upper bound: line-by-line checks

**Gemini Claim 1 (compression).**
- Symmetrization gives $\mathbb E D\ge\frac L4\mathbb E|Z_1-Z_1'|$.
- Given $B$, the signs $\sigma_x$ are i.i.d. Rademacher, because $(1,0)$ and $(0,1)$ are equally
  likely.
- The 4th-moment Khintchine/Hölder step gives $\mathbb E|W|\ge\sqrt{V/3}$.
- The $\ell_2$ bound uses $p=\tfrac2L(1-\tfrac1L)\ge\tfrac1L$.
- The $\ell_1$ bound uses Cauchy–Schwarz with $N=1+N_{-x}$, then Jensen on the convex function
  $(1+t)^{-1/2}$, then monotonicity of $p/\sqrt{1+(k-1)p}$ and $L+k-1<2k$. This gives
  $\mathbb E D\ge\sqrt{L/k}\,\mathrm{TV}/(2\sqrt6)$.
- Efron–Stein with bounded differences $|\Delta_x|$ gives $\mathrm{Var}\le\frac12\|\Delta\|_2^2\le24(\mathbb ED)^2$.
- Paley–Zygmund then gives probability $\ge1/100$. All checked. The Monte Carlo in the code (part c)
  is consistent, including near-disjoint heavy/light pairs and the two-atom pair.

**Gemini Claim 2.**
- Factorial moments:
  - $\mathrm{Var}\,W(W-1)=4\lambda^3+2\lambda^2$, since $(W)_2^2=(W)_4+4(W)_3+2(W)_2$;
  - the CDVV variance is $2m^2(p+q)^2+4m^3(p-q)^2(p+q)$, so
    $\mathrm{Var}Z\le2m^2B+4m^3\sqrt BA$;
  - $\sum(p+q)^3\le B^{3/2}$.
- Lemma 2.1 (both branches) checked.
- Completeness: $10\sqrt{\tilde V}\ge5\sqrt{\mathrm{Var}Z}$ on the Lemma-2.1 event. Batch 1 and
  batch 2 are disjoint Poissonized user segments, so they are conditionally independent given
  $(h,S)$.
- The overlap step is the key new point.
  - $P_hQ_h\le M_h(P_h+Q_h)+P'_hQ'_h$, where $M_h$ is the push-forward of $\min(P,Q)$, and
    $\sum M=1-\mathrm{TV}\le1-\varepsilon$.
  - $\mathbb E[1/(1+\mathrm{Poi}(\lambda))]=(1-e^{-\lambda})/\lambda\le1/\lambda$ gives
    $\mathbb E_S\langle p,q\rangle\le2(1-\varepsilon)/r+\langle P'_h,Q'_h\rangle$.
  - $\mathbb E_h\langle P'_h,Q'_h\rangle\le\mathrm{TV}^2/L\le1/L$, because $P'Q'\equiv0$ pointwise.
- Soundness constants:
  - $A\ge\varepsilon^2/(264k)$, from $L'\le11L$;
  - $B=A+4\langle p,q\rangle$;
  - $u=m_2A/\sqrt B\ge3200$;
  - $(u^2/16)\ge50+100u$.
  All checked.
- Block amplification ($T=500$, with good probability $\ge1/250$), majority vote
  ($e^{-11.2}$), and the Poisson overflow bound $(e/4)^{\mu}$ checked.
- The case analysis $r=\min(L,\max(1,\lceil R\rceil))$ uses the identity
  $k\sqrt{1-\varepsilon}/(\varepsilon^2\sqrt R)=R$ (equivalently $R^3=k^2(1-\varepsilon)/\varepsilon^4$).
  When $R>L$: $L<R\le k^{2/3}\varepsilon^{-4/3}$ implies $L<M$. Checked.

**Codex Claim 1 (independent route).**
- Under the null, the conditional variance is $\sum_j 2(T_j-1)/T_j\le2N$. Each bucket's statistic
  is $\frac2r\sum_{a<b}\epsilon_a\epsilon_b$.
- Under the alternative:
  - the linear and quadratic chaos parts give $\le4F+2N$;
  - $\mathrm{Var}F\lesssim m$, because $u_j^2\le1$ and $\mathrm{Var}f(T)\lesssim g(x)$;
  - $\mathbb E_\sigma m^2\le3(\mathbb E_\sigma m)^2$ follows from Cauchy–Schwarz and
    $\mathbb E u_j^4\le3(\mathbb Eu_j^2)^2$;
  - weighted Cauchy–Schwarz gives $R\ge4t^2\varepsilon^2/(k+2t\lceil k/b\rceil)$.
- The overlap enters through $s_i^2-d_i^2=4P_iQ_i\le4s_i\min(P_i,Q_i)$. This bounds the diagonal
  part of $D$ by $R+4t(1-\varepsilon)$.
- The case split $t\gtrless b$ yields $m^2\gg D+m$ once $t\ge C(A+B)$. Checked.
- Codex says "$b=M/2$ buckets plus 1 sign bit $=\ell$ bits". For $\ell=1$ this gives $b=1$, a pure
  sign test, which is still valid.

### 3. Communication lower bound: line-by-line checks

**Gemini Prop. 3.1.**
- The predictive message law under the mixture is $\sum_xW(y|x)P_{\mu_{t-1}}(x)$, because $P_z$ is
  affine in $z$. This gives the exact $\chi^2=\gamma^2\mu^\top H\mu$.
- $\|H\|_{op}\le1/m$ and $\mathrm{tr}H\le L_{\max}/(2m)$, using $d_r^2\le|d_r|\le a_r$. The code
  (part d) is consistent.
- Gaussian linearization:
  $\mathbb E_{\rm unif}e^{\lambda Z^\top AZ}\le\prod(1-2\lambda\sigma_j)^{-1/2}$, with
  $2\lambda\sigma_j\le1/2$, and $-\frac12\ln(1-u)\le u$ on $[0,1/2]$.
- Donsker–Varadhan then gives
  $\mathbb E[Z^\top HZ]\le\frac4mI(Z;Y^{t-1}|U)+L_{\max}/m$.
- The mutual-information recursion $I_t\le(1+4\gamma^2/m)I_{t-1}+\gamma^2L_{\max}/m$ holds. The
  compensation identity is used correctly: $I(Z;Y_t|\cdot)\le\mathbb E D(p_Z\|p_0)$.
- Bernoulli Pinsker plus superadditivity for independent $Z_r$ gives
  $\mathbb E\|\mu\|^2\le2I$.
- The final bound $D(\bar{\mathbf p}\|\mathbf p_0)<e\gamma^4L_{\max}N^2/m^2$ and the case
  $N>m/(4\gamma^2)$ are both checked.
- Both reductions check:
  - simulating the $Q$-side from $P_0$ with public coins (valid because the null is
    $P=Q=P_0$);
  - the pair swap $\tau$ with $\tau_\#P_z=P_{-z}$, which is disjoint from $P_z$ at $\gamma=1$
    (TV $=1\ge\varepsilon$).

**Codex Claim 2.**
- $V_r$ is a sum of squared martingales in the filtrations $\sigma(H_r,z_{-i})$, so increments are
  orthogonal.
- Per cell, the squared update for a split pair is
  $4p^2(1-p)^2e^2/(h^2q)$, with $q\ge(a+p)/(2h)$. Using $p(a+1)\le a+p$, this is at most
  $(8e^2/h)\,p/(a+1)$.
- $p/(a+1)=\mathbb E[\mathbf 1\{i\text{ active in cell}\}/\#\text{active}\mid H_r,z_{-i}]$. The
  tower property and $\sum_i\mathbf 1\{\cdot\}/\#\le1$ then give at most one unit per cell, hence
  $V_{r+1}-V_r\le16e^2M/h$.
- Jensen gives $\mathbb E[\mathbb E[z_i|H_r]^2]\le\mathbb E[\mathbb E[z_i|H_r,z_{-i}]^2]$.
- The input $\chi^2$ to uniform is $e^2\sum\mu_i^2/h$.
- Hence $\mathrm{KL}\lesssim n^2e^4M/h^2$ for each mixture against the same uniform reference.
  Pinsker plus the triangle inequality finish the argument.
- This argument covers all $e\in(0,1)$ directly, because the alternative uses opposite signs and
  has TV exactly $e$. It is the cleaner route for a manuscript.

### 4. Overlap lower bound: line-by-line checks

**Gemini Claim 4.**
- $\nu_0$ and $\nu_1$ agree at $(0,0),(1,0),(0,1)$.
- For $s\ge2$ the differences are $\beta e^{-2v}v^s(2^{s-1}-1)/s!$ on the axes and
  $\beta e^{-2v}v^s/(a!b!)$ off the axes, with $2(2^{s-1}-1)^2+2^s-2\le4^s$. This gives
  $\chi^2\le16e^2\beta^2v^4/\alpha$. Brute force (part b) confirms it.
- KL $\le64e^2c_0^3<0.06$.
- Parameter inequalities $\alpha,v<10^{-5}$ and $n\eta_1>1.7\times10^7$ follow from
  $k\varepsilon^4(1-\varepsilon)^2>200^6$.
- Normalization:
  - for $\varepsilon\le1/2$: light mass concentration gives
    $\mathrm{TV}\ge1.3\varepsilon/1.1$;
  - for $\varepsilon>1/2$: heavy-count concentration gives overlap $\le\frac56(1-\varepsilon)$.
- De-Poissonization by shuffling the histogram into an exchangeable sequence and taking
  prefixes. Checked.

**Codex Claim 3.**
- The closed form $\sum_yf_af_b/H=\exp((a-4\mathbf1)\cdot(b-4\mathbf1)/4)$ holds, and so does the
  pair value $2e^{16(1-u)^2}[\cosh(16u^2\alpha^2)-1]$. Brute force (part a) agrees to $10^{-11}$.
- KL $\le h u^4\alpha^4e^{16}\cdot O(1)/\rho=O(c^3)$.
- Normalization: codex asserts that the alternative TV $\ge\alpha(1-\delta/10)$. This is exact,
  since
  $$\frac{1-J/h}{L}=1-\frac{J}{tL}\ge1-\frac{J}{t}\ge1-\frac{\delta}{10}\quad(L\ge1).$$
  Then $\alpha(1-\delta/10)\ge\varepsilon$ in both cases, $\alpha=1$ and $\alpha=2\varepsilon$. No
  repair is needed.

### 5. Corrections (editorial; no change to the theorem)

- **Gemini Claim 5, blackboard clause.** "For $\ell=1$, blackboard equals SI" is outside the
  problem and should carry `[sketch]`, not `[proved]`. The issues are an adaptive speaking order
  and possible data-dependent silence. Silence makes the alphabet size 3, which the Prop. 3.1
  argument absorbs with $L_{\max}=3$, so the conclusion survives with changed constants.
- **Gemini Claim 3 and Claim 1 novelty.** For $\varepsilon\le1/2$, Claim 3 re-proves ACLST
  Corollary 8 (plus a one-line reduction). Claim 1 is a self-contained version of
  ACHST domain compression.
- **Both files.** Neither cites ACLST Corollary 8 as the immediate source of the
  $\varepsilon\le1/2$ part of the communication lower bound. A manuscript must do so.

## Verification

- All steps above were re-derived by hand.
- `code/referee_checks.py` (standard library, about 8 s) checks four things:
  - (a) codex's Poisson $\chi^2$ closed form against a truncated brute-force sum (relative error
    $\le4\times10^{-11}$);
  - (b) gemini's $\chi^2(\nu_1\|\nu_0)$ bound at four parameter points (it holds with margin);
  - (c) gemini's compression probability on adversarial pairs (observed $\ge0.5$ against the
    claimed $\ge0.01$);
  - (d) the trace and operator-norm bounds on $H(W)$ for random deterministic encoders (ratio
    $\le1$).
- These checks only guard against algebra slips. They prove nothing.
- No Lean work was done; there is no frozen statement to target.

## Dead ends

- *Searching for a regime discrepancy.* The likely trouble spots were $\varepsilon\to1$ with
  $2^\ell$ close to $k$, and small $\varepsilon$ with $2^\ell$ small. None exists: the overlap term
  matters only when $2^\ell\gtrsim k^{2/3}\varepsilon^{-4/3}(1-\varepsilon)^{-2/3}$, and both
  attempts handle it.
- *Searching for a published "interactivity helps for closeness" result.* This could have refuted
  both attempts. ACLST's only separation is for leaky-query uniformity testing; there is none for
  closeness under bit constraints.
- *Searching for a published overlap-dependent centralized rate.* Not found. Lam-Weil–Carpentier–
  Sriperumbudur (local minimax closeness rates, arXiv 1902.01219) is local around a reference
  $p$, with log factors. I did not check whether its rates specialize to the
  $(1-\varepsilon)^{1/3}$ term; a manuscript must check this.

## References

- Prior attempts: `2026-12-12-codex-new-r1-c.md` and `2026-12-12-gemini.md` (both verified above).
- J. Acharya, C. L. Canonne, Y. Liu, Z. Sun, H. Tyagi, "Interactive inference under information
  constraints," arXiv:2007.10976. Read in arXiv PDF form: Corollary 8 and Theorem 9
  (leaky-query), pp. 8–9.
- J. Acharya, C. L. Canonne, H. Tyagi, "Inference under information constraints I/II,"
  arXiv:1812.11476 and arXiv:1905.08302. Full text grepped: no closeness results.
- J. Acharya, C. L. Canonne, Y. Han, Z. Sun, H. Tyagi, "Domain compression and its application to
  randomness-optimal distributed goodness-of-fit," COLT 2020 (PMLR 125). Text grepped: closeness
  appears only in references.
- S.-O. Chan, I. Diakonikolas, G. Valiant, P. Valiant, "Optimal algorithms for testing closeness
  of discrete distributions," SODA 2014, arXiv:1308.3946.
- I. Diakonikolas, D. Kane, "A new approach for testing properties of discrete distributions,"
  FOCS 2016, arXiv:1601.05557. Flattening.
- C. L. Canonne, A. V. Singh, "Closeness testing from distributed measurements," ALT 2026,
  PMLR 313. Abstract read: asymmetric model, with $M$ raw $q$-samples centrally and $\ell$-bit
  $p$-users.
- J. Lam-Weil, A. Carpentier, B. K. Sriperumbudur, "Local minimax rates for closeness testing of
  discrete distributions," arXiv:1902.01219. Abstract only.
- Web searches (2026-12-12): "distributed closeness testing communication constraints
  interactive"; "closeness testing TV close to 1 / nearly disjoint / overlap". No match for the
  theorem in this exact model.
