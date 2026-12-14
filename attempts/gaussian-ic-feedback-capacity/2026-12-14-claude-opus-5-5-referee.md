---
problem: gaussian-ic-feedback-capacity
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee audit of
`2026-12-13-claude-opus-5-5-epi-slack-anatomy.md` and its code. I re-derived each claim and checked
it with my own numerics. For Claims 1–3 I used exact Gaussian projections at 80 digits, written
without the attempt's Riccati or DARE code. For Claim 4 I solved the Lyapunov equation in exact
rationals. For Claim 5 I used exact symbolic series. I also read the primary sources.

Verdicts:

- **Claims 1, 2, 3 and 6(a)–(c): PASS.**
- **Claims 5 and 6(d): PASS-after-repair.** The repairs fix one wording error and one mislabelled
  sentence.
- **Claim 4: the reproduced point is confirmed.** It is labelled `[heuristic]`.
- **Claim 7:** an honestly labelled, low-confidence conjecture.

The attempt does not misstate any mathematics. Its contribution is diagnostic. It explains why one
unpublished outer bound and one known family of schemes stay apart in a single limit, and it proves
no new capacity bound. Scores (IEEE T-IT rubric): Correctness 4, Novelty 2, Significance 1,
Exposition 3. **Recommendation: Hold/archive.** Do not draft a Note.

**What the "1/4 bit" and "1/2 bit" are.** Neither is a constant of Suh–Tse.

- Suh–Tse (IEEE T-IT 57(5), 2011, read in full) state a gap of 2 bits/s/Hz per user for the region
  and 1 bit/s/Hz for the symmetric capacity. Their channel is complex, with arbitrary phases.
- The 1/4 bit is the limiting supremum of $R_{\rm out}^{\rm simple}-R_{\rm in}$ in
  `2026-12-12-gemini.md`. The units are bits per real channel use **per user**, so it is 1/2 bit in
  the sum. $R_{\rm out}^{\rm simple}$ is the EPI outer bound of `2026-12-12-codex-new-r1-d.md`
  (Claim 2) at $\rho=1$. $R_{\rm in}$ is the blended-gain one-tap rate. The supremum is approached
  only as $s\to0$ and $s^2P\to\infty$, that is, $\mathrm{INR}\to\infty$ with $\mathrm{INR}/\mathrm{SNR}\to0$.
- The "1/2 bit" of leakage is measured in the units of the EPI inequality
  $R_2+f_s(R_1)\le\frac12\log_2V$. Since $\frac{d}{dR}[R+f_s(R)]\to2$ in that limit, 1/2 bit of
  slack there becomes 1/4 bit per user of rate. It equals 1/2 only **in the limit**. At every finite
  point I computed it is strictly below 1/2, for example 0.4923 at $P=10^{12}$, $s=10^{-4}$.

## Approach

1. Fixed the exact objects first.
   - **Outer bound:** codex Claim 2,
     $R_2+f_t(R_1)\le\frac12\log_2V_2$ with $f_t(x)=\frac12\log_2\frac{1+t^22^{2x}}{1+t^2}$.
   - **Genie:** receiver 1 is given $(M_2,Y_2^n)$ on top of $Y_1^n$. This is the step
     $R_1\le\frac1n\sum_jJ_j$, where
     $J_j=h(W_j\mid M_2,Y_1^{j-1},Y_2^{j-1})-h(N)$.
   - **One-tap linear schemes:** $X_{k,j+1}=a_k(X_{k,j}-g_kY_{k,j})$, where $X_{k,1}=\theta_k$ is a
     Gaussian message proxy with variance $\delta^2$. This is the Kramer / Truong–Yamamoto
     Corollary 2 family.
   - **"Tight":** equality of per-symbol limits as $j\to\infty$, which means equal rates. It is not
     equality at finite $n$: the finite-$n$ mutual informations differ by $O(1)$.
2. Re-derived every step by hand (see Details).
3. Wrote independent code.
   - `code/referee_slack_exact.py` treats every variable of the closed loop as a linear form in
     $(\theta_1,\theta_2,Z_1^n,Z_2^n)$. It computes each conditional variance by Gram–Schmidt
     projection in mpmath at 80 digits.
   - It finds $a$ by bisection on a high-precision stationary-covariance iteration. It does not use
     the gemini or attempt closed form for $a$.
   - The attempt's closed forms ($\sigma^2$, the Riccati root $\tau^2$, $\Lambda_b$) are only
     compared at the end.
   - `code/referee_lowsnr_and_limits.py` (sympy) re-derives the blended fixed point, all low-SNR
     slopes and the codex $(24,3,1,\tfrac12)$ determinant.
   - `code/referee_lti2_check.py` re-checks the order-2 scheme of Claim 4 with an exact rational
     Lyapunov solve.
4. Read the primary literature. The sources are listed under Novelty check.

## Claims

1. **[proved]** *(Claim 1, genie tightness: PASS.)* For every one-tap scheme with $|a_1|>1$,
   $$I(\theta_1;Y_1^n,Y_2^n\mid\theta_2)=\tfrac12\log_2\Big(1+\delta^2(1+t^2)\tfrac{a_1^{2n}-1}{a_1^2-1}\Big)\quad\text{and}\quad\operatorname{Var}(X_{1,j}\mid T_j)\to\frac{a_1^2-1}{1+t^2},$$
   so the per-symbol genie term tends to $\log_2|a_1|$.
   - The attempt's proof is correct. Given $\theta_2$, the past outputs are in causal one-to-one
     correspondence with the $2(j-1)$ independent observations $a_1^{i-1}\theta_1+Z_{1,i}$ and
     $ta_1^{i-1}\theta_1+Z_{2,i}$.
   - Numerically, genie$-R$ is at most $10^{-23}$ at all five test points (80-digit arithmetic,
     $n=40$). $\operatorname{Var}(X_1\mid T)$ matches $\sigma^2$ to 12 digits.
   - Scope 1: the identity does not depend on $g_1$, on user 2's parameters, or on the power
     constraint.
   - Scope 2: the equality with receiver 1's own rate uses only the sandwich
     $I(\theta_1;Y_1^n)\le I(\theta_1;Y_1^n,Y_2^n\mid\theta_2)$ together with Kramer decoding at
     rate $\log_2|a_1|$. That decoding needs bounded power.
   - Scope 3: the result is structural and close to elementary. Any observation of
     $a_1^{i}\theta_1$ in unit noise yields rate $\log_2|a_1|$, so a genie that adds a second such
     observation cannot raise the rate.
   - Scope 4: it is proved for the Gaussian proxy $\theta_1$, not for the grid-message codes of the
     operational problem. The attempt says this ("Gaussian-prior message proxy").

2. **[proved]** *(Claim 2, Riccati leakage: PASS.)* Given $(\theta_2,Y_2^{j-1})$, $X_2$ is known.
   User 1 then evolves as $X_{1,i+1}=F_1X_{1,i}-a_1g_1sX_{2,i}-a_1g_1Z_{1,i}$, a Gauss–Markov state
   with process noise of variance $q=a_1^2g_1^2$. It is observed through $tX_1+Z_2$.
   - The prediction Riccati map $\tau\mapsto F_1^2\tau/(1+t^2\tau)+q$ has fixed-point equation
     $t^2\tau^2+(1-F_1^2-qt^2)\tau-q=0$. I re-derived this exactly as stated.
   - $\Lambda_b$ is correct.
   - Numerically, my projection value of $\operatorname{Var}(X_1\mid\theta_2,Y_2^-)$ equals the
     Riccati root to 12 digits at every optimised-gain point. The leakage equals $\Lambda_b$ to 12
     digits: 0.00746724684551 at (10,1), 0.037363930208 at (100,0.1), 0.328726461784 at
     $(10^4,0.1,g=0.9)$.
   - At the non-optimised gain $g=0.5$, $(100,0.1)$, the $n=40$ value differs in the fifth digit
     (0.0509068 against 0.0509554). The reason is that the initial covariance $\delta^2=1\ll P$
     has not yet mixed to stationarity. This matters only for the limit statement. A long-horizon
     run confirms the stationary values (see Verification).

3. **[proved]** *(Claim 3, leakage tends to 1/2 bit: PASS. The `[sketch]` part can be upgraded.)*
   - With $g=P/(1+(1+s)P)$, $s\to0$ and $s^2P\to\infty$, I independently get the following. First,
     $1-g\sim s$ and $g\to1$. Second, $a^2\sim\sqrt P/(\sqrt2s)$, so $s^2a^2\sim\sqrt{\mathrm{INR}/2}\to\infty$.
     Third, $F_1^2+qs^2=2s^2a^2(1+o(1))$ and $q\sim a^2$, so $\tau^2/a^2\to2$, $\sigma^2/a^2\to1$
     and $\Lambda_b\to\frac12$.
   - Along $s=P^{-1/3}$ at 80 digits, $\frac12-\Lambda_b$ is $8.4\times10^{-2}$, $7.7\times10^{-3}$,
     $7.7\times10^{-5}$ and $7.7\times10^{-9}$ at $P=10^6,10^{12},10^{24},10^{48}$. The per-user
     gap $R_{\rm out}^{\rm simple}-R_{\rm blend}$ is $0.2327$, $0.24887$, $0.2499894$ and
     $0.249999999$ at the same points. Both rates of approach match the analysis.
   - The decomposition "EPI slack $=\Lambda_b+\Lambda_e$" is an **algebraic identity**, given two
     facts. (i) The per-symbol $I(\theta_2;Y_{2,j}\mid Y_2^{j-1})$ tends to $R$, which follows from
     the same sandwich as Claim 1. (ii) $1+t^2\sigma^2=(1+t^2a^2)/(1+t^2)$.
   - Numerically, $I_2-R$ is at most $3\times10^{-33}$, and slack and leak$+$white agree to 12
     digits at the optimised-gain points.
   - So "$\Lambda_e\to0$" follows rigorously: the per-user gap tends to $\frac14$ by direct
     asymptotics, the gap equals $\frac12(\Lambda_b+\Lambda_e)+\frac14\log_2(V_{\max}/V(\rho))+o(1)$,
     and $V_{\max}/V(\rho)\to1$. The attempt labels this a `[sketch]`, which is conservative but
     correct.

4. **[heuristic]** *(Claim 4, order-2/3 LTI numerics: label correct, one point independently
   confirmed.)* I re-ran `claude_opus_lti_sym.py 100 0.1 2 4` (5 min). It printed 2.9931652,
   reproducing the table.
   - For the printed $\theta$ and $a=497636841/62500000$ (rate $\ge2.993165200$), the exact
     rational Lyapunov solve gives stationary power $99.999991705\le100$. The closed-loop spectral
     radius is 0.415.
   - So the order-2 scheme at $(100,0.1)$ meets the power constraint and beats both the one-tap
     optimum 2.9653947 and gemini's rational 2-D controller 2.992768.
   - Two caveats. The rate $\log_2a$ relies on left-eigenvector (Bode-type) decoding of the
     unstable mode; I accept this, but it is not written out. The order-3 value and the other two
     points were not re-run.

5. **[proved]** *(Claim 5, low SNR: PASS-after-repair.)* In units of $P/(2\ln2)$, sympy gives
   exactly:
   - DF slope: $s(1+s)/2$.
   - Blended one-tap slope: $1$.
   - The U/EPI crossing $\rho_*=s(\sqrt{2+2s^2}-1)/(1+2s^2)$, and outer slope $16/9$ at $s=1$.

   The no-feedback slope bound of 1 is correct. Two repairs are needed:
   - (a) "feedback **raises** the minimum energy per bit by a factor of at least $s(1+s)/2$" is
     backwards. Feedback **lowers** $E_b/N_0|_{\min}$ by that factor, equivalently it multiplies the
     capacity per unit energy. The Summary states this correctly.
   - (b) The sentence "Every one-tap linear scheme has slope exactly 1" sits inside a `[proved]`
     claim, but the Details call it a `[sketch]`. It must move to the sketch tag.

   My check supports the sketch: the best symmetric one-tap slope, optimised over $g$, is
   $1.000000\pm10^{-6}$ at $P=10^{-8}$ for $s\in\{0.5,1,3,10\}$. The mechanism is that the
   stationary correlation satisfies $\rho=1-\epsilon=O(P)$.

   The DF Taylor expansion is elementary, and the "capacity per unit energy" reading is probably
   folklore. No priority should be claimed.

6. **[proved]** *(Claim 6, audit of earlier attempts.)*
   - **(a) PASS.** $\det(I+HKH^T)=64$ exactly at $(24,3,1,\tfrac12)$, $K=\begin{psmallmatrix}24&6\\6&3\end{psmallmatrix}$.
     I did not re-referee codex Claim 2 line by line. I did check its chain while setting up
     Claims 1–3: Fano with the genie, rotation, conditional EPI, Jensen on convex $f_t$, Gaussian
     maximality.
   - **(b) PASS.** Truong–Yamamoto, arXiv:1807.10881**v2** (read in full), give the following.
     Corollary 2, eqs. (84)–(87), is the stationary one-tap family with free gain $b$ and
     $\rho\in[0,\rho_0]$. Eqs. (99)–(100) are the fixed-point equations. Corollaries 4–5 give GDoF
     $\alpha/2$ ($\alpha>1$) and $1-\alpha/2$ ($\alpha<1$). They state no constant gap.
   - **(c) PASS.** The blended rate has slope 1, but DF has slope $s(1+s)/2>1$ for $s>1$; at
     $s=5/4$ the DF slope is $45/32$. So "exact first-order low-SNR capacity" is false on
     $(1,5/4]$.
   - **(d) PASS-after-repair.**
     - The point that "decoupling into two real ICs" is not immediate under I/Q-coupling feedback
       is fair. The fix is standard: run the same proof with the EPI in $\mathbb R^2$. So it is a
       routine gap, not an error.
     - But "halving Suh–Tse does not hold for the general complex symmetric channel" overstates
       the case. Gemini's 0.5017 is the gap between its own inner bound and its own outer bound at
       one numerical point ($m=0$, $P=100$, $s=0.681$). That shows gemini's method **does not
       establish** a halving for arbitrary phase. It does not show that the capacity gap exceeds
       1/2.
     - Suh–Tse's model does have arbitrary complex gains ($Z_k\sim\mathcal{CN}(0,1)$,
       $\mathrm{INR}=|g_{12}|^2$; arXiv:1005.3338v1, §II).
     - Repair: replace "does not hold" with "is not established".
   - **(e) PASS.** The attempt's script reproduces every printed number. The grid supremum is
     0.249448; the bracket is $[3.0122536,3.0219164]$; the other values are 2.9653947 and
     6.0916427.

7. **[conjectural]** *(Claim 7: label correct.)* The only support is Claims 3–4 and the DF/leakage
   trade-off. Note that Claim 3 concerns the blended gain. The optimised one-tap gain shows the same
   trend (attempt item [C]: $\Lambda_b=0.49096$ at $(10^{10},10^{-3})$), but no proof is given that
   the optimised gain has the same limiting constant. The lower end
   $\frac12\log_2(\mathrm{SNR}/\sqrt{2\mathrm{INR}})$ of the conjectured interval is therefore
   itself only numerically supported for the best one-tap scheme.

## Referee scores and recommendation (IEEE T-IT rubric)

- **Correctness 4/5.** No mathematical error. Two wording and labelling repairs are needed. It
  is capped at 4 because nothing is in Lean.
- **Novelty 2/5.**
  - I found no paper that evaluates converse slack on Kramer-type schemes. But the genie
    identity is near-elementary, and the Riccati leakage is a textbook Kalman computation.
  - The object analysed, the codex EPI bound, is unpublished. So the "anatomy" explains a gap
    between an unpublished bound and a known scheme family, not a gap in the literature's
    constants.
- **Significance 1/5.** It gives no new inner bound, outer bound, exact point or gap constant.
  The mechanism (refinement noise unseen by the other transmitter) is the well-known intuition
  for why linear schemes lose in weak interference. The only quantitative output is a limiting
  constant of 1/2 bit, which is not a new capacity statement.
- **Exposition 3/5.** The text is clear and honest, with correct tags apart from Claim 5. It
  mixes per-user and EPI-unit quantities without saying so, and its summary does not separate
  these 1/4 and 1/2 constants from Suh–Tse's.

**Recommendation: Hold/archive.** A Note needs Novelty $\ge3$ and Significance $\ge3$, and this
fails both. A manuscript may include **no** result of this attempt as a theorem in its own right.
If a future converse penalises the leakage term
$I(Y_{2,j};Y_1^{j-1}\mid M_2,Y_2^{j-1})$ and improves on $R_{\rm out}^{\rm simple}$, these
results could appear as motivating lemmas or remarks in that paper:
- Claims 1–2 (genie identity, Riccati leakage);
- Claim 3 (limit $\frac12$, with the $\Lambda_e\to0$ upgrade above);
- Claim 5's DF slope, as a remark.

## Details

**Units.** For the symmetric rate $R$ the EPI bound reads $R+f_s(R)\le\frac12\log_2V$. As
$s^2a^2\to\infty$, $f_s(R)=R-\frac12\log_2\frac{1+s^2}{s^2}+o(1)$, so the left side has slope
$2$ in $R$. A slack of $\Delta$ in the inequality is therefore a per-user rate gap of $\Delta/2$.
This is why $\Lambda_b\to\frac12$ "is" the per-user $\frac14$.

**Why the identity in Claim 3 is exact.**
- Write $\mathrm{innov}=\lim\operatorname{Var}(Y_{2,j}\mid Y_2^{j-1})$.
- Then $\frac12\log_2V(\rho)-R-f_s(R)$ splits into
  $[\frac12\log_2V-\frac12\log_2\mathrm{innov}]+[\frac12\log_2\mathrm{innov}-\frac12\log_2(1+s^2\tau^2)-R]+[\frac12\log_2(1+s^2\tau^2)-\frac12\log_2(1+s^2\sigma^2)]$.
- The middle bracket is $\lim I(\theta_2;Y_{2,j}\mid Y_2^{j-1})-R$.
- By the sandwich
  $n\log_2|a|-O(1)\le I(\theta_2;Y_2^n)\le I(\theta_2;Y^n\mid\theta_1)=n\log_2|a|+O(1)$, its Cesàro
  mean is 0. Because the per-symbol terms converge, the limit itself is 0.
- That leaves $\Lambda_e+\Lambda_b$.

**Long-horizon check of non-optimised gains.** See Verification. The $n=40$ discrepancy at
$g=0.5$ comes from the slowly mixing initial transient ($V_2-\operatorname{Var}(Y_{2,40})=68.6$),
not from a formula error. The formulas are stationary limits.

## Verification

- `python3 code/referee_slack_exact.py` (needs mpmath; about 60 s) runs three checks. [1]
  compares exact projections with the closed forms. [2] checks $\Lambda_b\to\frac12$ along
  $s=P^{-1/3}$. [3] checks that the per-user gap tends to $\frac14$.
- `python3 code/referee_slack_exact.py 100 0.1 0.5 200` and `... 1e4 0.1 0.9 200` are
  long-horizon runs for the non-optimised gains. 
  Result for $(100,0.1,g=0.5)$ at $n=200$:
  - $\operatorname{Var}(X_1\mid\theta_2,Y_2^-)=10.5066636205$, which equals the Riccati root to 12 digits.
  - leak $=0.0509553540685=\Lambda_b$ to 12 digits; genie$-R=6\times10^{-46}$; $I_2-R=-4\times10^{-20}$.
  - The remaining slack mismatch, $2.32911-2.22861=0.10050$, equals
    $\frac12\log_2(V_2/\operatorname{Var}(Y_{2,200}))$ with $V_2-\operatorname{Var}(Y_{2,200})=13.52$.
    The closed loop has eigenvalues $\pm0.995$, so the output variance has not yet reached
    stationarity. This is a transient, not a defect in the stationary identity.
    Caveat: this run used 80 digits while $a^{2n}\approx10^{120}$. The 12-digit agreement of the
    genie and leak terms with their closed forms indicates that the precision was adequate. A
    rerun at `DPS=250`, $n=400$ was started and then stopped unfinished to save time.
  - $(10^4,0.1,g=0.9)$ needs more precision, because $a^{2n}$ outgrows 80 digits. At $n=200$ and
    80 digits the output is numerically garbage, and I discard it. Rerun with
    `DPS=400 ... 1e4 0.1 0.9 120`:
    - genie$-R=-3\times10^{-312}$;
    - $\operatorname{Var}(X_1\mid\theta_2,Y_2^-)=736.968876187$, which equals $\tau^2$;
    - leak $=0.328726461784=\Lambda_b$;
    - $I_2-R=-3\times10^{-142}$;
    - EPI slack $1.17943093122$ against leak$+$white $1.17943093106$, with the remaining
      transient $V_2-\operatorname{Var}(Y_{2,120})=2.5\times10^{-6}$.

    This confirms the identity for a non-optimised gain. The environment variable `DPS` sets the
    precision; it should satisfy $\mathrm{DPS}\gg n\log_{10}a^2$.
- `python3 code/referee_lowsnr_and_limits.py` (sympy). It proves exactly that gemini's closed-form
  $\epsilon$ is a root of the blended fixed-point quadratic, with residual 0. It also gives the DF
  slope $s(1+s)/2$, the blended slope 1, $\rho_*$, the outer slope $16/9$ and $D=64$.
- `python3 code/referee_lti2_check.py` performs the exact rational Lyapunov solve for the order-2
  scheme at $(100,0.1)$: power $99.999991705\le100$ at rate $\ge2.9931652$.
- I re-ran the attempt's `claude_opus_slack_audit.py`, which reproduced all printed numbers, and
  `claude_opus_lti_sym.py 100 0.1 2 4`, which gave 2.9931652.
- No Lean. The problem has `lean_status: pending` and no frozen statement. No human review.

## Dead ends

- I tried to certify the order-2 rate by bisecting $a$ at fixed printed $\theta$. This fails
  because power is not monotone in $a$ when $\theta$ is fixed, which an earlier version of my
  script showed. The script now checks only the reported $a$.

## Novelty check

Sources read, all by legitimate routes:

- Suh–Tse, IEEE T-IT 57(5):2667–2685, May 2011: the published PDF from D. Tse's Stanford page, read
  in full. The model was confirmed in arXiv:1005.3338v1, §II.
- Truong–Yamamoto, arXiv:1807.10881v2: full text, Corollaries 2–5 and eqs. (84)–(108).
- Sahai–Aggarwal–Yuksel–Sabharwal, arXiv:1104.4805v3: abstract and introduction. It covers nine
  feedback architectures, with exact deterministic results and Gaussian gaps of 2.59/4.59 bits.

Sources located through searches:

- Suh–Tse's 1.7075-bit symmetric-case preprint, arXiv:0901.3580: title and abstract only.
- Tandon–Ulukus dependence-balance outer bounds, arXiv:0812.1857.
- Vahid–Suh–Avestimehr on rate-limited feedback, arXiv:1103.5426.
- Karakus–Wang–Diggavi on intermittent feedback, arXiv:1408.4590.
- Quintero–Perlaza et al. on noisy feedback, arXiv:1603.07554 and 1611.05322.

I could not locate a "Le Treust–Tulino" paper on this channel; that pairing appears to be a
misattribution in the brief.

Searches covered refinements of the Suh–Tse gap from 2012–2026, EPI/genie converses with feedback,
and linear-scheme gap analyses. They found no paper that improves the 1-bit symmetric constant for
the general complex channel, and none that analyses converse slack on linear schemes. My
conclusions:

- Gemini's equal-phase $<\frac12$ bit/s/Hz constant appears unpublished. It rests on the codex EPI
  bound, which is also unpublished.
- Claims 1–3 of the audited attempt appear unpublished. They are low-significance diagnostics (see
  scores).
- The search was not exhaustive (IEEE Xplore full text was not searched), so "new" is not
  established.

## References

- `attempts/gaussian-ic-feedback-capacity/2026-12-13-claude-opus-5-5-epi-slack-anatomy.md` (audited).
- `attempts/gaussian-ic-feedback-capacity/2026-12-12-codex-new-r1-d.md`, `2026-12-12-gemini.md` (context).
- C. Suh and D. N. C. Tse, "Feedback capacity of the Gaussian interference channel to within 2 bits,"
  IEEE Trans. Inf. Theory, vol. 57, no. 5, pp. 2667–2685, May 2011.
- L. V. Truong and H. Yamamoto, "On the capacity of symmetric M-user Gaussian interference channels
  with feedback," arXiv:1807.10881v2, 2019.
- A. Sahai, V. Aggarwal, M. Yuksel, A. Sabharwal, "Capacity of all nine models of channel output
  feedback for the two-user interference channel," arXiv:1104.4805v3 (IEEE Trans. Inf. Theory, 2013).
- R. Tandon and S. Ulukus, "Dependence balance based outer bounds for Gaussian networks with
  cooperation and feedback," arXiv:0812.1857 (IEEE Trans. Inf. Theory, 2011).
- A. Vahid, C. Suh, A. S. Avestimehr, "Interference channels with rate-limited feedback,"
  arXiv:1103.5426 (IEEE Trans. Inf. Theory, 2012).
- G. Kramer, "Feedback strategies for white Gaussian interference networks," IEEE Trans. Inf.
  Theory, 2002; Correction 2004. Not re-read in this session.
