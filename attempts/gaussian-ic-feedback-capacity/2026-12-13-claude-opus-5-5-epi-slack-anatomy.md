---
problem: gaussian-ic-feedback-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I audited both earlier attempts and then took apart the gap between the best known linear
scheme and the strongest outer bound on record, the EPI bound of `2026-12-12-codex-new-r1-d.md`
(Claim 2). For every one-tap linear scheme (Kramer / Truong–Yamamoto family), the genie step of
that bound is exactly tight: a receiver given the other message and both outputs learns no more
than the real receiver. The whole gap comes from one step, the "leakage" of transmitter 1's
private feedback knowledge into receiver 2's output, plus a small output-colouring term. I give
the leakage in closed form (a scalar Riccati equation) and prove that it tends to exactly 1/2 bit
in the weak-interference high-SNR limit. That limit is the source of the 1/4-bit-per-user barrier
in `2026-12-12-gemini.md`. Linear schemes of order 2 and 3 recover only a small part of the gap.
At low SNR I prove that feedback multiplies the symmetric capacity per unit energy by at least
s(1+s)/2 for s>1. This refutes a low-SNR optimality remark in the gemini attempt. That attempt's
GDoF-optimality claim was already published by Truong and Yamamoto. The problem remains open:
there is no exact capacity point and no smaller universal gap.

## Approach

Model, as in both earlier attempts: real symmetric channel $Y_1=X_1+sX_2+Z_1$, $Y_2=sX_1+X_2+Z_2$,
power $P$, rates in bits per real use. (Claims 1–2 hold for general $P_1,P_2,h_{12},h_{21}$.)

1. **Audit first.** I recomputed every number in both attempts and re-derived codex Claim 2 (the
   EPI bound $R_2+f_t(R_1)\le\frac12\log V_2$). I also read Truong–Yamamoto (arXiv:1807.10881v2)
   to check novelty.
2. **Direct attempt.** I looked for points where the $\rho$-optimised outer bound
   $\max_\rho\min\{U,D,\mathrm{EPI}\}$ meets an achievable rate (an exact capacity point). On a
   $10\times14$ grid of $(P,s)$ the optimised one-tap scheme meets it only on Kramer's curve
   $P=2/(1-s^2)^2$, which is already in Kramer (2004) and in codex Claim 1. Order-2 and order-3
   LTI linear schemes leave a strictly positive gap at $(10,1)$, $(100,0.1)$ and $(10^4,0.1)$.
   This route stalled. I did not find a single new exact point.
3. **Fallback: diagnose the obstruction exactly.** I evaluate each inequality in the EPI-bound
   chain on the scheme itself, using the Gaussian-prior message proxy and Kalman filtering. The
   result shows which step a better converse, or a better scheme, has to change.

## Claims

1. **[proved]** *(The genie step is exact for one-tap linear schemes.)* Consider the scheme
   $X_{k,j+1}=a_k(X_{k,j}-g_kY_{k,j})$ with $|a_1|>1$, gains $h_{12}=s$, $h_{21}=t$, and initial
   states $\theta_1\sim\mathcal N(0,\delta^2)$, $\theta_2$ (message proxies). Then for every $n$
   $$I(\theta_1;Y_1^n,Y_2^n\mid\theta_2)=\tfrac12\log_2\!\Big(1+\delta^2(1+t^2)\tfrac{a_1^{2n}-1}{a_1^2-1}\Big)=n\log_2|a_1|+O(1),$$
   and $\operatorname{Var}(X_{1,j}\mid\theta_2,Y_1^{j-1},Y_2^{j-1})\to\sigma^2:=(a_1^2-1)/(1+t^2)$.
   So the genie-aided rate in the converse of `2026-12-12-codex-new-r1-d.md` (receiver 1 given
   $M_2$ and $Y_2^n$) equals the rate $\log_2|a_1|$ that receiver 1 already achieves alone.
2. **[proved]** *(Closed-form leakage.)* For the same scheme, let $F_1=a_1(1-g_1)$ and
   $q=a_1^2g_1^2$. Then $\operatorname{Var}(X_{1,j}\mid\theta_2,Y_2^{j-1})\to\tau^2$, the
   positive root of $t^2\tau^2+(1-F_1^2-qt^2)\tau-q=0$. The per-symbol loss in the step
   $h(Y_{2,j}\mid M_2,Y_2^{j-1})\ge h(Y_{2,j}\mid M_2,Y_1^{j-1},Y_2^{j-1})$ of the EPI bound
   (the leakage $I(Y_{2,j};Y_1^{j-1}\mid M_2,Y_2^{j-1})$) tends to
   $$\Lambda_b=\tfrac12\log_2\frac{1+t^2\tau^2}{1+t^2\sigma^2}.$$
3. **[proved]** *(The ¼-bit barrier is exactly this leakage.)* Use the symmetric blended gain
   $g=P/(1+(1+s)P)$ of `2026-12-12-gemini.md` (a member of the Truong–Yamamoto family) and let
   $s\to0$, $s^2P\to\infty$. Then $s^2a^2\to\infty$, $\tau^2/a^2\to2$ and $\sigma^2/a^2\to1$,
   so $\Lambda_b\to\frac12$ bit.
   **[sketch]** The other slack, the output-colouring term
   $\Lambda_e=\frac12\log_2(V(\rho)/\mathrm{innov}(Y_2))$, tends to $0$. The EPI-bound slack of
   the scheme is $\Lambda_b+\Lambda_e$ (checked numerically to $10^{-14}$, item [C] of the code).
   The limiting per-user gap of $1/4$ is therefore entirely caused by transmitter 1's
   noise-refinement term $-a g Z_{1,j-1}$, which is unpredictable at receiver 2 even given $M_2$.
4. **[heuristic]** *(Higher-order linear schemes do not remove the barrier; floating-point
   numerics, not certified.)* Search over symmetric LTI schemes of order $m$ (sign-flip symmetric,
   rate $\log_2 a$ from one unstable mode, Lyapunov power):

   | $(P,s)$ | 1-tap | $m=2$ | $m=3$ | outer $\max_\rho\min\{U,D,\mathrm{EPI}\}$ |
   |---|---|---|---|---|
   | $(10,1)$ | 1.5061268 | 1.5061389 | – | 1.5109582 |
   | $(100,0.1)$ | 2.9653947 | 2.9931652 | 2.9944822 | 3.0458213 |
   | $(10^4,0.1)$ | 4.8450663 | 4.8526655 | – | 5.0193041 |

   At $(100,0.1)$ the order-2 value exceeds the gemini rational 2-D controller (2.992768)
   slightly, and order 3 is higher again. At $(10^4,0.1)$ order 2 recovers only $0.0076$ of the
   $0.174$ bit/user gap.
5. **[proved]** *(Low-SNR capacity per unit energy.)* Without feedback, the symmetric rate per user
   satisfies $\lim_{P\to0}C_{\rm sym}/(P/2\ln2)\le1$, because $R_1\le I(X_1^n;Y_1^n|X_2^n)$. With
   feedback and $s\ge1$, the decode-and-forward rate gives
   $\lim_{P\to0}R_{\rm DF}/(P/2\ln2)=s(1+s)/2$. So for $s>1$ feedback raises the minimum energy per
   bit by a factor of at least $s(1+s)/2$ (for example 6 at $s=3$, 55 at $s=10$). Every one-tap
   linear scheme has slope exactly 1.
   **[sketch]** The outer bound's low-SNR slope is $(1+s^2)(1-\rho_*^2)$ with
   $\rho_*=s(\sqrt{2+2s^2}-1)/(1+2s^2)$ (the U/EPI crossing). This gives $16/9$ at $s=1$, so the
   true slope at $s=1$ lies in $[1,16/9]$.
6. **[proved]** *(Audit of the earlier attempts; details under Verification.)*
   - (a) Codex Claim 2 (the EPI bound) is correct. I re-derived the rotation, the conditional EPI
     and the two Jensen steps. The codex Claim 1 example $(24,3,1,\tfrac12)$ checks out:
     $K=\begin{psmallmatrix}24&6\\6&3\end{psmallmatrix}$ and $D=64$.
   - (b) Gemini Claim 3(a) is not new. Truong–Yamamoto, arXiv:1807.10881v2 (accepted to IEEE
     T-IT, Sept. 2019), already give the one-tap stationary scheme with a free gain $b$ and
     correlation $\rho\in[0,\rho_0]$. That is Corollary 2, eqs. (84)–(87), whose fixed-point
     equations (99)–(100) are gemini's stationarity conditions. Its Corollaries 4–5 prove optimal
     GDoF $\max(1-\alpha/2,\alpha/2)$. Gemini's blended gain is one point of that family. The
     $1/4$-bit gap theorem (gemini Claim 1) is not in Truong–Yamamoto, who state no constant gap.
   - (c) Gemini's Approach says the blended rate is "exact first-order low-SNR capacity as
     $P\to0$". This is false for $s\in(1,5/4]$, where gemini itself uses the blended scheme: DF
     already has slope $s(1+s)/2>1$, for example 1.406 at $s=5/4$ against 1 (Claim 5). It is
     unproved for $s\le1$, where the outer slope exceeds 1.
   - (d) Gemini Claim 1's complex corollary only covers the case $h_{12}h_{21}\ge0$. It calls the
     reduction to two real channels "immediate", but encoders may couple I/Q through feedback, so
     a vector-EPI argument is needed: that step is a sketch, not a proof. For arbitrary phase,
     gemini's own numerics give a $0.5017>\tfrac12$ bit/s/Hz gap, so the phrase "halving Suh–Tse"
     does not hold for the general complex symmetric channel.
   - (e) I confirmed numerically: gemini Claim 1 (grid sup $0.24945<\tfrac14$), Claim 2(a) (ratio
     $\le0.625$), the Claim 2(c) bracket $[3.0122536,3.0219164]$, the Claim 3(b) fixed point,
     Claim 4(a) $2.9653947$, and Claim 5(a) $6.0916427$. Gemini's exact-certificate script
     runs and passes. I did not re-derive its polynomial encodings line by line.
7. **[conjectural]** *(Low confidence.)* In the weak-interference high-SNR regime
   ($\mathrm{INR}\to\infty$, $\mathrm{INR}/\mathrm{SNR}\to0$), the EPI outer bound is not
   asymptotically tight. The true per-user constant lies strictly between the linear value
   $\tfrac12\log_2(\mathrm{SNR}/\sqrt{2\,\mathrm{INR}})$ and the outer value
   $\tfrac12\log_2(\mathrm{SNR}/\sqrt{\mathrm{INR}})$. The only evidence is Claims 3–4 and the
   DF/leakage trade-off described under Dead ends.

## Details

**1.** Fix the realisation. Given $T_j=(\theta_2,Y_1^{j-1},Y_2^{j-1})$, unrolling user 2's
recursion from $\theta_2$ shows $X_{2,i}$ is $T_j$-measurable for $i\le j$. Unrolling user 1's
gives $X_{1,i}=a_1^{i-1}\theta_1+L_i(Y_1^{i-1})$ with $L_i$ linear. Hence
$Y_{1,i}-sX_{2,i}-L_i=a_1^{i-1}\theta_1+Z_{1,i}$ and $Y_{2,i}-X_{2,i}-tL_i=t a_1^{i-1}\theta_1+Z_{2,i}$.
These are $2(j-1)$ independent Gaussian observations of $\theta_1$, independent of $\theta_2$.
The posterior precision is therefore
$\delta^{-2}+(1+t^2)\sum_{i<j}a_1^{2(i-1)}$, which gives both formulas. The chain rule gives
$I(\theta_1;Y^n|\theta_2)=\frac12\log_2(\text{final precision}\cdot\delta^2)$. Then
$\operatorname{Var}(X_{1,j}|T_j)=a_1^{2(j-1)}/\text{precision}\to(a_1^2-1)/(1+t^2)$. The
per-symbol genie term $\frac12\log_2(1+(1+t^2)\sigma^2)=\log_2|a_1|$. The real decoder achieves
$\log_2|a_1|$ (Kramer 2002; codex Claim 1 achievability; Truong–Yamamoto Thm. 1), so the genie
adds nothing.

**2.** Given $(\theta_2,Y_2^{j-1})$, $X_2$ is known and user 1 evolves as
$X_{1,i+1}=F_1X_{1,i}-a_1g_1sX_{2,i}-a_1g_1Z_{1,i}$. This is a scalar Gauss–Markov state with
known input and process noise variance $q$. It is observed through $Y_{2,i}-X_{2,i}=tX_{1,i}+Z_{2,i}$
with independent unit noise. The one-step prediction variance follows the Riccati map
$\tau\mapsto F_1^2\tau/(1+t^2\tau)+q$. This map is monotone and has a unique positive fixed
point, which is the stated root, so $\tau_j\to\tau^2$. Both conditional laws are Gaussian, so
$h(Y_{2,j}|\theta_2,Y_2^{j-1})-h(Y_{2,j}|T_j)\to\frac12\log_2\frac{1+t^2\tau^2}{1+t^2\sigma^2}$.

**3.** With the blended gain, $1-g=(1+sP)/(1+(1+s)P)\sim s$ and $g\to1$ (here $sP\to\infty$
because $s\sqrt P\to\infty$ and $P\to\infty$). Gemini's closed form gives
$a^2=X_{\rm blend}\sim\sqrt P/(\sqrt2 s)$, so $s^2a^2\sim\sqrt{\mathrm{INR}/2}\to\infty$. The
coefficients satisfy $F_1^2+qs^2=2a^2s^2(1+o(1))$ and $q=a^2(1+o(1))$. Then
$\tau^2=\big[(F_1^2+qs^2-1)+\sqrt{(F_1^2+qs^2-1)^2+4s^2q}\big]/(2s^2)=2a^2(1+o(1))$, and
$\sigma^2=(a^2-1)/(1+s^2)=a^2(1+o(1))$. So $\Lambda_b\to\frac12\log_22$.

For the sketch part: as $s\to0$, $V(\rho)/V_{\max}\to1$ and
$f_s(R)=R-\tfrac12\log_2((1+s^2)/s^2)+o(1)$. The per-user gap to $R_{\rm out}^{\rm simple}$ is
therefore $\frac12(\Lambda_b+\Lambda_e)+o(1)$. Gemini's limit $\to\frac14$ (my grid: $0.2494$)
then forces $\Lambda_e\to0$. Numerically, $\Lambda_e=0.00025$ at $(10^{14},10^{-4})$.

The mechanism: the refinement $-agZ_{1,j-1}$ in $X_{1,j}$ has variance $\approx a^2$, comparable
to the message uncertainty $\sigma^2\approx a^2$. Transmitter 2, and receiver 2 even when given
$M_2$, has not yet seen it, which doubles the uncertainty about $X_{1,j}$ at receiver 2.

**5.** No feedback: $I(X_1^n;Y_1^n|X_2^n)\le\frac n2\log_2(1+P)$, and treating interference as
noise achieves slope 1. DF:
$R_{\rm DF}=\frac12\log_2\big(1+\frac{s(1+s)}2P+O(P^2)\big)$ follows from
$\sqrt{1+s^2P}=1+s^2P/2+O(P^2)$. Any one-tap scheme has $a^2\le P/\operatorname{Var}(X_1|Y_1)
\le1+P(1+s^2+2s\rho)/(1+s^2P(1-\rho^2))=1+O(P)$. Numerically its slope is $1.000$ (item [D]).
The analytic slope-1 statement for every one-tap gain is a [sketch]; only the DF and no-feedback
parts are fully proved.

## Verification

- `code/claude_opus_slack_audit.py` (numpy/scipy; runs in about 2 s without `--lti`) reproduces
  everything above: [A] bounds; [B] gemini audit numbers; [C] slack anatomy, with consistency
  checks; [D] low-SNR slopes. The [C] checks are $I(\theta_2;Y_2)$-rate minus $R$ at
  $|\cdot|\le4\cdot10^{-14}$, $\Lambda_b+\Lambda_e$ = EPI slack to every printed digit, and
  Claim 1 against a direct posterior recursion: $3.5341189386$ both ways at $(10,1)$, $j=60$.
- Claim 4's $m=3$ value: `python3 code/claude_opus_lti_sym.py 100 0.1 3 3` (about 6 min). The
  $m=2$ values come from the same script with `m=2` (about 4–5 min each). These are local
  optimisations, not certified: the power comes from floating-point Lyapunov solves, and the
  rates are lower bounds on the LTI optimum only.
- Gemini's Python certificate block was re-run unchanged and prints `ALL EXACT CERTIFICATES PASSED.`
- No Lean. There is no frozen statement for this problem (`lean_status: pending`). No
  independent human review.

## Dead ends

1. **Exact points from the $\rho$-optimised bound.** The one-tap scheme meets
   $\max_\rho\min\{U,D,\mathrm{EPI}\}$ only on Kramer's curve (item [A2] of the code: the
   $10\times14$ grid shows zero gap only near $P=2/(1-s^2)^2$). By Claims 1–2, exactness for a
   one-tap scheme needs $\Lambda_b=\Lambda_e=0$, i.e. $\tau^2=\sigma^2$. Numerically this
   happens only at Kramer's points (e.g. $\tau^2/a^2=\sigma^2/a^2=0.6154$ at $(3.5556,0.5)$).
   A proof that it happens nowhere else is open [heuristic].
2. **Order-2/3 LTI linear schemes** (Claim 4): small finite-SNR gains, no visible asymptotic gain.
   This agrees with gemini Dead end 4.
3. **DF to kill the leakage.** In decode-and-forward, $X_{1,j}$ depends on $Y_1^{j-1}$ only
   through decoded messages of user 2. These are known given $M_2$, so $\Lambda_b\approx0$, but
   the genie step then loses heavily: the genie-aided rate is about
   $\tfrac12\log(1+(1+s^2)P)$, against the DF rate of about $\tfrac12\log(1+s^2P_c)$. A tight
   converse would have to capture a trade-off between genie slack and leakage
   $I(Y_2;Y_1^{-}\mid M_2,Y_2^{-})$. I could not find a single-letter inequality that does this.
4. **Low-SNR slope at $s=1$.** Both receivers see $X_1+X_2$, so relaying through the other
   transmitter offers no SNR advantage. Coherent DF gives slope exactly 1. I could not lower the
   outer slope $16/9$; the $U$ bound's genie gives receiver 1 the output $Y_2$, and that is what
   inflates it.
5. Web access ended mid-session (tool usage limit), so I could not re-verify Tandon–Ulukus,
   Sahai et al. or post-2020 papers directly. See the novelty check.

## Novelty check

- Read: Truong–Yamamoto arXiv:1807.10881 **v2** (abstract page and full PDF text; §IV–V,
  Corollaries 1–5) and the abstract of arXiv:1501.03569 v5 (ISIT 2015). Both attempts in this
  folder. Codex's cited Kramer 2004 / Suh–Tse 2011 page references were not re-opened this
  session.
- Truong–Yamamoto contain neither the genie-tightness identity (Claim 1) nor the leakage
  decomposition (Claims 2–3); they work with rates and posterior matching, not with converse
  slack. I know of no paper that evaluates the slack of a converse on Kramer-type schemes, but
  my search was limited (two arXiv pages before the web tool stopped working). Treat Claims 1–3
  as "believed new, unconfirmed".
- Claim 5's DF slope is a direct Taylor expansion of the Suh–Tse DF rate. The
  minimum-energy-per-bit reading may well be folklore. No priority claimed.
- Paper-worthiness: not on its own. Claims 1–3 explain an obstruction; they are not a capacity
  result. Together with a converse that penalises the leakage, they could become the core of
  a note.

## References

- Prior attempts: `attempts/gaussian-ic-feedback-capacity/2026-12-12-codex-new-r1-d.md` (EPI bound,
  Claim 2, used throughout; Claim 1 example re-checked), `attempts/gaussian-ic-feedback-capacity/2026-12-12-gemini.md`
  (audited in Claim 6).
- L. V. Truong and H. Yamamoto, "On the capacity of symmetric M-user Gaussian interference
  channels with feedback," arXiv:1807.10881v2, 2019 (accepted to IEEE Trans. Inf. Theory) — read.
- L. V. Truong and H. Yamamoto, "On the capacity of symmetric Gaussian interference channels with
  feedback," Proc. IEEE ISIT 2015, arXiv:1501.03569v5 — abstract read.
- G. Kramer, "Feedback strategies for white Gaussian interference networks," IEEE Trans. Inf.
  Theory 48(6), 2002, and Correction, 50(6), 2004 — as cited by codex; not re-read.
- C. Suh and D. N. C. Tse, "Feedback capacity of the Gaussian interference channel to within 2
  bits," IEEE Trans. Inf. Theory 57(5), 2011 — DF rate form via gemini Step 1.3; not re-read.
