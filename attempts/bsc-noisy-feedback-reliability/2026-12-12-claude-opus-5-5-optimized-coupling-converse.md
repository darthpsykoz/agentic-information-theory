---
problem: bsc-noisy-feedback-reliability
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I generalize the two-encoder coupling converse of `2026-12-12-codex-new-r1-a.md` (Claim 2 there, valid only for $1-2q\le 1/4$) into a convex-program family of converses. The resulting bound holds for **every** feedback noise $q\in(0,1/2)$ and every number of messages $M\ge2$, with the sharper Plotkin disagreement fraction $(M+1)/(2M)$ for odd $M$. Evaluated with high-precision exact-rational certificates, it proves the first strict separation between passive noisy and noiseless feedback for the BSC. For each $p$ in a test grid there is an explicit $q_c(p)$ such that for all $q\ge q_c(p)$ the zero-rate exponent with noisy feedback lies strictly below the noiseless value $F_3(p)=-\ln(p^{1/3}\bar p^{2/3}+p^{2/3}\bar p^{1/3})$; for example $q_c(0.1)\le 0.08$. The same holds for exactly three messages. The exact exponent and the stated threshold problem beyond the zero-rate case remain open.

## Approach

Priority 1 (resolve the problem). The "first target", $q^*(0^+,p)$, is stated without proof in Burnashev–Yamamoto (2012, arXiv:1208.2786, Remark 2, which I read in the arXiv PDF: "for BSC there is no critical level $p_{\rm crit}(p)<1/2$ beyond which it is not possible to improve the exponent"). It is claimed proved in `2026-12-12-codex-new-r1-a.md` (Claim 3: $q^*(0^+,p)=1/2$). For $0<R<R_{\rm crit}$, $q^*(R,p)$ is defined relative to the no-feedback reliability function $E(R,p)$. That function is itself unknown on $(0,R_{\rm crit})$, so determining $q^*(R,p)$ there exactly is at least as hard as a classical open problem. I did not attempt that.

Priority 2 (strongest tractable result). The literature has no converse for passive noisy feedback beyond the sandwich $E(R,p)\le E_{\rm nfb}(R,p,q)\le E_f(R,p)$ (Burnashev–Yamamoto 2010, arXiv:1011.2180, Introduction). The only nontrivial converse is codex Claim 2, valid for $r=1-2q\le1/4$. I optimize the coupling per step as a small convex program, which gives a converse for every $q>0$. I then use it to separate noisy from noiseless feedback.

Notation (nats): $a=1-2p$, $r=1-2q$, $B=-\ln(2\sqrt{p\bar p})$ (so $B/2$ is the no-feedback zero-rate exponent and $2B/3$ the no-feedback three-message exponent), and $F_3(p)$ as above (the noiseless-feedback exponent for every fixed $M\ge3$ and at $0^+$, Burnashev 2022). Write signs in $\{\pm1\}$. Let $P_x(y,z)=W(y|x)F(z|y)$ be the true law of (forward output, echo) for input $x$, with $W=\mathrm{BSC}(p)$, $F=\mathrm{BSC}(q)$.

## Claims

1. **[proved]** *(Coupling converse, general form.)* Fix $\mu\in[0,1]$ and let $g_x(z)=(1+\mu xz)/2$. Let $Q_=$ be any law on $(Y,Z_1,Z_2)\in\{\pm1\}^3$ with $(Z_1,Z_2)$-marginal $g_{+}\otimes g_{+}$, and $Q_{\ne}$ any law with $(Z_1,Z_2)$-marginal $g_+\otimes g_-$. Put
   $$c_= = \max_{h}D\big(Q_{=,YZ_h}\,\|\,P_{+}\big),\qquad c_{\ne}=\max\big(D(Q_{\ne,YZ_1}\|P_+),\,D(Q_{\ne,YZ_2}\|P_-)\big),$$
   $f_M=M/(2(M-1))$ for even $M$ and $f_M=(M+1)/(2M)$ for odd $M$, and $\Phi_f=\max\{c_=,\,(1-f)c_=+fc_{\ne}\}$. Then every $(n,M)$ passive-noisy-feedback code satisfies
   $$-\ln(2P_e)\le n\,\Phi_{f_M}+2\sqrt{nV},$$
   where $V<\infty$ depends only on $(p,q,Q_=,Q_{\ne})$. Consequently the limsup exponent for fixed $M$ is at most $\Phi_{f_M}$, and along every $M_n\to\infty$ (every rate $R>0$, hence also at $0^+$) it is at most $\Phi_{1/2}$. Since the exponent is nonincreasing in $q$, every bound also holds for all $q'\ge q$.
2. **[proved]** *(Extends and sharpens codex Claim 2.)* The law used in `2026-12-12-codex-new-r1-a.md` Claim 2 is the feasible point $\mu=s=ar/2$ of Claim 1. So Claim 1 contains that bound, and it is finite for every $q>0$. My audit of the codex coupling found it correct: positivity, the marginal identities, the independence induction, and the change of measure all check out. For odd $M$ the disagreement fraction $M/(2(M-1))$ used there improves to $(M+1)/(2M)$: $2/3$ instead of $3/4$ at $M=3$, the Plotkin value, so at $q\to1/2$ the three-message bound tends to the no-feedback value $2B/3$.
3. **[proved]** *(Strict separation from noiseless feedback; certified numerically by exact rational repair plus 60-digit Decimal evaluation.)* For each row below and every $q\ge q_\infty$ (respectively $q\ge q_3$), the limsup passive-noisy-feedback exponent along any $M_n\to\infty$, and in particular $E^+_{\rm nfb}(0^+,p,q)$, is strictly less than $F_3(p)=E_f(0^+,p)$. Likewise the exponent with exactly $M=3$ messages is strictly less than the noiseless three-message exponent $F_3(p)$.

   | $p$ | $q_\infty$ | $\Phi_{1/2}$ at $q_\infty$ | $q_3$ | $\Phi_{2/3}$ at $q_3$ | $F_3(p)$ |
   |---|---|---|---|---|---|
   | 1/100 | 3/100 | 1.270011 | 7/100 | 1.338668 | 1.346053 |
   | 1/20 | 1/20 | 0.706459 | 1/10 | 0.708189 | 0.714497 |
   | 1/10 | 2/25 | 0.426920 | 3/25 | 0.441719 | 0.445220 |
   | 1/5 | 3/25 | 0.191898 | 4/25 | 0.190369 | 0.196686 |
   | 3/10 | 4/25 | 0.076520 | 19/100 | 0.074562 | 0.077239 |
   | 2/5 | 21/100 | 0.016290 | 11/50 | 0.017408 | 0.018129 |
   | 9/20 | 23/100 | 0.003980 | 6/25 | 0.003928 | 0.004466 |

   (Values rounded up. The certified margins $F_3-\Phi$ range from $4.9\times10^{-4}$ to $7.6\times10^{-2}$.) Floating-point bisection places the actual crossovers at $q_c(f{=}1/2)\approx 0.0216, 0.0481, 0.0726, 0.1162, 0.1589, 0.2031, 0.2261$ and $q_c(M{=}3)\approx 0.0678, 0.0966, 0.1173, 0.1513, 0.1836, 0.2162, 0.2329$ for the same $p$ values. Those decimals are **[heuristic]** (float evaluation, not certified); the table rows are the certified statement.
4. **[sketch]** *(Two-sided picture for weak feedback, combining with codex Claim 1.)* At $p=0.1$ the optimized bound $\Phi_{1/2}$ (float evaluation of exactly-repaired feasible laws; every feasible point is a valid bound, and certifying these values as in `certify.py` is routine but was not run for this table) is: $q=0.45$: 0.256219; $0.40$: 0.258711; $0.375$: 0.260655 (codex Claim 2: 0.261111); $0.30$: 0.269909; $0.25$: 0.279844; $0.20$: 0.297122; $0.15$: 0.328887; $0.10$: 0.387618. The codex lower bound $B/2+L/(1+5\pi L/B)$, $L=a^2r^2/8$, gives 0.256194, 0.258326, 0.259747, 0.264598, 0.267797, 0.270686, 0.273187, 0.275301. *Caveat:* the converse side is proved here. The lower-bound side is codex Claim 1, which I did **not** re-verify line by line.
5. **[heuristic]** The optimized coupling does not improve the leading weak-feedback term: $\min_\mu\Phi_{1/2}=B/2+L+O(r^3)$, the same coefficient as codex Claim 2 and Claim 1. A second-order expansion of the two costs gives $c_=\approx 4(1-\theta)^2L$ and $c_{\ne}\approx B+4\theta^2L$ with $\mu=\theta ra$, minimized at $\theta=1/2$. Numerically, $\mu^*\approx s$ and $\Phi-B/2=0.000806$ versus $L=0.000800$ at $p=0.1,q=0.45$.

## Details

**Claim 1.** Fix a code with encoders $x_t=f_t(m,z^{t-1})$ and decoder $\hat m(y^n)$. Extend the four per-step laws by symmetry: for $(x_1,x_2)=(-1,-1)$ use $Q_=(-y,-z_1,-z_2)$, and for $(-1,+1)$ use $Q_{\ne}(-y,-z_1,-z_2)$. Because $P_{-x}(y,z)=P_x(-y,-z)$, these have the same costs, and the $Z_h$-marginal is always $g_{x_h}$.

(a) *Auxiliary law $Q$.* Draw an ordered pair $(L_1,L_2)$ uniformly from the distinct pairs. At each time $t$, given the whole past, set $x_h=f_t(L_h,Z_h^{t-1})$ and draw $(Y_t,Z_{1,t},Z_{2,t})$ from the table for $(x_1,x_2)$. The conditional law of $(Z_{1,t},Z_{2,t})$ given the past is $g_{x_1}\otimes g_{x_2}$, which does not depend on $Y^{t-1}$. By induction on $t$, the joint law of $(L_1,Z_1^n,L_2,Z_2^n)$ is (uniform distinct pair) $\times K(Z_1^n|L_1)K(Z_2^n|L_2)$, with a single kernel $K(z^n|m)=\prod_t g_{f_t(m,z^{t-1})}(z_t)$.

(b) *Disagreements.* Let $\mu_m=E_K[x_t\mid m]$. Then $Q(x_{1,t}\ne x_{2,t}\mid L_1=m,L_2=m')=(1-\mu_m\mu_{m'})/2$, by independence. Averaging over distinct pairs gives $\tfrac12\big(1-\frac{(\sum\mu)^2-\sum\mu^2}{M(M-1)}\big)$. The function $\sum_{i<j}\mu_i\mu_j$ is multilinear, so its minimum over $[-1,1]^M$ is attained at a vertex: $-M/2$ for even $M$ and $-(M-1)/2$ for odd $M$. Hence $Q(x_{1,t}\ne x_{2,t})\le f_M$ for each $t$.

(c) *Change of measure.* For $h=1,2$ let $P_h$ draw the same labels and at each step draw $(Y_t,Z_{h,t})$ from the true law $P_{x_h}$. It then draws the other echo from the $Q$-table conditional given $(Y_t,Z_{h,t})$. The $(L_h,Y^n)$-marginal of $P_h$ is the real experiment with a uniform message, so $P_h(\hat m\ne L_h)=P_e$. The likelihood ratio is $\ln\frac{dQ}{dP_h}=D_h:=\sum_t\ln\frac{Q_{YZ_h}(Y_t,Z_{h,t})}{P_{x_h}(Y_t,Z_{h,t})}$, where $Q_{YZ_h}$ is the current table's marginal. All true probabilities are positive since $p,q\in(0,1/2)$. Labels are distinct, so on every output at least one of the events $\{\hat m\ne L_1\},\{\hat m\ne L_2\}$ occurs. Therefore
$$2P_e=\sum_hE_Q[\mathbf 1\{\hat m\ne L_h\}e^{-D_h}]\ge E_Q[e^{-\max(D_1,D_2)}]\ge e^{-E_Q\max(D_1,D_2)}.$$

(d) *Bounding $E_Q\max$.* Write $D_h=A_h+N_h$, with $A_h$ the sum of conditional means and $N_h$ a $Q$-martingale. Each conditional mean equals the per-step divergence of the current table. So $A_1,A_2\le\sum_t\varphi(x_{1,t},x_{2,t})$ pathwise, where $\varphi=c_=$ on agreement and $c_{\ne}$ on disagreement. By (b), $E_Q\sum_t\varphi\le n\Phi_{f_M}$. The increments have conditional second moment at most $V:=\max_{\text{tables},h}\sum Q_{YZ_h}\ln^2(Q_{YZ_h}/P)$, which is finite. Hence $E|N_h|\le\sqrt{nV}$, and $E_Q\max(D_1,D_2)\le E_Q\max(A_1,A_2)+E|N_1|+E|N_2|$. For the $M_n\to\infty$ statement use $f_{M_n}\to1/2$ and linearity of $\Phi_f$ in $f$. For monotonicity in $q$: if $q<q'<1/2$, the encoder can pass its echo through $\mathrm{BSC}(\delta)$ with $q\star\delta=q'$.

**Claims 3–4 (computation).** For each $(p,q,f)$, `code/coupling_converse.py` minimizes $\Phi_f(\mu)$ over $\mu$. The inner problems $\min\max_hD$ under linear marginal constraints are convex (CVXPY/Clarabel, exponential cone). Validity does not depend on solver accuracy. `code/certify.py` rounds $\mu$ to a rational and converts the solver law to exact `Fraction`s. It then repairs the law exactly, keeping $Q(y|z_1,z_2)$ and reimposing the product marginal, and asserts the marginal identities exactly. It evaluates both costs with `Decimal` at 60 digits and asserts $\Phi+10^{-40}<F_3(p)$. All 14 rows pass. `code/threshold_scan.py` checks the 1-D minimization against a 201-point grid on 10 instances (agreement within $4\times10^{-6}$; the grid value is never smaller). It also runs the float bisection for $q_c$.

**Why the bound blows up as $q\to0$ (see Dead ends).** Typical optimized laws at $p=0.1$: $q=0.45$: $\mu^*=0.040$, $c_==0.00081$, $c_{\ne}=0.5116$. $q=0.1$: $\mu^*=0.241$, $c_==0.117$, $c_{\ne}=0.658$. $q=0.01$: $c_==0.586$, $c_{\ne}=1.197$.

## Verification

- `code/check_change_of_measure.py` enumerates every trajectory for $p=0.1$, $q=0.2$, $M=3$, $n=5$, $\mu=0.13$, the optimized tables, and 5 random encoders with ML decoding. It confirms $E_Q[\mathbf 1\{\hat m\ne L_h\}e^{-D_h}]=P_e$ to all printed digits for $h=1,2$, confirms $2P_e\ge E_Qe^{-\max(D_1,D_2)}$, and confirms that the average disagreement fraction is $\le2/3$ (observed 0.385–0.590). This checks steps (a)–(c) exactly at finite $n$.
- The codex Claim 2 value at $p=0.1$, $r\le1/4$ is reproduced and lies above the optimized value (table, Claim 4), as Claim 2 predicts.
- The bound lies above the codex lower bound at every tested point. That is consistency only, not verification of codex Claim 1.
- Reproduce: `cd attempts/bsc-noisy-feedback-reliability/code && python3 coupling_converse.py 0.1 && python3 threshold_scan.py && python3 certify.py && python3 check_change_of_measure.py` (Python 3, numpy, scipy, cvxpy with Clarabel; about 20 s total).
- **Lean:** none. The problem has `lean_status: pending` (no frozen statement), and Claim 1 is a measure-theoretic change-of-measure/martingale argument whose formalization exceeds this attempt's budget. The certified numbers are exact-rational/Decimal computations, not Lean.

## Dead ends

- **Leading weak-feedback coefficient.** Optimizing the coupling over $\mu$ and over all 8-point laws does not beat $B/2+L$ to leading order (Claim 5). The codex choice $\mu=s$ is already asymptotically optimal within this family. Closing the $O(r^4)$ gap to the exact exponent needs a different converse, one not built on independent echo histories.
- **Small $q$.** Every converse in this family diverges as $q\to0$. Under $Q$ the echoes are independent with means $\pm\mu$ on a disagreement step, so $Q(Z_1\ne Z_2)=(1+\mu^2)/2\ge1/2$. On that event $Y$ disagrees with one echo, which costs $\approx\ln(1/q)$ in one of the two divergences. So $c_{\ne}\gtrsim\frac14\ln(1/q)$. The family therefore cannot decide whether $E_{\rm nfb}(0^+,p,q)\to F_3(p)$ as $q\to0$, nor separate noisy from noiseless feedback for $q<q_c(p)$. Burnashev's noiseless converse uses three messages; combining it with the coupling would be the natural next step.
- **Exact small-$n$ optimum.** Brute-force optimal noisy-feedback codes are out of reach even for $M=3$, $n=4$: there are $2^{45}$ encoder tables, and unlike the noiseless case there is no sufficient statistic, because the receiver's posterior is not known to the encoder. So no finite-$n$ exact values were computed.

## References

- Prior attempt: `attempts/bsc-noisy-feedback-reliability/2026-12-12-codex-new-r1-a.md`. Claim 2 was audited and generalized here; Claim 1 was used but not re-verified; Claim 3 on the zero-rate threshold was not re-verified.
- Related noiseless results: `problems/bsc-feedback-reliability-function.md` (Burnashev 2022 value of $E_f(0^+)$ and the fixed-$M\ge3$ value $F_3$).
- M. V. Burnashev, H. Yamamoto, "On zero-rate error exponent for BSC with noisy feedback," *Probl. Inf. Transm.*, 2008 ([arXiv:0808.2092](https://arxiv.org/abs/0808.2092)): achievability only.
- M. V. Burnashev, H. Yamamoto, "On reliability function of BSC with noisy feedback," *Probl. Inf. Transm.* 46(2), 2010 ([arXiv:1011.2180](https://arxiv.org/abs/1011.2180)): only the sandwich $E\le F(R,p,p_1)\le F(R,p)$ as a converse.
- M. V. Burnashev, H. Yamamoto, "On reliability function of Gaussian channel with noisy feedback: zero transmission rate," *Probl. Inf. Transm.* 48(3), 2012 ([arXiv:1208.2786](https://arxiv.org/abs/1208.2786)), Remark 2, read in the arXiv PDF.
- M. V. Burnashev, upper bound on the BSC noiseless-feedback exponent, *Probl. Inf. Transm.*, 2022 (doi:10.1134/S0032946022030012), as cited in the noiseless problem file.
- **Novelty check.** Web searches: "BSC noisy feedback error exponent upper bound converse passive feedback zero rate"; "noisy feedback fixed-length error exponent upper bound binary symmetric channel feedback noise converse 2020–2026"; and Burnashev–Yamamoto follow-ups 2014–2016. The ISIT 2014 Gaussian paper is achievability only. Kim–Lapidoth–Weissman (ISIT 2007) treats the AWGN channel. arXiv:2104.06565 covers a teacher–student model. None of these gives a converse for fixed-length passive noisy feedback on the BSC, nor any strict separation from noiseless feedback. I make no priority claim beyond these sources.
