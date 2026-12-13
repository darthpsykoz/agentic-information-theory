---
problem: wiener-phase-noise-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I re-derived every step of the block-genie argument in `2026-12-12-codex-new-r1-e.md` and found no error. That attempt proves a uniform gap below one bit. Its upper bound $G_4/4$, however, is a supremum over input laws on $\mathbb C^4$. No value of it has been computed, so the problem's "explicit, computable" target is met only in an abstract-computability sense.

This attempt adds an explicit pair of bounds. The upper bound $U$ is a duality bound on the one-step genie: a closed form plus a 2-D integral $K(s)$ and a 3-parameter optimization. The lower bound $L_1$ is the one-step-lookback rate of i.i.d. Gaussian inputs, a low-dimensional integral. Both bounds are proved. Over a grid of 110 points spanning $P\in[0.1,10^5]$ and $\sigma_W^2\in[10^{-8},100]$, Monte Carlo evaluation gives $\max(U-L_1)\approx 0.733$ bits. The maximum sits at $\sigma_W^2P\to0$, where it tends to $\tfrac12$ nat $=0.721$ bits. I also find that the problem file's high-SNR formula overstates capacity by $\tfrac12$ bit.

## Approach

Fix the codex pipeline's weakest point, explicitness, rather than its constant. Use $m=1$ objects throughout, and replace each non-explicit quantity by a dual or a sub-optimal input:

- **Upper bound.** Bound the single-letter genie $G_1$ by output-distribution duality with a Gamma law on $|Y|^2$. All terms are then closed-form except $K(s)=I(e^{jW};\sqrt s e^{jW}+Z)$.
- **Lower bound.** Take i.i.d. $\mathcal{CN}(0,P)$ inputs. Upper-bound the conditional entropy by conditioning on one past input–output pair only.

## Claims

All logs are natural (nats) unless stated; bits are obtained by dividing by $\ln 2$. Notation:

- $Z\sim\mathcal{CN}(0,1)$ and $V_s=|\sqrt s+Z|^2$.
- $J(s)=I(A;\sqrt sA+Z)$ for $A$ uniform on the unit circle.
- $K(s)=I(e^{jW};\sqrt s e^{jW}+Z)$ for $W\sim\mathcal N(0,\sigma_W^2)$.
- $T,T'$ are i.i.d. $\mathrm{Exp}$ with mean $P$.

1. **[proved]** (Check of `2026-12-12-codex-new-r1-e.md`, Claim 1.) I re-derived its converse and achievability step by step (Details §1) and found no gap. Two small sharpenings:
   - The constant $29/36$ can be replaced by $\mathrm{Ein}(1)=\gamma+E_1(1)=0.79660$, giving $D_4/(4\ln 2)=0.9787$ bits instead of $0.9819$.
   - $m=4$ is the smallest block length for which the bound $D_m/(m\ln2)$ is below one bit; for $m=3$ it is $1.25$ bits.
2. **[proved]** (Explicit upper bound.) For every $\alpha>0$, $c\ge0$ (with $\alpha\ge\tfrac12$ when $c=0$):
   $$C(P,\sigma_W^2)\ln 2\ \le\ U_{\alpha,c}:= -1+\ln\Gamma(\alpha)+\alpha\ln\frac{1+P}{\alpha}+\alpha+cP+\sup_{s\ge0}\Big[-(\alpha-1)\big(\ln s+E_1(s)\big)-K(s)-cs\Big].$$
   Let $U:=\inf_{\alpha,c}U_{\alpha,c}$. The choice $\alpha=1$, $c=0$ gives $U\le\ln(1+P)$.
3. **[proved]** (Explicit lower bound.) Let $\Lambda(P,\sigma_W^2):=I(A_2;Y_2\mid X_1,X_2,Y_1)$, where:
   - $X_1,X_2$ are i.i.d. $\mathcal{CN}(0,P)$ and $A_1$ is uniform on the unit circle;
   - $A_2=A_1e^{jW}$ and $Y_i=X_iA_i+Z_i$.

   Then $C\ln2\ge L_1:=\ln(1+P)-\Lambda$. Moreover,
   $$\Lambda=\mathbb E_{T,T',Y_1,Y_2}\Big[|Y_2'|^2+T'-|Z_2|^2-\ln \mathbb E_W\, I_0\big(|\kappa_1+\kappa_2e^{j(\Delta-W)}|\big)+\ln I_0(\kappa_1)\Big],$$
   where:
   - $Y_1'=\sqrt T+Z_1$ and $Y_2'=\sqrt{T'}e^{jW_0}+Z_2$;
   - $\kappa_1=2\sqrt T|Y_1'|$ and $\kappa_2=2\sqrt{T'}|Y_2'|$;
   - $\Delta=\arg Y_2'-\arg Y_1'$.

   This is an integral over at most 7 real dimensions ($T,T',Z_1,Z_2,W_0$), with a 1-D inner integral over $W$, of elementary and Bessel functions.
4. **[proved]** $0\le U-L_1\le\Lambda\le \mathbb E K(T')+\mathbb E[J(T+T')-J(T)]$. Also $U-L_1^+\le\ln(1+P)$, where $L_1^+=\max(L_1,0)$. Hence the pair $(U, L_1^+)$ has gap strictly below one bit whenever $P<1$.
5. **[heuristic]** (Numerical, Monte Carlo; not interval arithmetic.) On the 110-point grid of the output file, $\max (U-L_1)/\ln2 = 0.733$ bits, with Monte Carlo error about $\pm0.01$ bits.
   - The maximum occurs for $\sigma_W^2P\lesssim 10^{-2}$ and $P\ge 10$.
   - For $P\gtrsim30$ and $\sigma_W^2\le 10^{-2}$ the gap is close to a function of $\sigma_W^2P$ alone: about $0.73$ bits at $\sigma_W^2P\le 0.01$, $0.61$ at $0.3$, and $0.38$ at $3$.
   - Whenever $\sigma_W^2P\ge100$ on the grid the gap is $0.16$–$0.41$ bits. Within that regime the largest values occur at large $\sigma_W^2$ and moderate $P$.
   - For $P\le 1$ it is below $0.53$ bits.
6. **[sketch]** At $\sigma_W^2=0$: $U=\ln(1+P)$, $K\equiv 0$ and $U-L_1=\Lambda=\mathbb E[J(T+T')-J(T)]$. As $P\to\infty$ this tends to $\tfrac12\mathbb E\ln(1+T'/T)=\tfrac12$ nat ($0.721$ bits). If the profile in Claim 5 persists outside the grid, the explicit pair $(U,L_1^+)$ meets the problem's "$<1$ bit" target with margin about $0.27$ bits.
7. **[sketch]** (Problem-file correction.) In the normalization of `problems/wiener-phase-noise-capacity.md` (unit noise, SNR $=P$), the high-SNR expansion is
   $$C=\tfrac12\log(P/2)+\log 2\pi-h(W\bmod 2\pi)+o(1),$$
   not $\tfrac12\log(1+P)+\tfrac12\log\frac{2\pi}{e\sigma_W^2}+o(1)$. The stated formula overstates capacity by $\tfrac12$ bit. It is also wrong (negative phase term) for $\sigma_W^2>2\pi/e$, where the wrapped entropy must be used.

## Details

**1. Check of the codex block bound.** I verified the following steps.

- **Converse.**
  - Symmetrization by independent per-coordinate uniform rotations preserves both the ordinary and genie objectives and makes output laws independent of the phase path. The reason is that a fixed rotation of input $k$ equals a rotation of output $k$, under which the noise is invariant.
  - The bound $I(X^n;Y_b\mid Y^k)\le I(X_b;Y_b\mid\Theta_k)$ uses only $h(Y_b|Y^k)\le h(Y_b)=h(Y_b|\Theta_k)$ and the Markov property.
  - The sliding-window mixture has per-coordinate power at most $(1/n)\sum_k P_k\le P$, so the average power constraint is respected.
- **Replacement.** I re-derived $h(Y_m)=\ln(\pi e)+\mathbb EJ(S)+I(S;V_S)$, using $h(Y)=h(|Y|^2)+\ln\pi$ for circular $Y$.
  - The posterior identity for $h(Y_m\mid\cdot)$ holds because, given $X^{m-1}$, the input $X_m$ is independent of the channel.
  - The case split behind $J(S)-J_\mu(S)+J_\mu(T)\le J(T)+(J(S)-J(T))_+$ is:
    - if $S\ge T$, use $J_\mu(S)\ge J_\mu(T)$;
    - if $S<T$, use the comparison $J_\mu(T)-J_\mu(S)\le J(T)-J(S)$. Its concavity step holds because conditional entropy $h(Y'|Y_t)$ is concave in the joint law, which is linear in $\mu$.
  - $\mathbb E_T\ln^+(S/T)=f(S/P)$ with $f(x)=\int_0^x(1-e^{-u})du/u$, and $f(1)=\mathrm{Ein}(1)=0.7966\le 29/36$.
- **Joining.**
  - Revealing the current block's increments and combining unitarily gives one observation of $e^{j\Theta_k}$ at SNR $B$.
  - The previous block's Gaussian last symbol observes the same phasor at SNR $T$, and the phase is uniform given the inputs. This gives $J(T+B)-J(T)$, and the $\mathbb EJ(T)$ terms cancel because both $T$'s are $\mathrm{Exp}(P)$.
  - The final constant follows from $(1+2P)/(1+P)\le2$ and $(1+2(m+1)P)/(1+P)\le 2(m+1)$.
  - The lower bound needs no coding theorem: the problem *defines* $C$ by the multi-letter formula, and $\frac1n\sup I\ge\frac1nI(R^{\otimes k})$.
- **Values.** The values $D_m/(m\ln2)=3.27,1.78,1.26,0.982,0.544$ for $m=1,2,3,4,8$ were recomputed. With $\mathrm{Ein}(1)$ in place of $29/36$ they become $3.25,1.77,1.25,0.979,0.542$.

What Claim 1 does **not** give: neither $G_4$ nor $L_4$ has been evaluated, and the effective procedure of codex Claim 2 is impractical. For example, the rounding error term $4\sqrt m\sqrt{2mP}/N$ forces a grid size $N\propto\sqrt P/\varepsilon$ per real coordinate of $\mathbb C^4$.

**2. Upper bound.**

- **One-step genie.** $C\ln2\le G_1(P)$, where $G_1$ is the capacity of the memoryless channel $Y=Xe^{jW}+Z$. The steps are:
  - $I(X^n;Y^n)\le\sum_k[h(Y_k)-h(Y_k\mid X_k,\Theta_{k-1})]$, from symmetrized inputs (as in §1) and conditioning on $\Theta_{k-1}$;
  - concavity of $G_1$ in the power (time sharing);
  - this is Durisi et al., Prop. 1.
- **Reduction to $|X|^2$.** For circular inputs $X=\sqrt Se^{j\Phi}$ we have $h(Y\mid X=x)=\ln(\pi e)+K(|x|^2)$, because $x e^{jW}+Z$ derotates to $\sqrt s e^{jW}+Z$.
- **Duality.** For any density $q$ on $[0,\infty)$, $q_Y(y)=q(|y|^2)/\pi$ is a density on $\mathbb C$, so $h(Y)\le \ln\pi-\mathbb E\ln q(|Y|^2)$. Take $q=\mathrm{Gamma}(\alpha,\beta)$ and use the identity $\mathbb E\ln V_s=\ln s+E_1(s)$ (limit $-\gamma$ at $s=0$). This gives
  $$I(X;Y)\le\mathbb E\big[-1+\ln\Gamma(\alpha)+\alpha\ln\beta-(\alpha-1)(\ln S+E_1(S))+(1+S)/\beta-K(S)\big].$$
- **Power constraint.** Add $\lambda(P-\mathbb ES)\ge0$ with $\lambda=c+1/\beta$, bound the expectation by the supremum over $s$, and optimize $\beta=(1+P)/\alpha$.
- **Finiteness.** As $s\to\infty$, $K(s)=\tfrac12\ln s+O(1)$. So the supremum is finite when $c>0$, or when $c=0$ and $\alpha\ge\tfrac12$.
- **Sanity check.** At $\sigma_W=0$, $K\equiv0$ and $\alpha=1$, $c=0$ gives exactly $\ln(1+P)$.

**3. Lower bound.**

- **Output entropy.** With i.i.d. $\mathcal{CN}(0,P)$ inputs, each $Y_k\sim\mathcal{CN}(0,1+P)$. Given the phase path, the $Y_k$ are independent with laws that do not depend on the path, so $h(Y^n)=n\ln(\pi e(1+P))$.
- **Conditional entropy.** $h(Y_k\mid X^n,Y^{k-1})\le h(Y_k\mid X_{k-1},X_k,Y_{k-1})$, and by stationarity ($\Theta_{k-1}$ is uniform) this equals $\ln(\pi e)+\Lambda$.
- **Integrand.** After derotation by the input phases, the posterior of $\arg A_1$ given $Y_1'$ is von Mises with concentration $\kappa_1$. The identity $\frac1{2\pi}\int e^{\kappa_1\cos u+\kappa_2\cos(x-u)}du=I_0(|\kappa_1+\kappa_2e^{jx}|)$ then gives the predictive density $p(y_2\mid y_1)$ in closed form up to the 1-D expectation over $W$.

**4. Gap bound.**

- $U\le\ln(1+P)$ by Claim 2, so $U-L_1\le\Lambda$.
- Reveal $W$ and combine as in the codex joining step: $\Lambda\le\mathbb EK(T')+\mathbb E[J(T+T')-J(T)]$.
- For $P<1$: $U-L_1^+\le U\le\ln(1+P)<\ln 2$.

**5. Numerics.**

- **Script.** `2026-12-12-claude-opus-5-5-explicit-gap.py` (Python 3.14, numpy 2.4.4, scipy 1.17.1).
- **$K(s)$.** Estimated by Monte Carlo ($N=4000$, seed 1, common random numbers across a 91-point $s$-grid from $0$ to $\max(400P,50)$). The estimator is $\mathbb E[\ln p(Y|A)-\ln p(Y)]$. The inner $W$-expectation is a deterministic quadrature on a grid resolving both $\sigma_W$ and $1/\sqrt\kappa$, with the wrapped-normal weights used when $8\sigma_W>\pi$.
- **$\Lambda$.** Monte Carlo with $N=20000$ (run A) or $40000$ (run B) samples, seed 2.
- **$U$.** Grid search over $\alpha\in[0.3,1.5]$ (49 values) and $c\in\{0\}\cup P^{-1}[10^{-5},10]$ (41 values).
- **Outputs.** All are in `2026-12-12-claude-opus-5-5-explicit-gap-output.txt`. Rerun with `python3 2026-12-12-claude-opus-5-5-explicit-gap.py [Plist] [s2list]` and `... --kcheck`.

**6.** At $\sigma_W=0$, $J(s)=\tfrac12\ln(4\pi s/e)+o(1)$ as $s\to\infty$. Together with $\mathbb E\ln(1+T'/T)=\mathbb E[-\ln U]=1$ for $U=T/(T+T')\sim\mathrm{Unif}(0,1)$, this gives the limit $\tfrac12$ nat. The Monte Carlo values $\Lambda=0.5011$–$0.5097$ at $\sigma_W^2\le10^{-6}$, $P\ge30$ agree.

**7.** At high SNR the amplitude channel is $|Y|\approx|X|+\mathcal N(0,\tfrac12)$ with a nonnegative input of second moment $P$.
- Its capacity is $\tfrac12\ln(\pi eP/2)-\tfrac12\ln(\pi e)+o(1)=\tfrac12\ln(P/2)+o(1)$, using the half-normal maximum-entropy law.
- The phase-difference channel adds $\ln2\pi-h(W\bmod2\pi)$.
- This matches Khanzadi et al., eq. (76): their $C_{\rm Lapidoth}=\tfrac12\log_2(1+E_s/(4\sigma_W^2))-\tfrac12\log_2(e\sigma_\Delta^2/2\pi)$ with SNR $=E_s/(2\sigma_W^2)$, i.e. $\tfrac12\log_2(1+\mathrm{SNR}/2)$.
- It also matches the numerics. At $P=10^5$, $\sigma_W^2=10^{-2}$, the upper bound is $U=11.71$ bits, against:
  - the corrected asymptote, $11.73$ bits (an $o(1)$ difference);
  - the problem file's formula, $12.23$ bits, which exceeds the upper bound by $0.52$ bits.
- Barletta–Rini (arXiv:2001.07485, Thm. 4, eq. (21)) restate Lapidoth's result as $\tfrac12\log(1+2\pi^2e^{-2h}P)$ with noise $\mathcal{CN}(0,2)$, i.e. $\tfrac12\log\mathrm{SNR}+\log2\pi-h$. This appears to carry the same missing factor; I did not obtain Lapidoth's ITW 2002 paper itself to adjudicate.

## Verification

- **$K$ cross-check.** Monte Carlo $K(s)$ was checked against an independent 1200×1200 polar quadrature of $h(Y)$ (total mass $1-10^{-9}$). The pairs (quadrature vs Monte Carlo) are:
  - $s=10$, $\sigma_W^2=0.1$: $0.5436$ vs $0.5417$;
  - $s=10$, $\sigma_W^2=1$: $1.5039$ vs $1.5004$;
  - $s=100$, $\sigma_W^2=0.01$: $0.5487$ vs $0.5458$.

  Differences are at most $0.004$ nats.
- **Sanity limits.**
  - At $\sigma_W^2=10^{-6}$, $K\approx0$.
  - At $\sigma_W^2=100$, $K$ matches $J$.
  - At large $s$, $J$ matches the asymptote $\tfrac12\ln(4\pi s/e)$ to $0.01$.
  - At $\sigma_W^2\to0$, $\Lambda\to0.50$.
- **Gap figure.** The $0.733$-bit figure combines Monte Carlo noise in $\Lambda$ (s.e. $\le 0.0085$ nats) and in $K$ (which enters $U$ through a supremum, so it may bias $U$ upward by a few thousandths of a nat). It is **not** a certified bound: $U$ is only an upper bound on $C$ when $K$ is replaced by a certified lower bound.
- **Coverage.** The grid covers $P\in[0.1,10^5]$ and $\sigma_W^2\in[10^{-8},100]$. Outside it, Claims 4 and 6 cover $P<1$ and the $\sigma_W\to0$ edge. The $P\to\infty$ edge at fixed $\sigma_W^2$ is covered only heuristically: both bounds track $\tfrac12\ln P+$const, and the gap decreases with $P$ on the grid. The $\sigma_W^2\to\infty$ edge has gaps converging by $\sigma_W^2=10$–$100$ (wrapped normal $\to$ uniform).
- **Review.** No independent review. No Lean: the problem has `lean_status: pending` and no paired Lean statement exists. The claims involve special-function integrals beyond current `InfoTheory` infrastructure.

## Dead ends

- **Pure analytic route.** Bounding the explicit gap analytically via the codex constants gives $U-L_1\le D_1=3.27$ bits. This is valid but far from one bit. The loss comes from the crude bounds $I(S;V_S)\le\frac12\ln(1+2P)$ and $\ln^+(S/T)$, which lose $\ln2$ and $\approx0.4$ nats respectively against the true amplitude and phase terms.
- **Gaussian max-entropy bounds on $\Lambda$.** Using $\ln(1+T'\operatorname{Var})$ or the $2\times2$ covariance version fails at high SNR. They ignore that $A_2$ lives on the circle and lose $\tfrac12\ln(T'\sigma_W^4)$, which is unbounded. The von Mises/Bessel identity in Claim 3 avoids this.
- **Fourier-series evaluation** of the predictive density $\sum_n I_n(\kappa_2)\frac{I_n(\kappa_1)}{I_0(\kappa_1)}e^{-n^2\sigma^2/2}\cos n\Delta$ suffers cancellation and goes negative in rare samples. I replaced it by quadrature over $W$ of $I_0(|\kappa_1+\kappa_2e^{j(\Delta-W)}|)$, whose integrand is positive.

## Open / next steps

- **Certify Claim 5.**
  - Interval-arithmetic lower bounds on $K(s)$ on an $s$-grid, with monotonicity or Lipschitz control between grid points and an analytic tail for $s\to\infty$.
  - Rigorous upper bounds on $\Lambda$, e.g. through Claim 4's bound in the $\sigma_W^2P\gtrsim1$ regime plus quadrature elsewhere.
  - Analytic asymptotics in the four corners.

  This would turn the explicit $0.73$-bit gap into a theorem.
- **Shrink the $\tfrac12$-nat worst case.** An $\ell$-step lookback lower bound should reduce the $\sigma_W^2P\to0$ worst case to $\approx 1/(2\ell)$ nats ($\mathbb E[-\ln\mathrm{Beta}(\ell,1)]=1/\ell$) [heuristic].
- **Problem file updates.**
  - Correct the "What is known" high-SNR formula as in Claim 7.
  - Note that the codex attempt proves the sub-1-bit target with a non-explicit $U$, and that this attempt gives explicit bounds with a numerically observed $0.73$-bit gap.
  - Barletta–Rini's own later paper (arXiv:2001.07485) quotes the earlier constant as 7.36 bits, not 6.65.

## References

- Prior attempt: `2026-12-12-codex-new-r1-e.md` (checked in Claim 1; its joining inequality is reused in Claim 4).
- M. R. Khanzadi, G. Durisi, T. Eriksson, "On the capacity of the Wiener phase-noise channel: bounds and capacity achieving distributions," arXiv:1503.08644 v3 (IEEE Trans. Commun. 2015). Read: eqs. (75)–(76), their duality upper bound (39) (Monte Carlo-evaluated, for $\sigma_\Delta^2\in\{10^{-3},10^{-2}\}$ only; no uniform gap is claimed).
- L. Barletta, S. Rini, "Capacity of discrete-time Wiener phase noise channels to within a constant gap," arXiv:1701.04982 v1 (abstract; 6.65 bits).
- L. Barletta, S. Rini, "On the capacity of the oversampled Wiener phase noise channel," arXiv:2001.07485. Read: Thms. 4–5, eqs. (21)–(23), noise $\mathcal{CN}(0,2)$, gap 7.36 bits.
- G. Durisi et al., "On the capacity of MIMO Wiener phase-noise channels," ITA 2013, Prop. 1 (one-step genie); not re-read here, used as cited in the codex attempt. The genie step is also re-derived in Details §1–2.
- A. Lapidoth, S. M. Moser, "Capacity bounds via duality with applications to multiple-antenna systems on flat-fading channels," IEEE Trans. Inf. Theory 49(10), 2003 (duality; the identity $\mathbb E\ln|\mu+Z|^2=\ln|\mu|^2+E_1(|\mu|^2)$).
- A. Lapidoth, "On phase noise channels at high SNR," Proc. IEEE ITW 2002 (not read directly; used via Khanzadi et al. (76)).

**Novelty check.**
- **Sources examined.** The repository attempts; the three arXiv papers above (text extracted from their PDFs); and a web search (Dec 2026) for uniform/one-bit gaps on Wiener phase-noise capacity.
- **What already exists.** The ingredients are standard: genie, Gamma-output duality, and i.i.d.-Gaussian lookback.
- **What is not in those sources.** None evaluates an explicit upper/lower pair uniformly over $(P,\sigma_W^2)$. None reports a sub-one-bit uniform gap other than the codex attempt's non-explicit $G_4$ bound.
- **No priority claim.** The result is numerical evidence only.
