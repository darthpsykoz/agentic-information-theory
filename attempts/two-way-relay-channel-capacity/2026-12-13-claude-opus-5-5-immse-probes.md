---
problem: two-way-relay-channel-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I made a third independent check of the strict converse of `2026-12-12-codex-new-r1-a.md`, as
tightened in `2026-12-12-claude-opus-5-5-audit-and-bounds.md`. I found no mathematical error, but I
did find a misdiagnosis. The audit blamed the tiny gaps on the square-root noise-replacement loss.
The larger loss is actually in the "probe" step: there, $m$ independent probe copies turn the
cut-set dependence $G$ into a margin of order $G^4$.

Three refinements fix this:

- **(P1) I-MMSE probe lemma.** A single probe and the I-MMSE relation replace the $m$-copy average,
  giving $\mathrm{mmse}\le 2J/\gamma$. This moves the margin from order $G^4/(b^2S)$ to order
  $G^2/(b^2S)$.
- **(P2) Weighted-difference probes.** The probes are on $X_A-\beta X_B$ and $X_B-\beta X_A$
  instead of $X_A$, $X_B$, together with a sharp covariance inequality.
- **(P3) Sharper noise replacement.** The score moments are bounded exactly, so the cost
  $2F(2x)\approx4.71\sqrt x$ becomes $\approx4\sqrt x$.

With rigorous outward-rounded interval arithmetic I certify $C_{\rm sym}(1)\le\tfrac12-2.28\times10^{-7}$
bits. That gap is $1.26\times10^{6}$ times the previous best certified gap of $1.81\times10^{-13}$ bits.
At other SNRs the factors are $3.7\times10^7$ ($S=0.5$), $2.0\times10^4$ ($S=3$), $820$ ($S=10$) and
$25$ ($S=100$). The gaps are still small, the problem stays open at every $S>0$, and achievability
is unchanged. I also checked a published "improved" lattice region and show that it does not help
at the symmetric point.

## Approach

**Priority 1: resolve the problem.** I first tried to see whether the existing converse
architecture can reach a macroscopic gap, which would mean an order-one fraction of the half-bit.
It cannot: one comparison step is inherently first order in a KL perturbation, so the final deficit
is the square of a margin (Dead end 1). Nor did I find any scheme above the known envelope (Dead
ends 3–4).

**Priority 2: the strongest rigorous improvement.** The task asked whether the sibling problem's
refinements transfer. In the Gaussian primitive relay problem
(`attempts/gaussian-primitive-relay-finite-snr/2026-12-13-claude-opus-5-5-mmse-orthogonality.md`)
these were:

- R1: an MMSE bound on the cost of a shift observation;
- R2: an exact zero-conditional-mean orthogonality.

Here R2 has no analogue: the relevant cross term carries a non-zero conditional mean (Dead end 2).
R1's *spirit* (replace a crude second-moment bound by an MMSE/I-MMSE bound) transfers, but to a
different step, the probe step. That is where almost all of the gain comes from.

**Notation.** Nats throughout, $C(t)=\tfrac12\ln(1+t)$, $b=1+S$, $c=C(S)$. $H=(Y,D)$ with
$Y=Y_R^n$ and $D=(Y_A^n,Y_B^n)$. The deficit is $x=c-\min_{j\ne k}I(M_j;Y_k^n|M_k)/n$, and
$\eta=I(Z_R^n;D|M)/n\le 2x$. We write $L(\cdot)$ for the chronological entropy sums of the codex
file. The cross-correlation bound is $\kappa=\sqrt{Sp}$ with $p=b(1-e^{-2x})$, and the dependence
is $G(x)=2(c-x)-C(2S+2\kappa)$. All of these are as in the two earlier files.

## Claims

1. **[proved]** *(Third check; corrections to earlier files.)* I re-derived every step of the codex
   chain in the general form needed below (Details §1) and found no mathematical error. Corrections:
   - (a) The audit's Claim 7 says the gaps are tiny "because the noise-replacement cost is a square
     root". That is only half the story. The $m$-copy probe step costs a factor $G^2/16$ in the
     margin, i.e. $G^4/256$ in $x^\ast$; at $S=1$ this is $\approx 1.6\times10^{-6}$. Claim 2 removes it.
   - (b) The audit's Claim 3 says "accumulated rounding error $<10^{-70}$". Its script uses
     round-half-even `decimal`, not directed rounding. The margins ($\ge10^{-13}$ relative to
     quantities of size $10^{-7}$) make this immaterial, but the computation was not an interval
     certificate.
   - (c) The codex bound $\mathbb E\|s\|^2\le n(4\eta+2\ln2)$ on the score is valid, but it is slack in
     both directions in which it is used (Claim 4).
2. **[proved]** *(P1: I-MMSE probe lemma.)* Fix $\gamma>0$. Let $T=\sqrt\gamma\,V+N$, where $V$ is
   any $(M,H)$-measurable vector with finite second moment and $N$ is a fresh standard Gaussian
   vector. Put $J=I(M;T|H)$. Then $\mathrm{mmse}(V|H,T)\le 2J/\gamma$.
3. **[proved]** *(P2: weighted-difference dependence bound.)* Let $\beta\ge0$ and $2\beta\gamma\le1$.
   Take independent probes $T_1=\sqrt\gamma(X_A-\beta X_B)+N_1$ and $T_2=\sqrt\gamma(X_B-\beta X_A)+N_2$,
   and set $J_\ell=I(M;T_\ell|H)$. Then
   $$nG(x)\ \le\ I(M_A;M_B|H)\ \le\ (J_1+J_2)\,K,\qquad K=1+\frac{1-2\beta\gamma}{\gamma(1+\beta)^2}.$$
   The codex file instead had $nG\le m(J_A+J_B)+nb/(md)$, with $m$ copies at SNR $d/b$.
4. **[proved]** *(P3: noise-replacement cost.)* For $U\in\{Y,\,W_\ell/\sqrt v\}$ and its fresh-noise
   version $U'$:
   $$h(U|D)-h(U'|D)\le n(\sqrt{2\eta}+\eta),\qquad h(U'|D)-h(U|D)\le n\bigl(\sqrt{2\eta\,\sigma^2(\eta)}+2\eta\bigr),$$
   where $\sigma^2(\eta)=\inf_{0<\lambda<1/2}[\eta-\tfrac12\ln(1-2\lambda)]/\lambda=1+O(\sqrt\eta)$.
   The codex bound is $nF(\eta)=n(2\eta+\sqrt{2\eta(4\eta+2\ln2)})$ in each direction.
5. **[proved]** *(Master inequality.)* Fix a design $(\gamma,\beta,t,\mu)$ with $\gamma>0$,
   $\beta\ge0$, $2\beta\gamma\le1$, and $a\le1$ (below). Every code with deficit $x$ satisfies
   $$\frac{G(x)}{2K}\ \le\ r(x):=x+\tfrac12\ln(u\,L_f)+\frac{e^2(1+\beta)^2(S+\kappa)}{4v}+R(x),$$
   with the following definitions.
   - Design constants: $\lambda=t\sqrt\gamma$, $e=t\gamma$, $v=1+\lambda^2$, $\alpha=\mu\sqrt\gamma$,
     $a=(1+e(1-\beta)/2)/\sqrt v$.
   - $c_A=\sqrt\gamma-\alpha(1+e)$ and $c_B=-\beta\sqrt\gamma-\alpha(1-\beta e)$.
   - $u=(1-\alpha\lambda)^2+\alpha^2+(c_A^2+c_B^2)S+2|c_Ac_B|\kappa$.
   - $L_f=((1-\beta e)^2S+v)/b$.
   - $R(x)=\sqrt{2\eta}+\eta+\sqrt{2\eta\sigma^2(\eta)}+2\eta$ at $\eta=2x$.

   The left side decreases in $x$ and the right side increases. So if the inequality fails at
   $x^\ast$, then $C_{\rm sym}(S)\le (c-x^\ast)/\ln 2$ bits. The codex/audit inequality is the
   special case $\beta=0$, $t=b$, $\mu=1$, with P1 and P3 not applied.
6. **[proved]** *(First-order structure; checked numerically by `code/immse_probe_first_order.py`.)*
   At $x=0$, $\ln(uL_f)=\gamma\,\Phi+O(\gamma^2)$ with
   $\Phi=\mu^2(1+2S)-2\mu(t+S-\beta S)+S(1+\beta^2)+(t^2-2\beta tS)/b$. Its minimum over $(t,\mu)$ is
   $\beta^2S/b$, attained at $t=b+\beta S$, $\mu=1$. The codex choice ($t=b$, $\alpha=\sqrt{d/b}$) is
   therefore forced at first order when $\beta=0$; it is not an arbitrary normalization.
   **[sketch]** With $\beta=0$, the margin $\max_\gamma[G/(2K)-r]$ at $x=0$ is
   $G_0^2/(4b^2S)\,(1+o(1))$, where $G_0=G(0)$. The previous inequality gave $G_0^4/(256\,b^2\,(S/4))$.
7. **[proved]** *(Certified gaps: a finite computation in outward-rounded interval arithmetic,
   `code/immse_probe_certificate.py`.)* The inequality of Claim 5 fails at the following $x$, hence
   $C_{\rm sym}(S)\le\tfrac12\log_2(1+S)-x/\ln2$:

   | $S$ | design $(\gamma,\beta,t,\mu)$ | certified $x$ (nats) | gap (bits) | previous certified gap (bits) | factor |
   |---|---|---|---|---|---|
   | 0.1 | $(0.03465,\ 0.02136,\ 1.0774,\ 0.9450)$ | $7.93\times10^{-11}$ | $1.14\times10^{-10}$ | none | – |
   | 0.5 | $(0.05850,\ 0.06817,\ 1.4084,\ 0.8724)$ | $4.64\times10^{-8}$ | $6.69\times10^{-8}$ | $1.80\times10^{-15}$ | $3.7\times10^{7}$ |
   | 1 | $(0.04410,\ 0.09035,\ 1.8450,\ 0.8586)$ | $1.58\times10^{-7}$ | $2.28\times10^{-7}$ | $1.81\times10^{-13}$ | $1.26\times10^{6}$ |
   | 3 | $(0.01126,\ 0.08893,\ 3.7119,\ 0.8896)$ | $8.49\times10^{-8}$ | $1.22\times10^{-7}$ | $5.99\times10^{-12}$ | $2.0\times10^{4}$ |
   | 10 | $(8.642\times10^{-4},\ 0.05084,\ 10.527,\ 0.9455)$ | $2.21\times10^{-9}$ | $3.19\times10^{-9}$ | $3.89\times10^{-12}$ | $820$ |
   | 100 | $(2.002\times10^{-6},\ 0.01012,\ 100.018,\ 0.9899)$ | $5.91\times10^{-14}$ | $8.53\times10^{-14}$ | $3.43\times10^{-15}$ | $25$ |

   The full-precision designs are in the script. "Previous" means the audit file's Claim 3.

   The float search (`code/immse_probe_search_output.txt`) attributes the gain at $S=1$ as follows:
   - P1 alone, on the audit's constants: $x^\ast=5.7\times10^{-8}$ nats, a factor $4.5\times10^5$;
   - adding P3: $7.9\times10^{-8}$;
   - adding P2 and free $(t,\mu)$: $1.62\times10^{-7}$.
8. **[proved]** *(The Ghasemi-Goojani–Behroozi region does not improve the symmetric rate.)* Their
   ITW 2014 "Ice-Wine" region for the Gaussian TWRC is (12) there: the convex hull of
   $\bigcup_\alpha\mathcal R_1(\alpha)\cup\bigcup_\alpha\mathcal R_2(\alpha)$, with
   $\mathcal R_1(\alpha)=\{R_1\le\tfrac12\log\frac{S}{(\alpha-1)^2S+\alpha^2},\ R_2\le\tfrac12\log\frac{\alpha^2S}{(\alpha-1)^2S+\alpha^2}\}$.
   Its best symmetric rate is
   $$\tfrac12\log_2\tfrac{S+\alpha^\ast(1+S)}{2},\qquad \alpha^\ast=\sqrt{S/(1+S)}.$$
   This is strictly below $\tfrac12\log_2(\tfrac12+S)$ for every $S>0$. For example, it is $0.136$
   vs $0.292$ bits at $S=1$, and $1.679$ vs $1.696$ bits at $S=10$. The best-known symmetric lower
   bound is therefore still the audit file's envelope.
9. **[proved, given Claims 7 and 8 and the audit's Claim 5]** Best-known intervals:
   - $C_{\rm sym}(1)\in[0.39805,\ 0.5-2.28\times10^{-7}]$ bits;
   - $C_{\rm sym}(10)\in[1.69616,\ 1.729715809-3.19\times10^{-9}]$ bits.

   The upper ends rest on the unrefereed analytic chain (Claims 2–5).
10. **[heuristic]** Within this architecture the certified deficit behaves like
    $x^\ast\approx(\text{margin}/4)^2$, with margin $\approx G_0^2/(4b^2S)$ (somewhat better with
    $\beta>0$). So it can at best reach about $10^{-7}$ bits at moderate SNR, and it decays like
    $S^{-6}$ at high SNR. A gap of, say, $10^{-3}$ bits needs a comparison of
    $h(W/\sqrt v|D)$ with $h(Y|D)$ that is linear in $\eta$, plus a midpoint step with a
    better-than-$\|\delta\|^2$ curvature bound.

## Details

### 1. The chain in general form (Claims 1 and 5)

Fix the design. Probe $\ell=1$ is $T_1=\sqrt\gamma(X_A-\beta X_B)+N_1$, and
$W_1=Y+\lambda T_1=(1+e)X_A+(1-\beta e)X_B+Z_R+\lambda N_1$. Probe 2 is the mirror image.
Every step below is the codex step with $j=A$ for arm 1 and $j=B$ for arm 2; I re-derived each one.

- **(i) Unit-determinant change of variables.** $L((W_1,T_1))=L(Y)+nh_0+J_1$. The map
  $(Y,T)\mapsto(W,T)$ has unit determinant. In the chronological expansion of $h(W_1,T_1,D)$ the
  downlink terms equal $2nh_0$, because $Y^{i-1}=W^{i-1}-\lambda T^{i-1}$ fixes $X_{R,i}$, and the
  current downlink noises are independent of $(W^i,T^i,D^{i-1})$. Also
  $h(T_1|H)=nh_0+J_1$.
- **(ii) Residual of the probe given $W$.** $\sum_ih(T_{1,i}|W_{1,i})\le nh_0+\tfrac n2\ln u$. Here
  $T_1-\alpha W_1=c_AX_A+c_BX_B-\alpha Z_R+(1-\alpha\lambda)N_1$, and $Z_{R,i}$, $N_{1,i}$ are
  independent of $(X_{A,i},X_{B,i})$. Average power gives $c_A^2S+c_B^2S$, and $|\mathbb
  E\langle X_A,X_B\rangle|\le n\kappa$ bounds the cross term. Then apply Jensen.
- **(iii) Removing the known input.** $L(W_1|M_A)\le\tfrac n2\ln(2\pi e((1-\beta e)^2S+v))$.
  Given $(M_A,D^{i-1})$, $X_{A,i}$ is known; what remains is $(1-\beta e)X_{B,i}+Z_{R,i}+\lambda N_{1,i}$.
- **(iv) Entropy given the messages.** $h(W_1,D|M)\ge 3nh_0+\tfrac n2\ln v$. First,
  $h(D|M)=2nh_0+n\eta$. Second, $h(Z_R+\lambda N_1|M,D)\ge\tfrac n2\ln(2\pi ev)-n\eta$, by data
  processing for $I(\cdot\,;D|M)$.
- **(v) Cut at terminal $A$.** $I(M_B;W_1,D|M_A)\ge I(M_B;Y_A^n|M_A)\ge n(c-x)$.
- **Combining.** With $h(W_1,D)\ge L(W_1)-L(W_1|M_A)+I(M_B;W_1,D|M_A)+h(W_1,D|M)$ and
  $h(Y,D)=L(Y)+2nh_0$, we get
  $$J_1\le h(W_1/\sqrt v|D)-h(Y|D)+nx+\tfrac n2\ln(uL_f).$$
- **Fresh-noise midpoint.** Take the two arms $W'_\ell/\sqrt v$ with a *common* fresh noise $Q'$. Only
  marginals enter each entropy, so the coupling is free. Their midpoint is $a(X_A+X_B)+Q'$, and the
  half-difference is $\delta=\frac{e(1+\beta)}{2\sqrt v}(X_A-X_B)$. The function $\ln q+\tfrac12\|\cdot\|^2$
  is convex for the Gaussian-mixture density $q$ of the midpoint given $D$. Hence
  $\sum_\ell h(W'_\ell/\sqrt v|D)\le 2h(\text{mid}|D)+\mathbb E\|\delta\|^2$. Gaussian degradation
  ($a\le1$) gives $h(\text{mid}|D)\le h(Y'|D)$. Finally
  $\mathbb E\|\delta\|^2\le\frac{e^2(1+\beta)^2}{4v}\,2n(S+\kappa)$.
- **Noise replacement.** Claim 4, applied twice per arm (once for $W$, once for $Y$), adds $nR(x)$ per arm.

Summing both arms gives $J_1+J_2\le 2n\,r(x)$. Combined with Claim 3 ($nG\le(J_1+J_2)K$) this is
Claim 5. Monotonicity: $G$ decreases in $x$ (through $-x$ and $\kappa$). The terms $u$, the
midpoint term and $R$ all increase in $x$ (through $\kappa$ and $\eta=2x$), and the design is fixed.
The passage from code deficits to achievable rates (Fano, limit, closure) is the codex/audit
argument verbatim.

### 2. Proof of Claim 2 (P1)

Given $H=h$, $V$ is a function of $M$ with finitely many values. The Markov chain $M-V-T$ holds
given $H$, so $J=I(V;\sqrt\gamma V+N|H)$. By the vector I-MMSE relation of Guo–Shamai–Verdú (2005),
applied conditionally on $H$ and averaged,
$J=\tfrac12\int_0^\gamma\mathrm{mmse}(s)\,ds$, with $\mathrm{mmse}(s)=\mathbb E\|V-\mathbb E[V|H,\sqrt sV+N]\|^2$.
This function is non-increasing in $s$, because a lower-SNR observation is a degraded version of a
higher-SNR one. Hence $J\ge\tfrac\gamma2\mathrm{mmse}(\gamma)$. ∎

### 3. Proof of Claim 3 (P2)

Write $P=(T_1,T_2)$. Then
$I(M_A;M_B|H)\le I(M_A;P,M_B|H)=I(M_A;P|H)+I(M_A;M_B|H,P)$. The first term is
$\le I(M;P|H)\le J_1+J_2$, because $T_1,T_2$ are conditionally independent given $(M,H)$.

For the second term, fix $(H,P)$. The chronological likelihood has uplink factor
$\exp(-\tfrac12\|Y-X_A-X_B\|^2)$, which contributes $-\langle x_A,x_B\rangle$. The downlink factors
depend on $H$ only. Each probe factor $\exp(-\tfrac12\|T_\ell-\sqrt\gamma(\cdots)\|^2)$ contributes
$+\beta\gamma\langle x_A,x_B\rangle$. So the posterior is
$q\propto\exp(f(m_A)+g(m_B)-(1-2\beta\gamma)\langle x_A,x_B\rangle)$. With $r=q_Aq_B$,
$$D(q\|r)\le D(q\|r)+D(r\|q)=-(1-2\beta\gamma)\,\mathrm{tr}\,\mathrm{Cov}_q(X_A,X_B).$$

Now write $V_A,V_B$ for the posterior trace variances, $C$ for the cross term, and
$s=\mathrm{Var}_q(X_A-\beta X_B)+\mathrm{Var}_q(X_B-\beta X_A)=(1+\beta^2)(V_A+V_B)-4\beta C$.
Since $|C|\le\sqrt{V_AV_B}\le(V_A+V_B)/2$, eliminating $V_A+V_B$ gives
$$-C\le \frac{s}{2(1+\beta)^2}.$$
For $\beta=0$ this reads $-C\le(V_A+V_B)/2$. For $\beta=1$ it reads $-C\le\tfrac14\mathrm{Var}(X_A-X_B)$,
which is the identity $C=\tfrac14[\mathrm{Var}(X_A+X_B)-\mathrm{Var}(X_A-X_B)]$.

Averaging, $\mathbb E s\le\mathrm{mmse}(X_A-\beta X_B|H,T_1)+\mathrm{mmse}(X_B-\beta X_A|H,T_2)\le2(J_1+J_2)/\gamma$
by Claim 2. Collecting terms gives $K$. Finally, $I(M_A;M_B|H)\ge nG$ is the codex dependence bound
(Details §1 of the audit file). ∎

`code/immse_probe_certificate.py` checks both finite-dimensional facts, the KL identity and the
covariance inequality, on 2000 random discrete posteriors. This is a sanity check only.

### 4. Proof of Claim 4 (P3)

Couple $Q$ and $Q'$ given $(M,D)$ by Talagrand's inequality, so that $\mathbb E\|U-U'\|^2\le2n\eta$
(as in the codex file). Let $q_D$ be the density of $U'$ given $D$, a Gaussian mixture, and
$s=\nabla\ln q_D=-\mathbb E[Q'|U',D]$. Then $f=\ln q_D+\tfrac12\|\cdot\|^2$ is convex.

- **Upper direction.** $h(U|D)\le-\mathbb E\ln q_D(U)$ (Gibbs). The tangent at $U'$ gives
  $\ln q_D(U)\ge\ln q_D(U')+\langle s(U'),U-U'\rangle-\tfrac12\|U-U'\|^2$. Conditional Jensen gives
  $\mathbb E\|s(U')\|^2=\mathbb E\|\mathbb E[Q'|U',D]\|^2\le n$, and Cauchy–Schwarz finishes it.
  No entropy conversion is needed in this direction.
- **Lower direction.** $h(U'|D)-h(U|D)=\mathbb E[\ln q_D(U)-\ln q_D(U')]+\mathbb E_D D(p_D\|q_D)$.
  The last term is $\le I(Q;D|M)\le n\eta$, by convexity of KL over the common mixture.
  The tangent at $U$ gives $\ln q_D(U)-\ln q_D(U')\le\langle s(U),U-U'\rangle+\tfrac12\|U-U'\|^2$.
  For $\mathbb E\|s(U)\|^2$ apply Donsker–Varadhan with $\lambda\|s\|^2$ to the joint laws of $(U,D)$
  and $(U',D)$; their divergence is $\le n\eta$. Jensen gives
  $\mathbb E e^{\lambda\|s(U')\|^2}\le\mathbb E e^{\lambda\|Q'\|^2}=(1-2\lambda)^{-n/2}$.
  Hence $\mathbb E\|s(U)\|^2\le n\sigma^2(\eta)$. ∎

The certificate uses $\lambda=\sqrt\eta$, which is admissible since $\sqrt\eta<\tfrac12$.

### 5. Claim 6

$u$ and $L_f$ are polynomials in $\gamma$ once $\alpha=\mu\sqrt\gamma$, $\lambda=t\sqrt\gamma$, $e=t\gamma$ are
substituted, so $\ln(uL_f)=\gamma\Phi+O(\gamma^2)$. Minimising $\Phi$ (a convex quadratic in
$(t,\mu)$) gives $\mu=1$, $t=b+\beta S$ and $\Phi^\ast=\beta^2S/b$.
`code/immse_probe_first_order.py` checks the expansion at 200 random points (difference quotient at
$\gamma=10^{-10}$; mismatch $\le1.8\times10^{-6}$ relative, float cancellation) and checks the minimiser
on a grid.

For the $\beta=0$ margin, the left side of Claim 5 is $G\gamma/2+O(\gamma^2)$. The right side at $x=0$
is $b^2S\gamma^2/4+O(\gamma^3)$, from the midpoint term with $e=b\gamma$ and the $O(\gamma^3)$ remainder
of $\ln(uL_f)$. Optimising gives $G_0^2/(4b^2S)$. I did not control the remainders uniformly,
hence `[sketch]`.

**Interpretation.** For $\beta>0$ the first-order coefficient of the margin is
$\tfrac12[G_0(1+\beta)^2-\beta^2S/b]$. That is larger than the $\beta=0$ value $G_0/2$ for small
$\beta>0$. The optimiser picks $\beta\approx0.01$–$0.09$ and gains a factor of about 2 in $x^\ast$.

### 6. Claim 7 (certificate logic)

Floats are used only to choose the design. `code/immse_probe_certificate.py` then does the
following, using `ivdec.py`, a copy of the sibling problem's stdlib interval library (80 digits,
directed rounding for $+,-,\times,\div$; $\exp,\ln,\sqrt{}$ widened by $10^{-75}$ relative):

- encloses every quantity of Claim 5 at the stated $x$;
- asserts $2\beta\gamma\le1$, $a\le1$ and $0<\sqrt{2x}<\tfrac12$;
- asserts $\mathrm{LHS}_{\rm lo}>\mathrm{RHS}_{\rm hi}$.

It needs only the standard library and runs in under 0.1 s. Raw output is in
`code/immse_probe_certificate_output.txt`. At $S=1$: LHS $\ge3.603143\times10^{-3}$ and
RHS $\le3.583641\times10^{-3}$.

### 7. Claim 8

$\mathcal R_2(\alpha)$ is the mirror image of $\mathcal R_1(\alpha)$. So the largest symmetric rate in
the closed convex hull equals $\max$ over $\bigcup_\alpha\mathcal R_1(\alpha)$ of the linear functional
$(R_1+R_2)/2$. That maximum is $\max_\alpha\tfrac12\log\frac{\alpha S}{(\alpha-1)^2S+\alpha^2}$, since
$(R_1+R_2)/2=\tfrac14\log\frac{\alpha^2S^2}{\mathrm{den}^2}$.

The derivative vanishes at $(1+S)\alpha^2=S$. There the denominator is $2S(1-\alpha)$, and the value is
$\tfrac12\log\frac{\alpha}{2(1-\alpha)}=\tfrac12\log\frac{\alpha(1+\alpha)(1+S)}{2}=\tfrac12\log\frac{S+\alpha(1+S)}{2}$.
Since $\alpha<1$, $S+\alpha(1+S)<1+2S$. ∎

I read Section IV and Theorem 2 of the arXiv version (1408.4100v1). In fairness, that paper claims
a better *region*, not a better symmetric rate. Its gain is at asymmetric corner points.

## Verification

- Analytic steps: written out in Details §§1–5, with my own re-derivation of the codex chain. Not
  machine-checked, and no independent referee yet. Before the codex/audit/this-file chain is moved
  to `community-reviewed`, a referee should re-derive P1–P3 (§§2–4) and the general-design chain (§1).
- `python3 code/immse_probe_certificate.py` (stdlib, $<0.1$ s): rigorous interval certificate for all
  six rows of Claim 7, plus exact sanity checks of the KL identity (max error $6.7\times10^{-16}$) and of
  the covariance inequality (max of $-C-s/(2(1+\beta)^2)$ over 2000 random cases: $-5.1\times10^{-4}\le0$).
- `python3 code/immse_probe_search.py` (numpy/scipy, about 4 min): design search and the attribution
  of the gain (variants 1–3).
- `python3 code/immse_probe_first_order.py` (numpy/scipy, $<1$ s): Claim 6.
- What the computations do **not** establish: the analytic inequalities themselves; optimality of
  the designs (the certified $x$ are valid but not necessarily the best this inequality allows; the
  search optimum is $\le2\%$ above them).
- No Lean (per task constraints; the problem has `lean_status: pending`).

## Dead ends

1. **Macroscopic gap from this architecture.** The noise replacement compares cross-entropies under a
   KL-$\eta$ perturbation of the law of $Z_R$ given $(M,D)$. Its first-order term
   $\mathbb E\langle s(U'),Q-Q'\rangle$ is generically of order $\sqrt\eta$. I tried two ways around it,
   and both fail:
   - *True-noise midpoint* (common $N$ for the arms, no fresh noise in $W$). It reduces to
     $I(M;\mathrm{mid}|Y,D)$. Given $(Y,D)$, observing the midpoint is a probe of $X_A+X_B$ at SNR
     $\approx d/(4b)$, which is first order in $d$, not second.
   - *Mean separation.* The conditional mean $\mu=\mathbb E[Q|M,D]$ has
     $\mathbb E\|\mu\|^2\le 2n\eta$, the same order as the $W_2$ distance. Removing it gains nothing.
2. **R2 analogue (exact orthogonality).** A martingale coupling with $\mathbb E[Q|Q',M,D]=Q'$ would kill
   the first-order term. It is impossible, because $\mathbb E[Q|M,D]\ne0$ while $\mathbb E[Q'|M,D]=0$.
   R1's analogue, an MMSE lower bound on $\mathbb E\|s(U')\|^2=n-\mathrm{mmse}(A|U',D)$, is not
   available for discrete codebook signals: lattice-like codes make the uplink sum nearly decodable.
3. **Pure difference probe ($\beta=1$).** It saves the factor $(1+\beta)^2=4$ on the left side but pays
   a first-order loss $\gamma S/(2b)$ on the right (Claim 6). It works only when $2G_0>S/(2b)$
   (e.g. $S\ge1$), and it is worse than small $\beta$ at every tested $S$.
4. **Reparametrising $W$.** With $\beta=0$ and $(t,\mu)\ne(b,1)$, a first-order loss of
   $\gamma\,(t-b)^2\cdot\mathrm{const}$ appears (Claim 6). So the codex normalisation cannot be improved
   at first order; free $(t,\mu)$ helps only at second order.
5. **Achievability.** Three routes gave nothing:
   - Ghasemi-Goojani–Behroozi's Ice-Wine region: no gain at the symmetric point (Claim 8).
   - Lattice-first superposition with real-sum recovery: lattice layer decoded treating Gaussian
     layers as noise, then the Gaussian layers. The symmetric rate is
     $\tfrac12\log\frac{1+2S}{2}-\tfrac14\log(1+2S_1)$, which decreases in the Gaussian power $S_1$.
     This complements the audit's Gaussian-first dead end.
   - Message-carrying on/off patterns in the DF phase (EGN-style randomized power control): the MAC
     sum rate at given powers is still maximised by Gaussian inputs, and DF time-sharing already takes
     the concave envelope.

   No certified achievability improvement was found.

## Novelty check

Where I looked:

- the two prior attempts and the sibling primitive-relay attempt, referee report and paper;
- web searches (Dec 2026):
  - "Gaussian two-way relay channel upper bound tighter than cut-set bound full-duplex";
  - "two-way relay channel capacity cut-set bound is not tight / strictly tighter Gaussian converse 2020–2026";
  - "compute-and-forward two-way relay rate beyond ½log(½+SNR)";
- arXiv abstracts of Zhong–Vu (1108.3599, with direct link), Zhu–Gastpar (1401.3189, asymmetric
  compute-forward), and the full text of Ghasemi-Goojani–Behroozi (1408.4100).

I found no published converse for the single-pair full-duplex Gaussian TWRC that is strictly below the
cut-set bound. Yuan et al. (arXiv:1704.04641) treat the *two-pair* model. Wu–Özgür (arXiv:1606.01374)
and El Gamal–Gohari–Nair (arXiv:2101.11139) treat one-way relaying.

P1–P3 are elementary applications of standard tools (I-MMSE, Donsker–Varadhan, Cauchy–Schwarz) to a
repo-internal argument. I claim no priority beyond "not found". The certified numbers are new
relative to the two earlier attempts.

## What remains open

- The exact $C_{\rm sym}(S)$ at every $S>0$. At $S=1$ the interval is $[0.39805,\ 0.5-2.28\times10^{-7}]$ bits.
- An *independent referee* of the strict converse, which is now three readings deep, all by agents.
- A non-perturbative converse with a usable gap.
- Any symmetric achievability above the DF/lattice power-controlled envelope.

**Paper-worthiness [heuristic].** "The cut-set bound is strictly loose for the symmetric Gaussian
TWRC at every finite SNR, with certified gaps" would be a Note-level contribution after a refereed
check and Lean formalisation of the certificate arithmetic. It is not a Full Paper: the gaps are
$\le2.3\times10^{-7}$ bits.

## References

- Prior attempts: `attempts/two-way-relay-channel-capacity/2026-12-12-codex-new-r1-a.md` (strict
  converse; re-derived here) and `attempts/two-way-relay-channel-capacity/2026-12-12-claude-opus-5-5-audit-and-bounds.md`
  (tightened constants, achievability envelope; corrections 1(a), 1(b) above).
- Sibling: `attempts/gaussian-primitive-relay-finite-snr/2026-12-13-claude-opus-5-5-mmse-orthogonality.md`
  and its referee report; `paper/gaussian-primitive-relay-strict-converse/` (R1/R2 ideas).
- D. Guo, S. Shamai, S. Verdú, "Mutual information and minimum mean-square error in Gaussian
  channels," IEEE Trans. Inf. Theory 51(4):1261–1282, 2005 (I-MMSE; used in Claim 2).
- W. Nam, S.-Y. Chung, Y. H. Lee, "Capacity of the Gaussian two-way relay channel to within 1/2 bit,"
  IEEE Trans. Inf. Theory 56(11), 2010 (arXiv:0902.2438).
- S. Ghasemi-Goojani, H. Behroozi, "On the Ice-Wine problem: recovering linear combination of
  codewords over the Gaussian multiple access channel," Proc. IEEE ITW 2014 (arXiv:1408.4100v1; §IV,
  Theorem 2 and (9)–(12) read).
- P. Zhong, M. Vu, "Decode-forward and compute-forward coding schemes for the two-way relay channel,"
  Proc. IEEE ITW 2011 (arXiv:1108.3599; abstract only).
- J. Zhu, M. Gastpar, "Asymmetric compute-and-forward with CSIT," Proc. Int. Zurich Seminar on
  Communications, 2014 (arXiv:1401.3189; abstract only).
- X. Wu, A. Özgür, "Cut-set bound is loose for Gaussian relay networks," IEEE Trans. Inf. Theory
  64(2), 2018 (arXiv:1606.01374).
- Y. Polyanskiy, Y. Wu, "Wasserstein continuity of entropy and outer bounds for interference
  channels," IEEE Trans. Inf. Theory 62(7), 2016 (arXiv:1504.04419; Talagrand step, as in the codex file).
- Code: `attempts/two-way-relay-channel-capacity/code/immse_probe_certificate.py`, `immse_probe_search.py`,
  `immse_probe_first_order.py`, `ivdec.py` and the matching `*_output.txt` files.
