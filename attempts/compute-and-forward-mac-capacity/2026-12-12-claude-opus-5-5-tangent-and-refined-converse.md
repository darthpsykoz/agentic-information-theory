---
problem: compute-and-forward-mac-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I did not settle the problem. Instead I tightened both sides of the known bounds and checked
the earlier attempt.
(i) **Inner bound.** Time-sharing with power allocation between decode-both and lattice
computation gives the closed form $C_{\rm comp}(P)\ge \frac{1+2P}{4e}$ nats on
$[\frac{e-1}2,\,e-\frac12]$. This is strictly above the problem's stated lower bound
$\max\{\frac14\log(1+2P),\frac12\log(\frac12+P)\}$ on that whole open interval. At $P=1.5$ it gains $0.0307$ bits.
(ii) **Outer bound.** I re-verified the strict converse of
`2026-12-12-codex-new-r1-a.md` step by step. One of its two transport steps is unnecessary.
Removing it improves the constant: $\gamma=L/(1+4a^2/r)$ becomes $L/(2+a^2/r)$, which is about
4 times larger at low SNR. At $P=1$ the bound becomes $C_{\rm comp}(1)\le 0.48563$ bits
(numerically optimised: $0.48516$).
(iii) **Low-SNR picture.** The low-SNR regime is settled to first order:
$C_{\rm comp}(P)=\frac P2+O(P^2)$ nats. The real open question there is the
second-order coefficient, which lies in $[\frac14,\frac12]$. Every known strict converse,
including the refined one, improves the cut-set bound only at order $P^3$.

## Approach

I first tried to resolve the problem, or at least to move the second-order low-SNR coefficient,
by sharpening the perturbation/transport converse of the codex attempt. That stalled for a
structural reason, recorded under Dead ends. What remained were two improvements that can be
proved rigorously:

- the time-sharing envelope of the two known schemes, which the problem statement does not
  record;
- a shorter and stronger version of the codex converse.

I also numerically checked whether $q$-ary linear codes with PAM symbol mappings can beat the
envelope. They cannot at the SNRs tested.

Units: nats unless stated. $C(x)=\frac12\ln(1+x)$, $B=1+P$, $f(P)=\frac14\ln(1+2P)$
(decode both), $g(P)=\frac12\ln(\frac12+P)$ (lattice, Nazer–Gastpar).

## Claims

1. **[proved]** (Time-sharing envelope.) For every $P>0$, $C_{\rm comp}(P)\ge \bar R(P)$, where
   $\bar R(P)=f(P)$ for $P\le P_a:=\frac{e-1}2$, $\bar R(P)=\frac{1+2P}{4e}$ for
   $P_a\le P\le P_b:=e-\frac12$, and $\bar R(P)=g(P)$ for $P\ge P_b$. $\bar R$ is the upper
   concave envelope of $\max\{f,g\}$. It strictly exceeds $\max\{f,g\}$ on $(P_a,P_b)$. The
   largest gain is at the crossover $P=\frac32$: $\bar R=\frac1e$ nats $=0.53074$ bits against
   $0.5$ bits.
2. **[proved]** (Low-SNR first order.) $C_{\rm comp}(P)/C(P)\to1$ as $P\to0$, and
   $\frac14\le\liminf_{P\to0}\frac{P/2-C_{\rm comp}(P)}{P^2}\le\limsup_{P\to0}\frac{P/2-C_{\rm comp}(P)}{P^2}\le\frac12$.
   By Claim 5, which is only [sketch], the codex converse and Claim 4 change $C(P)$ only by
   $\Theta(P^3)$, so they do not touch these second-order constants.
3. **[proved]** (Refined deficit lemma.) Let $0<t<1$, $a=1+t$, $b=1-t$, $r=1-b^2$,
   $0\le\zeta<r$, $a^2-\zeta\le b^2B$, and $K=(a^2-\zeta)/(r-\zeta)$. Let $X_1,X_2$ be
   independent random vectors in $\mathbb R^n$, centred, with $E\|X_i\|^2\le nP$. Put
   $e_i=[h(G_B)-h(X_i+Z_i)]/n$ and $V=1+(a^2+b^2)P$. Then
   $$\frac{h(G_V)-h(aX_1+bX_2+Z)}{n}\le e_1+K\,e_2 .$$
   Here $G_v=\mathcal N(0,vI_n)$ and $Z,Z_i\sim G_1$ are independent.
4. **[proved]** (Refined strict converse.) Put
   $L(t)=C\!\left(\frac{a^2P}{1+b^2P}\right)-C\!\left(\frac P{1+P}\right)-Pt^2$. Then every code
   satisfies $I(U;Y^n)/n\le C(P)-\gamma_{\rm new}$, where
   $\gamma_{\rm new}=\sup_{t,\zeta}L(t)/(2+K)$ over admissible $(t,\zeta)$. Hence
   $C_{\rm comp}(P)\le C(P)-\gamma_{\rm new}$. For every admissible $t$ and $\zeta=0$,
   $L/(2+a^2/r)>L/(1+4a^2/r)$, so $\gamma_{\rm new}>\gamma_{\rm codex}$ for every $P>0$.
   Explicitly, $t=\frac16,\ \zeta=0$ at $P=1$ give
   $C_{\rm comp}(1)\le\frac12-\frac{11}{71\ln2}\bigl(\frac12\ln\frac{220}{183}-\frac1{36}\bigr)=0.485629$
   bits. The codex value is $0.495$.
5. **[sketch]** (Low-SNR order of the converses.) $\gamma_{\rm codex}\sim P^3/32$ and
   $\gamma_{\rm new}\sim P^3/8$ as $P\to0$. Numerically, $\gamma/P^3$ is $0.0295$ and $0.116$ at
   $P=0.02$ and still increasing towards these limits.
6. **[heuristic]** (Obstruction.) Any converse that bounds $h(aX_1+bX_2+Z)$ using only the
   scale-1 near-Gaussianity of $X_i+Z_i$ and the cut-set slack needs $a^2\le 1+b^2P$, so
   $t=O(P)$. Such a converse cannot beat order $P^3$. A second-order improvement needs a
   different idea.
7. **[heuristic]** (Discrete linear codes.) Same-code $q$-ary linear codes with uniform PAM
   symbol maps ($q\in\{2,3,5,7,11\}$) do not beat $\bar R$ at any tested $P$. These codes
   achieve $I(U_1\oplus U_2;Y)$; the tested values were $P\in\{0.1,\dots,4\}$.

## Details

**Claim 1.** *Achievability of the mixture.* Split the block into $\lambda n$ and
$(1-\lambda)n$ symbols, with powers $P_1'$ and $P_2'$ such that $\lambda P_1'+(1-\lambda)P_2'\le P$.
The per-codeword power constraint then holds for the concatenated codeword. Split each message
$W_i\in\mathbb F_p^k$ as $(W_i',W_i'')\in\mathbb F_p^{k'}\times\mathbb F_p^{k''}$. The modulo sum
splits componentwise, so the receiver may compute $U'$ on the first segment and $U''$ on the
second. On the first segment use the Gaussian MAC code that decodes both messages
(spherical codebooks, symmetric rate $f(P_1')$). On the second segment use the
Nazer–Gastpar nested-lattice computation code (rate $g(P_2')$, with $p\to\infty$ and
$\log p/n\to0$). The decode-both segment works with messages in $\mathbb F_p^{k'}$ for any $p$.
Both component rates are exactly the ones the problem already takes as achievable. Hence
$\lambda f(P_1')+(1-\lambda)g(P_2')$ is achievable, and so is the upper concave envelope of
$\max\{f,g\}$, which is nondecreasing.

*The envelope.* $f$ and $g$ are strictly concave. Their common tangent touches $f$ at $P_a$
and $g$ at $P_b$, with
$f'(P_a)=\frac1{2(1+2P_a)}=g'(P_b)=\frac1{1+2P_b}$, so $P_b=\frac12+2P_a$. Write $x=1+2P_a$.
Equal intercepts require
$\frac14\ln x-\frac{x-1}{4x}=\frac12\ln x-\frac{x-1/2}{2x}$, that is, $\frac14\ln x=\frac14$.
So $x=e$, $P_a=\frac{e-1}2$ and $P_b=e-\frac12$. The tangent line is
$\frac14+\frac{P-P_a}{2e}=\frac{1+2P}{4e}$, and it passes through $(P_b,\frac12)=(P_b,g(P_b))$.
By strict concavity the line lies strictly above $f$ except at $P_a$ and strictly above $g$
except at $P_b$. Also $f\ge g$ on $[0,\frac32]$ and $g\ge f$ on $[\frac32,\infty)$, with
$\frac32\in(P_a,P_b)$. So the envelope is as stated. At $P=\frac32$ we get
$\frac1e-\frac12\ln2=0.02131$ nats $=0.03074$ bits.

**Claim 2.** Upper bound: $C(P)=\frac P2-\frac{P^2}4+O(P^3)$. Lower bound: $f(P)\le C_{\rm comp}(P)$
with $f(P)=\frac P2-\frac{P^2}2+O(P^3)$.

**Claim 3.** This follows `2026-12-12-codex-new-r1-a.md`, with one change.

1. Let $s=(a^2-\zeta)/b^2\in(0,B]$. Write the reference $G_B$ as $L+N$ with
   $L\sim G_{B-s}$ and $N\sim G_s$ independent.
2. Given the actual $T_2=X_2+Z_2$, draw $L_2$ from the reference conditional law of $L$ given
   $L+N=T_2$. The joint law of $(L_2,T_2)$ then has divergence $nd_2$ from the reference pair,
   where $d_2=D(T_2\|G_B)/n$.
3. Let $c_2=D(L_2\|G_{B-s})/n$. By the chain rule,
   $E\,D(P_{T_2|L_2}\|\mathcal N(L_2,sI))=n(d_2-c_2)$.
4. Conditional Talagrand plus averaging gives a coupling of $T_2$ with $T_2^*=L_2+N_2$, where
   $N_2\sim G_s$ is fresh, such that $E\|T_2-T_2^*\|^2\le 2ns(d_2-c_2)$.
5. Let $A=aX_1+bT_2+G_\zeta$. Then $Y_+:=aX_1+bX_2+Z\overset d=A+G_{r-\zeta}$. Moreover
   $$aX_1+bT_2^*+G_\zeta\overset d= aX_1+bL_2+G_{b^2s+\zeta}=aX_1+aZ_1+bL_2=aT_1+bL_2=:A^* ,$$
   with $T_1$ independent of $L_2$.
6. **The change.** $A^*$ needs no second transport. KL divergence is invariant under scaling,
   and the sum of independent summands is a data-processing image of the pair. Hence
   $$D(A^*\|G_{a^2B}*G_{b^2(B-s)})\le D(T_1\|G_B)+D(L_2\|G_{B-s})=n(d_1+c_2).$$
   The reference variance is $a^2B+b^2(B-s)=V-(r-\zeta)$. The codex attempt instead
   transported $T_1$ to $T_1^*$ as well. That costs a factor $2a^2/r$ on $d_1$ and a further
   factor 2 from $(x+y)^2\le2(x^2+y^2)$.
7. $W_2^2(A,A^*)\le b^2\cdot 2ns(d_2-c_2)=2n(a^2-\zeta)(d_2-c_2)$. The codex step
   "compare $(A^*,A+G)$ to a Gaussian reference, condition on $A^*$, use convexity of
   divergence for Gaussian shifts, drop the first coordinate" gives
   $$D(Y_+\|G_V)\le n(d_1+c_2)+\frac{n(a^2-\zeta)(d_2-c_2)}{r-\zeta}\le n(d_1+Kd_2),$$
   since $K\ge1$ because $a^2>r$.
8. *Power terms.* Write $P_i=E\|X_i\|^2/n$. The deficit equals
   $D(Y_+\|G_V)/n+[a^2(P-P_1)+b^2(P-P_2)]/(2V)$. Also $e_i=d_i+(P-P_i)/(2B)$.
   - From $a^2\le b^2B+\zeta<1+b^2P$ we get $a^2B\le V$, so $a^2/(2V)\le 1/(2B)$.
   - Since $b^2<1\le K$ and $V\ge B$, $b^2/(2V)\le K/(2B)$.

   This proves Claim 3.

**Claim 4.** This is the codex argument with Claim 3 in place of its estimate. Every step below
was re-checked.

1. Let $\delta:=C(P)-I(U;Y)/n$. Since $U\perp W_2$, $I(U;Y)\le I(W_1;Y|W_2)=h(T_1)-h(Z)$.
   Hence $e_1\le\delta$, and likewise $e_2\le\delta$.
2. Let $F(Q)=[h(Q|U)-h(Z)]/n$. Then $F(Y)=[h(Y)-h(Z)-I(U;Y)]/n\le C(2P)-C(P)+\delta$,
   and $C(2P)-C(P)=C(P/(1+P))$.
3. *Midpoint step.* For each $u$, $Y|U=u$ is a finite mixture of unit Gaussians, so
   $y\mapsto\ln p_u(y)+\|y\|^2/2$ is convex (log-sum-exp of affine functions). With
   $Y_\pm=Y\pm t(X_1-X_2)$ and $Y=\frac12(Y_++Y_-)$, Gibbs' inequality and convexity give
   $\frac12[F(Y_+)+F(Y_-)]\le F(Y)+\frac{t^2}{2n}E\|X_1-X_2\|^2\le F(Y)+Pt^2$. This uses
   centred, independent inputs.
4. $nF(Y_+)=I(W_1;Y_+|U)\ge I(W_1;Y_+)=h(Y_+)-h(bX_2+Z)$, because $W_1\perp U$ and
   $(U,W_1)$ determines $(W_1,W_2)$. Also $h(bX_2+Z)\le \frac n2\ln 2\pi e(1+b^2P)$.
5. By Claim 3 for $Y_+$, and with the users exchanged for $Y_-$,
   $C\!\left(\frac{a^2P}{1+b^2P}\right)-\frac{1+K}2(e_1+e_2)\le C\!\left(\frac P{1+P}\right)+\delta+Pt^2$.
   Hence $L\le(2+K)\delta$.
6. Fano's inequality gives $(1-P_e)k\ln p\le I(U;Y^n)+\ln2$, uniformly in $p$ and $k$.

For $\zeta=0$, $2+a^2/r<1+4a^2/r$ because $3a^2>r$. Admissibility ($a^2\le b^2B$) is the same
in both bounds, so the improvement holds pointwise in $t$. At $P=1$, $t=\frac16$: $a^2=\frac{49}{36}$,
$b^2B=\frac{50}{36}$, $r=\frac{11}{36}$, $2+K=\frac{71}{11}$, and
$L=\frac12\ln\frac{220}{183}-\frac1{36}=0.064293$. So $\gamma\ge0.0099609$ nats $=0.014371$ bits.

**Claim 5.** Fix $\zeta=0$ and small $P$.

- Admissibility forces $t\le P/4+O(P^2)$.
- $L(t)=tP+O(t^2P+tP^2)$, and $r=2t+O(t^2)$.
- Codex: $\gamma_{\rm codex}\approx tP\cdot t/2$, maximal at $t=P/4$, giving $P^3/32$.
- New: $\gamma_{\rm new}\approx tP\cdot 2t$, giving $P^3/8$.
- Allowing $\zeta>0$ relaxes admissibility to $t\lesssim P/2$. To first order the optimum is
  still $t=P/4$, because $K\approx 1/(P-2t)$ when $\zeta=4t-P$, and
  $\max_t tP(P-2t)=P^3/8$.

The error terms were not controlled rigorously, hence [sketch]. The numerical optimiser picks
tiny positive $\zeta$ at small $P$, consistent with this. See the table below.

**Claim 6.** Reasoning only.

- The transport converse rebuilds $aX_1+G_{a^2}=aT_1$ from Gaussian noise available in
  $Y_+$. That noise has total variance at most $b^2B+r=1+b^2P$, the Gaussian part of $bT_2$
  plus the leftover noise.
- Using finer-scale Gaussianity of $X_1$ does not help either. By de Bruijn's identity and
  $J(X+G_s)\le n/s$, the scale-$\sigma^2$ deficit is at most $C(P/\sigma^2)-C(P)+\delta$, and
  that bound is attained by Gaussian random codes. The extra cost $\frac P2(4t-P)$ then cancels
  the gain $tP$ for $t>P/4$.
- So the gain is $L=\Theta(tP)=\Theta(P^2)$, and the smoothing variance is $r-\zeta=O(P)$. The
  KL cost factor $K\gtrsim 1/P$ is therefore forced.

**Claim 7.** *Scheme.* Both users use the same random linear code over $\mathbb F_q$ with
independent uniform dithers, followed by a symbol map $\varphi:\mathbb F_q\to\mathbb R$.

*Achievability.* The codeword pair is i.i.d. uniform and independent of the generator matrix.
For every wrong message $m'$, the candidate sum codeword is i.i.d. uniform and independent of
$Y$. The union bound then gives the rate $I(U_1\oplus U_2;Y)$.

*Result.* With uniform PAM, $q\in\{2,3,5,7,11\}$, the best value is always below $\bar R$.
The closest case is BPSK at $P=1.5$: $0.488$ vs $0.531$ bits. Non-uniform and many-to-one
maps were not searched, hence [heuristic].

### Numbers (`claude-opus-5-5-bounds.py`, bits; `codexUB`/`newUB` are optimised over $t$, and over $\zeta$ for `newUB`)

| $P$ | $\max\{f,g\}$ | envelope $\bar R$ | best uniform PAM | codex UB | new UB | cut-set |
|---|---|---|---|---|---|---|
| 0.25 | 0.14624 | 0.14624 | 0.04909 | 0.16060 | 0.15971 | 0.16096 |
| 0.5 | 0.25000 | 0.25000 | 0.13684 | 0.29081 | 0.28720 | 0.29248 |
| 1.0 | 0.39624 | 0.39805 | 0.32525 | 0.49489 | 0.48516 | 0.50000 |
| 1.5 | 0.50000 | 0.53074 | 0.48796 | 0.65379 | 0.64100 | 0.66096 |
| 2.0 | 0.66096 | 0.66342 | 0.61541 | 0.78570 | 0.77387 | 0.79248 |
| 3.0 | 0.90368 | 0.90368 | 0.78391 | 0.99537 | 0.98673 | 1.00000 |

Low-SNR ratios $\gamma/P^3$ in nats, (codex, new): $P=0.2$: (0.0183, 0.0644); $P=0.1$:
(0.0237, 0.0880); $P=0.05$: (0.0271, 0.1043); $P=0.02$: (0.0295, 0.1161).

## Verification

- `python3 attempts/compute-and-forward-mac-capacity/claude-opus-5-5-bounds.py` runs in under a
  second and reproduces the table. It evaluates the bounds by grid search: $t$ on a uniform
  grid, $\zeta$ on 60 points. PAM mutual information is computed by quadrature on $[-30,30]$
  with step $10^{-3}$. A grid search gives a valid upper bound at every grid point, so the
  "new UB" values are rigorous up to floating-point evaluation of elementary functions. The
  closed-form $P=1$ value in Claim 4 needs no search.
- `claude-opus-5-5-lemma-check.py` (seed 20261212) is a scalar ($n=1$) sanity check of
  Claim 3. It is a check, not a proof.
  - 400 random finite-support inputs gave minimum slack $+0.031$.
  - A lattice-like family gave minimum slack $+1.6\times10^{-8}$, attained at nearly Gaussian
    inputs where both sides are about 0. That family used discretised Gaussians on grids of
    spacing $0.3$–$3$, $P\in\{0.25,\dots,4\}$, all admissible $t$, $\zeta=0$.
  - No violation was found.
  - It took a few minutes and was run through the shared slot wrapper.
- I re-derived each step of the codex converse (Claim 4 Details) and found no error. A minor
  point: centring is harmless because everything is translation invariant, and the
  $U$-conditional laws remain finite Gaussian mixtures.
- Lean: this problem has `lean_status: pending` and no frozen `Statement`, so no
  `Solutions/` file is possible. The converse relies on Talagrand's transport inequality and
  differential entropy of mixtures, which are not in `InfoTheory.Bridge`. I did not attempt a
  `PaperProofs` formalisation within this budget.

## Dead ends

- **Second-order converse via the perturbation/transport route** (Claim 6). The obstruction
  is that the Gaussian noise budget forces $t=O(P)$, and then the smoothing loss $1/(r-\zeta)$
  is $\Omega(1/P)$. Replacing transport by the EPI (with any noise split
  $\alpha,1-\alpha$) fails at first order, because the fine-scale deficit
  $C(a^2P/\alpha)-C(P)$ is $\Theta(P)$.
- **Successive-cancellation superposition of a Gaussian decode-both layer and a lattice
  layer.** Lattice first gives $g(P)-\frac14\ln(1+2\beta P)$, decreasing in $\beta$. Gaussian
  first gives $\frac14\ln\frac{1+2P}{1+2Q}+\frac12\ln(\frac12+Q)$, increasing in the lattice
  power $Q$. So layering never beats the endpoints; only time-sharing (Claim 1) helps.
- **"Flash" lattice at low SNR.** $\max_x g(x)/x\approx0.232<\frac12=f'(0)$, so it is useless
  at low SNR.
- **A reported "beyond cut-set" result is not a counterexample.** Chen–Liu
  ([arXiv:1701.07394](https://arxiv.org/abs/1701.07394)) report rates "beyond the cut-set
  bound" for MAC computation. Their users transmit on orthogonal real and imaginary axes of a
  complex channel, and they compare against the per-real-dimension formula (1). That is a
  different model. It does not affect the problem's cut-set bound, which is a valid converse
  (genie $W_2$ plus Fano).

## References

- Prior attempt: `2026-12-12-codex-new-r1-a.md`. It is verified here and refined: Claim 3
  removes its second transport step, and Claim 4 improves its constant.
- B. Nazer, M. Gastpar, "Computation over multiple-access channels," IEEE Trans. Inf. Theory
  53(10), 2007, and "Compute-and-forward," IEEE Trans. Inf. Theory 57(10), 2011
  ([arXiv:0908.2119](https://arxiv.org/abs/0908.2119)). These are the sources of $g(P)$.
- Polyanskiy–Wu, "Wasserstein continuity of entropy and outer bounds for interference
  channels," IEEE Trans. Inf. Theory 62(7), 2016. This is the Gaussian smoothing and transport
  background.
- J. Zhu, M. Gastpar, "Gaussian multiple access via compute-and-forward,"
  IEEE Trans. Inf. Theory 63(5), 2017 ([arXiv:1407.8463](https://arxiv.org/abs/1407.8463)).
  Checked for low-SNR computation results; it concerns MAC capacity, not modulo-sum computation.
- Z. Chen, H. Liu, arXiv:1701.07394 (ISIT 2017 submission). Different model; see Dead ends.
- **Novelty check.** I searched the web for time-sharing / upper concave envelopes of lattice
  computation and decode-both rates, and for strict sub-cut-set computation converses. I also
  read the problem file and the codex attempt's reference list. I found no explicit statement of
  the closed form $\frac{1+2P}{4e}$ or of the improved constant. Claim 1 is elementary, so
  it may well be folklore in the two-way-relay literature. Claim 4 is an incremental
  improvement of an unpublished, unverified attempt. Neither is a publication-grade result on
  its own.
- **Problem-file text that is now outdated.** The stated lower bound
  $\max\{\frac14\log(1+2P),\frac12\log(\frac12+P)\}$ should be its concave envelope (Claim 1).
  The sentence "the low-SNR range $P\le1$ is the most interesting" should note that the first
  order is settled, with $C_{\rm comp}(P)=\frac{P}{2\ln 2}+O(P^2)$ bits; the open question is
  the second-order constant in $[\frac14,\frac12]$ (nats).
