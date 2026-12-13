---
problem: gaussian-primitive-relay-finite-snr
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

I audited both earlier attempts line by line and found no fatal error in either strict converse.
I then make two exact refinements to the contradiction argument shared by
`2026-12-12-codex-new-r1-e.md` and `2026-12-12-gemini.md`:

- (R1) the shift observation costs at most $\tfrac12\ln(1+wS_{12}/(1+S_{12}))$, not $\tfrac12\ln(1+wS_{12})$;
- (R2) both perturbations in the trial decoder are exactly orthogonal to every $(X,J,A)$-measurable vector.

With these, the simple "$T$-only" argument works on the whole non-decode-and-forward region. No
projection, smoothing or EPI step is needed. The certified margins below EGN grow by large factors:
at the benchmark $(1,1,1/2)$ I certify, in rigorous interval arithmetic,
$C \le C_{\mathrm{EGN}} - 3.43\times10^{-5}$ bits ($\approx 0.707484$), 70 times Gemini's margin.
At other points the gain is $10^{6}$ to $10^{8}$-fold. On the achievability side I evaluate El Gamal–Gohari–Nair's
randomized power control (on/off) scheme at the benchmark and certify $R \ge 0.632871$ bits, above
$R_{\mathrm{CF}} = 0.631517$. The capacity at the benchmark is therefore pinned to
$[0.632871,\ 0.707485]$ bits (converse unrefereed). The exact capacity remains open.

## Approach

Research priority 1 was to resolve the benchmark. I first checked whether the existing converse
machinery could be pushed to a macroscopic gap. It cannot. Every route through "near-equality
in EGN implies near-Gaussian structure" loses a square root: KL $\kappa$ becomes an $L^2$ error
$O(\sqrt\kappa)$, which becomes a rate loss $O(\sqrt\kappa)$. See Dead end 4. So I went for the most
consequential tractable result: removing the dominant slack in the existing argument, which
simplifies the universal theorem and gives larger certified margins everywhere. I also
established the best certified achievable rate at the benchmark. Prior constructions were
checked numerically for the achievable side; see Dead ends 1–3.

Notation follows `2026-12-12-gemini.md`. Use nats, $i=I/n$, $h_n = h/n$,
$\langle U,V\rangle = \mathbb E[U^{\mathsf T}V]/n$ and $\|U\|_2^2 = \langle U,U\rangle$. The normalized model is
$Z=\sqrt{S_{12}}X+N$ (relay) and $Y=\sqrt{S_{13}}X+N'$ (destination), with $\|X\|\le\sqrt n$ a.s.,
$J=f(Z)$, $H_n(J)\le c_0=\tfrac12\ln(1+S_{23})$ and $M_0:=S_{13}+S_{23}+S_{13}S_{23}$.
Also $a=(M_0+S_{12}S_{23})/(M_0(1+S_{23}))$ and $e^{2b}=a(1+S_{13})(1+S_{23})$, with $b=C_{\mathrm{EGN}}\ln2$.
Write $S=(X,J)$ and $A=A_t=\sqrt tZ+G_0$. Then $M=\mathbb E[Z|S,A]$, $\sigma^2=m(t)=\|Z-M\|_2^2$,
$L(t)=2i(Z;A_t|S)$, $d=e^{-2H_n(J|X)}$, and $\sqrt k=\sup\langle Z,G\rangle$ over standard Gaussians $G\perp S$.
Finally $\kappa(t)=\tfrac1n\mathbb E\,D(P_{Z|S,A_t}\,\|\,\mathcal N(M,\sigma^2 I))=\tfrac12\ln(m e^{L}/d)$.

## Claims

1. **[proved]** *(Audit.)* I re-derived every step of Claim 1 of `2026-12-12-codex-new-r1-e.md`
   and found no mathematical error. The same holds for Claim 2 of `2026-12-12-gemini.md`
   (transport–I-MMSE integral inequality $k-d\ge\int_0^T m(m-de^{-L})\,dt$), its general BWO
   parameterization, its $B\leftrightarrow B^*$ coupling, and its Case A/Case B arguments. I re-ran
   Gemini's script and all its assertions pass. The issues I record are listed under Verification (a)–(e).
   None invalidates a theorem, but two of them change what Gemini presents as intrinsic obstructions.
2. **[proved]** *(R1: cost of the shift observation.)* Let $B=Z+w\sqrt{S_{12}}X+\sqrt w\,G_3$ with fresh
   $G_3$. Then $i(X;A,B\mid J)\le i(X;Z\mid J)+\tfrac12\ln\!\big(1+\tfrac{wS_{12}}{1+S_{12}}\big)$.
3. **[proved]** *(R2: exact orthogonality.)* Let $q=\sigma^2+w$, $D=M-\sigma^2\sqrt{S_{12}}X$ and
   $\widehat D=\tfrac qw(\mathbb E[Z|B,J,A]-\tfrac{\sigma^2}{q}B)$. Let $B^*$ be any coupling of
   $B$ with $\mathcal N(M+w\sqrt{S_{12}}X,qI)$ given $(S,A)$. Then
   $\mathbb E[\widehat D-D\mid S,A]=0$ and $\mathbb E[B-B^*\mid S,A]=0$. In particular
   $\langle X,\widehat D-D\rangle=\langle X,B-B^*\rangle=0$. Consequently the trial-decoder
   loss is at most $\sqrt{2S_{12}\,q\,(1+\sigma^2/w)\,\kappa}$, replacing $\sqrt{2S_{12}q(1+4\sigma^2/w)\kappa}$
   in Gemini's (3).
4. **[proved]** *(Per-$t$ test.)* Suppose some code satisfies $i(X;Y,J)\ge b-\epsilon$. Then for every $t\ge0$ and $w>0$,
   with $\sigma^2=m(t)$ and $q=\sigma^2+w$,
   $$\tfrac12\ln\!\big(1+\min(qS_{12},S_{13})\big)-U_0-\tfrac12\ln\!\big(1+\tfrac{wS_{12}}{1+S_{12}}\big)\ \le\ 2\epsilon+\tfrac12\ln\tfrac{k_{\max}}{a}+\sqrt{2S_{12}q(1+\sigma^2/w)\kappa(t)},$$
   where $U_0=\tfrac12\ln\frac{1+S_{12}}{a(1+S_{23})}$ and $k_{\max}(\epsilon)\downarrow a$ is the BWO bound on $k$.
5. **[proved]** *(Universal strictness, simplified proof.)* For every $(S_{12},S_{13},C_0)\in(0,\infty)^3$ with
   $S_{12}<M_0$, $C(W_{\mathrm{GP}})<C_{\mathrm{EGN}}^{\mathrm{GP}}$ under the per-codeword power constraint.
   The asymptotic slack of the test in Claim 4 is
   $$\Delta^*=\max_{w\ge0}\Big[\tfrac12\ln(1+\min((a+w)S_{12},S_{13}))-\tfrac12\ln\big(1+\tfrac{wS_{12}}{1+S_{12}}\big)\Big]-U_0>0.$$
   When $aS_{12}<S_{13}$ this equals Gemini's $\Delta_{\mathrm{gap}}=\tfrac12\ln\big(1+\tfrac{S_{12}S_{23}(1+S_{12})}{M_0(1+S_{23})(1+S_{13}+(1-a)S_{12})}\big)$,
   attained at $w=S_{13}/S_{12}-a$. Otherwise it is $\tfrac12\ln\big(1+\tfrac{S_{13}(M_0-S_{12})}{M_0(1+S_{12})}\big)$.
   Gemini's projection, smoothing and EPI machinery (its Case B) is not needed.
6. **[proved]** *(Certified margins; finite computation in outward-rounded interval arithmetic.)*
   $C(W_{\mathrm{GP}})\le C^{\mathrm{GP}}_{\mathrm{EGN}}-\epsilon/\ln 2$ bits with the following $\epsilon$ (nats).
   Bit values are $\epsilon/\ln 2$. Gemini's $\epsilon$ is shown for comparison.

   | $(S_{12},S_{13},S_{23})$ | $C_{\mathrm{EGN}}$ (bits) | certified $\epsilon$ (nats) | in bits | Gemini $\epsilon$ (nats) | factor |
   |---|---|---|---|---|---|
   | $(1,1,1)$ benchmark | 0.7075187 | $2.38\times10^{-5}$ | $3.43\times10^{-5}$ | $3.4\times10^{-7}$ | 70 |
   | $(0.5,0.5,0.5)$ | 0.4239985 | $3.18\times10^{-5}$ | $4.59\times10^{-5}$ | $6.4\times10^{-10}$ | $5\times10^{4}$ |
   | $(2,2,2)$ | 1.0849625 | $9.51\times10^{-6}$ | $1.37\times10^{-5}$ | $6.9\times10^{-12}$ | $1.4\times10^{6}$ |
   | $(3,3,3)$ | 1.3390360 | $4.11\times10^{-6}$ | $5.93\times10^{-6}$ | $8.0\times10^{-13}$ | $5\times10^{6}$ |
   | $(10,10,10)$ | 2.1669504 | $1.26\times10^{-7}$ | $1.82\times10^{-7}$ | $3.6\times10^{-16}$ | $3.5\times10^{8}$ |
   | $(1,1,5)$ | 0.7702842 | $1.9\times10^{-6}$ | $2.74\times10^{-6}$ | $4.7\times10^{-13}$ | $4\times10^{6}$ |
   | $(1,2,1)$ | 0.9239985 | $2.1\times10^{-6}$ | $3.03\times10^{-6}$ | $5.2\times10^{-14}$ | $4\times10^{7}$ |
   | $(2,1,1)$ | 0.8684828 | $5.39\times10^{-6}$ | $7.78\times10^{-6}$ | $9.0\times10^{-8}$ | 60 |
   | $(1,0.5,1)$ | 0.5849625 | $1.43\times10^{-5}$ | $2.06\times10^{-5}$ | $3.7\times10^{-7}$ | 39 |

   At the benchmark this gives $C(W_{\mathrm{GP}}(1,1,\tfrac12))\le 0.7074845$ bits.
7. **[sketch]** *(Achievability of the on/off randomized-power-control rate.)* Let
   $Q\sim\mathrm{Bern}(p)$, with $X|_{Q=1}\sim\mathcal N(0,P/p)$ and $X|_{Q=0}=0$. The relay decodes the $Q^n$-codeword
   and compresses $Y_r$ in on-slots only, with $V=Y_r+W$, $W\sim\mathcal N(0,s^2)$. The destination
   decodes $Q^n$ from $Y_1^n$, then performs CF given $Q^n$. This achieves
   $$R=I(Q;Y_1)+\min\{p\,I(X;Y_1,V|Q{=}1),\ C_0+p[I(X;Y_1|Q{=}1)-I(Y_r;V|X,Y_1,Q{=}1)]\}$$
   whenever $I(Q;Y_1)\le I(Q;Y_r)$, which is true with equality at $S_{12}=S_{13}$. This is the special case $U=Q$ of
   Cover–El Gamal Theorem 7, i.e. El Gamal–Gohari–Nair's "Gaussian inputs with randomized power control"
   bound (their (16), binary $Q$). Superposition plus CF with a commonly known time-sharing sequence is
   standard, but I did not write out the full coding proof.
8. **[proved]** *(Certified value at the benchmark.)* At $S_{12}=S_{13}=1$, $C_0=\tfrac12$ bit,
   $p=0.8515$, $s^2=1.2252$, the expression of Claim 7 is $\ge 0.632871$ bits, exceeding $R_{\mathrm{CF}}\le0.631518$ by
   $\ge1.354\times10^{-3}$ bits. This is an interval-arithmetic computation, with $I(Q;Y_1)$ lower-bounded by data
   processing onto $560$ bins of $|Y_1|$. Combined with Claims 6–7, the benchmark capacity lies in
   $[0.632871,\ 0.707485]$ bits.
9. **[heuristic]** *(Numerical search, not a certificate.)* At the benchmark none of the following improves on
   the on/off scheme by more than $10^{-5}$ bits: 2-D power/relay-rate time-sharing of Gaussian CF
   (gives exactly $R_{\mathrm{CF}}$); $K=3$ power levels; nonzero conditional means; plain CF with an on/off
   input when the relay does not decode $Q$. Minimax time-sharing of on/off configurations gives
   $\approx0.632888$ bits.

## Details

**Claim 2 (R1).** The pair $(J,A)$ is generated from $Z$ and an independent $G_0$, so $I(X;J,A\mid Z)=0$ and
$I(X;J,A\mid Z,B)=0$. Hence
$i(X;A,B|J)\le i(X;Z,A,B|J)=i(X;Z|J)+i(X;B|Z,J,A)$, and $I(X;B|Z,J,A)=I(X;B,J,A|Z)=I(X;B|Z)$.
Given $Z$, $B$ is the AWGN observation $\sqrt w(\sqrt{w S_{12}}X+G_3)$ of $X$, so by Gaussian maximum entropy
$i(X;B|Z)\le\tfrac12\ln(1+wS_{12}\,\mathrm{mmse}_n(X|Z))$. Moreover
$\mathrm{mmse}_n(X|Z)\le\min_\lambda\|X-\lambda Z\|_2^2\le\min_\lambda[(1-\lambda\sqrt{S_{12}})^2+\lambda^2]=1/(1+S_{12})$,
using $\langle X,N\rangle=0$ and $\|X\|_2^2\le1$. Gemini and codex used $\mathrm{mmse}\le1$, i.e. the bound
$\tfrac12\ln(1+wS_{12})$. That crude bound is the only reason the "$T$-only" contradiction appeared to fail for large SNR
(Gemini's Claim 1).

**Claim 3 (R2).** As in codex/Gemini, the $z^{\mathsf T}x$ terms cancel in
$\phi(z-\sqrt{S_{12}}x)\,\phi_w(b-z-w\sqrt{S_{12}}x)$, so $Z\perp X\mid(B,J,A)$ and
$\mathbb E[Z|B,J,A]=\mathbb E[Z|X,B,J,A]$. Taking $\mathbb E[\cdot|S,A]$ gives
$\mathbb E[\mathbb E[Z|B,J,A]\mid S,A]=M$, and $\mathbb E[B|S,A]=M+w\sqrt{S_{12}}X$. Therefore
$\mathbb E[\widehat D|S,A]=\tfrac qw\big(M-\tfrac{\sigma^2}{q}(M+w\sqrt{S_{12}}X)\big)=M-\sigma^2\sqrt{S_{12}}X=D$.
The statement for $B-B^*$ holds because both conditional means equal $M+w\sqrt{S_{12}}X$.
In the trial-decoder step ($U=(B^*-D)/\sqrt q$ and $T=(B-\widehat D)/\sqrt q$, as in Gemini), convexity of
$\psi_j$ gives $\tfrac1n\mathbb E[\ell(U)-\ell(T)]\le\sqrt{qS_{12}}\langle\widehat X_T-X,T-U\rangle$. Since
$T-U=((B-B^*)-(\widehat D-D))/\sqrt q$ has zero conditional mean given $(S,A)$ and $X$ is $S$-measurable,
the $X$ term vanishes and
$$\sqrt{S_{12}}\langle\widehat X_T,(B-B^*)-(\widehat D-D)\rangle\le\sqrt{S_{12}}\cdot1\cdot\big(\sqrt{2q\kappa_1}+\sqrt{2\sigma^2q\kappa_2/w}\big)\le\sqrt{2S_{12}q(1+\sigma^2/w)\kappa}.$$
Here $\|\widehat X_T\|_2\le1$ (a convex combination of codewords), and the two $W_2$/posterior bounds and
$\kappa_1+\kappa_2=\kappa$ are exactly Gemini's.

**Claim 4.** Lower bound: $i(X;A,B|J)\ge i(X;T|J)\ge i(X;U|J)-\text{loss}$. Here $U|(X,J)\sim\mathcal N(\sqrt{qS_{12}}X,I)$.
If $qS_{12}\le S_{13}$, monotonicity of the information deficit $\Delta(s)=\tfrac12\ln(1+s)-i(X;\sqrt sX+G|J)$
(I-MMSE with $\mathrm{mmse}(s)\le1/(1+s)$) gives $i(X;U|J)\ge\tfrac12\ln(1+qS_{12})-\Delta(S_{13})$.
If $qS_{12}>S_{13}$, degradedness gives $i(X;U|J)\ge i(X;Y|J)$. In both cases
$i(X;Y|J)\ge\tfrac12\ln(1+S_{13})-\epsilon-\tfrac12\ln(k_{\max}/a)$, from $r=i(X;J)+i(X;Y|J)$ and
$i(X;J)\le c_0+\tfrac12\ln k$. Upper bound: Claim 2 plus $i(X;Z|J)\le U_0+\epsilon$ (Gemini Step 1).
$k_{\max}$ is obtained from the BWO coupling $Y'=\sqrt{S_{13}}X+\rho G+\sqrt{1-\rho^2}G'$ exactly as in Gemini Step 1.
In the certificate the constant $v_0=(\sqrt{S_{13}}-\alpha\sqrt{S_{12}})^2+\alpha^2+1-2\alpha\rho\sqrt a$ is computed
directly, so no identity is assumed: $\sqrt k-\sqrt a\le (v_0-e^{2b-2\epsilon}(1-\rho^2)/(1+S_{12}))/(2\alpha\rho)$.

**Claim 5.** Fix $w$ as in the definition of $\Delta^*$: $w=S_{13}/S_{12}-a>0$ if $aS_{12}<S_{13}$, otherwise small $w>0$
with slack $>\Delta^*/2$. Choose $T>0$ so small that replacing $a$ by any $\sigma^2\in[a e^{-2\epsilon}/(1+T),\,a]$
costs less than $\Delta^*/4$ on the left side of Claim 4. By Gemini's Claim 2, with $e^{-2L}\ge(1+t)^{-2}$, there is
$t^*\in[0,T]$ with $\kappa(t^*)\le(1+T)\delta_{\max}/(2d_{\min}^2T)=O(\epsilon)$. Also
$\sigma^2=m(t^*)\in[d_{\min}/(1+T),\,k_{\max}e^{2\kappa}]$. As $\epsilon\to0$, the right side of Claim 4 is $O(\sqrt\epsilon)$
and the left side is $\ge\Delta^*/4$, a contradiction for small $\epsilon$, uniformly in $n$. Fano's inequality then gives
$C\le C_{\mathrm{EGN}}-\epsilon/\ln2$. The closed forms of $\Delta^*$ follow from Gemini's two exact identities:
$a(M_0+1)-(1+S_{13})-(1-a)S_{12}=\frac{S_{12}S_{23}(1+S_{12})}{M_0(1+S_{23})}$ and
$(1+S_{13})a(1+S_{23})-(1+S_{12})=\frac{S_{13}(M_0-S_{12})}{M_0}$. Gemini's Fraction script verifies both on a
169-point grid, and I checked them by hand. The value $w=S_{13}/S_{12}-a$ is optimal in Case B. Below the cap, the $w$-derivative of the first term is
$\tfrac12S_{12}/(1+aS_{12}+wS_{12})$, which exceeds the derivative $\tfrac12S_{12}/(1+S_{12}+wS_{12})$ of the subtracted
term because $a<1$. So the slack increases up to $(a+w)S_{12}=S_{13}$ and decreases after it.

**Claim 6 (certificate logic).** This follows Gemini's 200-bin scheme, with Claims 2–4 in place of its (1) and (3).
Partition $[0,T_{\max}]$ into bins $[t_i,t_{i+1}]$ ($300$ bins, $t_i=T_{\max}(i/300)^{1.5}$). For each bin:
- certify $L_i^+\ge L(t_{i+1})$ by $L^2/t+d_{\min}e^{-L}>k_{\max}$ (Gemini Claim 2, aux. 3) or $L_i^+=\ln(1+t_{i+1})$;
- set $s_{\mathrm{lo}}=d_{\min}e^{-L_i^+}$ and $s_{\mathrm{hi}}=\min\{1/(1+t_i),\,k_{\max}e^{2\kappa_i}/(1+k_{\max}t_i)\}$;
- check that Claim 4 fails at $(q_{\mathrm{lo}},q_{\mathrm{hi}},\kappa_i)=(s_{\mathrm{lo}}+w_i,s_{\mathrm{hi}}+w_i,\kappa_i)$, so that $\kappa(t)>\kappa_i$ on the bin.

Then $k-d\ge\sum_i(t_{i+1}-t_i)d_{\min}^2e^{-2L_i^+}e^{2\kappa_i}(e^{2\kappa_i}-1)$, and this exceeds
$\delta_{\max}=k_{\max}-d_{\min}$, a contradiction. Floats are used only to choose $(w_i,\kappa_i,L_i^+)$. Every
inequality is re-checked in outward-rounded interval arithmetic (`code/ivdec.py`: stdlib `decimal`, 80 digits;
$+,-,\times,\div$ with directed rounding; $\exp,\ln,\sqrt{}$ widened by $10^{-75}$ relative).
Raw output: `code/converse_certificate_output.txt`. At the benchmark the certified sum is $\ge1.9303\times10^{-4}$,
against $\delta_{\max}\le1.9040\times10^{-4}$.

**Claims 7–8.** All terms except $I(Q;Y_1)$ are closed-form logarithms:
$I(X;Y_1,V|on)=\tfrac12\ln(1+P_1+P_1/(1+s^2))$, $I(X;Y_1|on)=\tfrac12\ln(1+P_1)$,
$I(Y_r;V|X,Y_1,on)=\tfrac12\ln(1+1/s^2)$, with $P_1=1/p$. $I(Q;Y_1)$, between $\mathcal N(0,1)$ and $\mathcal N(0,1+P_1)$,
is lower-bounded by $I(Q;\mathrm{bin}(|Y_1|))$ with bin edges $0,0.025,\dots,14,\infty$. The bin probabilities use a
rigorous positive-term erf series with explicit tail bound, and $\pi$ comes from Machin's formula with alternating-series
enclosure. Result: $I(Q;Y_1)\ge0.0154604$ nats, $pA=0.4232190$, $C_0+pB=0.4232125$, so $R\ge0.6328712$ bits.
The scheme pays the compression cost only in on-slots, and the on/off pattern carries
$I(Q;Y_1)\approx0.0223$ bits. That is why it beats deterministic power control.

## Verification

- Codex and Gemini were audited step by step (see Claim 1 and the error list below). Gemini's embedded script was
  extracted and re-run, and all eleven `[PASS]` lines reproduce in 2 s.
- The two new identities (conditional independence, $\langle X,\widehat D-D\rangle=0$, $\langle X,B-B^*\rangle=0$)
  were checked on a 1-D toy: binary $X$, threshold $J$, $s=1.3$, $t=0.7$, $w=0.25$, $\sigma^2=0.5$, grid quadrature
  (`code/sanity_orthogonality_1d.py`). The results are $|\mathbb E[Z|X,B,J,A]-\mathbb E[Z|B,J,A]|\le2.5\times10^{-14}$,
  $\langle X,\widehat D-D\rangle=-6.7\times10^{-17}$ and $\langle X,B-\mathbb E[B|S,A]\rangle=-4.7\times10^{-18}$. As a control,
  $\langle X,D\rangle=0.57$. This is a sanity check, not part of the proof.
- `python3 code/converse_certificate.py` (≈90 s) reproduces the table of Claim 6. `python3 code/rpc_lower_bound_certificate.py`
  (<1 s) reproduces Claim 8. `python3 code/rpc_search.py` (≈75 s, needs numpy/scipy) reproduces Claim 9.
  Outputs are stored next to the scripts.
- What the computations do **not** establish: the analytic steps (Gemini's Claim 2, the coupling/transport lemmas,
  Fano, and the coding theorem behind Claim 7) are paper proofs, not machine-checked. No Lean.

**Issues found in earlier attempts.**
- (a) `2026-12-12-gemini.md` Claim 1 ("exact failure boundary"; the $T$-only route "fails completely" for
  $S_{12}=S_{13}=S_{23}\ge2$ or $S_{23}\ge1+\sqrt2$) and Approach item 2. These are artifacts of the bound
  $i(X;B|Z,J,A)\le\tfrac12\ln(1+wS_{12})$, not intrinsic. With Claim 2 here the $T$-only route works on the
  entire non-DF region. The algebra in Gemini's Claim 1 is correct for the bound it uses.
- (b) Gemini labels its numerics "50-digit certified" but uses round-to-nearest `Decimal`, not outward rounding.
  The margins ($>10^{-3}$ relative) make this immaterial, but the label overstates. The certificates here use
  genuine interval arithmetic.
- (c) Gemini Claim 3 asserts the explicit benchmark $\epsilon$ also under the average-over-codebook constraint.
  The expurgation lift moves the point to $((1+\eta)S_{12},(1+\eta)S_{13})$, so an explicit $\epsilon$ at exactly the
  benchmark would need certificates on a neighbourhood. That is a minor overclaim; the per-codeword statement (the
  problem's) is unaffected.
- (d) Gemini's Claim 2 proof chooses deterministic Brenier maps conditional on continuous $F_{j-1}$. Randomized conditional
  couplings with independent seeds work equally well (the seeds do not change $M_j$), so the measurable-selection issue is harmless.
- (e) Citation numbering for the EGN Gaussian bound is inconsistent across sources. The problem file says
  "Prop. 5 journal / Prop. 2 arXiv v3", codex says "published Proposition 2, (29)", and the EGN author version of
  *Achievable rates … orthogonal receiver components* cites it as "[EGGN21, Proposition 4]". I did not read the
  published version and could not resolve this.
- I found no error in `2026-12-12-codex-new-r1-e.md`. Its constants
  ($8\sqrt{2a\kappa}<0.0293$, $\tfrac12\ln(14/13)>1/28$) check out.

## Dead ends

1. **Plain CF with on/off input (relay does not decode $Q$).** The optimum is $p\to1$, i.e. plain Gaussian CF
   ($0.6315172$). The gain in $I(Q;Y_1,V)$ never pays for compressing in off-slots. Relay knowledge of $Q$ is essential.
2. **Deterministic 2-D power/relay-rate time-sharing at the benchmark.** No gain (optimizer returns $R_{\mathrm{CF}}$ to
   $10^{-15}$). This is consistent with the problem file's statement that 2-D time-sharing helps only for symmetric
   $S<0.4258$.
3. **Richer randomized power control** ($K=3$ levels, nonzero conditional means). It converges back to on/off
   ($0.6328802$). Time-sharing two on/off configurations gives $\approx0.632888$, only $+8\times10^{-6}$ bits.
4. **Macroscopic converse from the perturbative route.** Even with R1–R2, the first-order term
   $\sqrt{qS_{12}}\langle\widehat X_U,T-U\rangle$ survives. $T-U$ has zero mean given $(S,A)$, but $\widehat X_U$
   depends on the fresh noise $(G_3,G_4)$, which also drives $T-U$, so it is not $(S,A)$-measurable. Bounding the
   remainder $\widehat X_T-\widehat X_U$ to second order needs an operator-norm bound on $\mathrm{Cov}(X|U,J)$, which is
   not uniform in $n$ for codebooks. Hence the loss stays $\Theta(\sqrt\kappa)$ and $\epsilon=O(\Delta^{*2}/C^2)$,
   about $10^{-5}$ nats at the benchmark. Parameter tuning saturates at $\epsilon\approx2.39\times10^{-5}$
   ($T_{\max}\in\{1,2,3\}$ and grid exponents $1.2$–$2$ all give $2.37$–$2.40\times10^{-5}$).
5. **Gemini's D-route (Case B) with R2.** The projection $\Pi_R$ breaks $\mathbb E[\cdot|S,A]=0$, so R2 does not apply there.
   Since R1 makes the D-route unnecessary, I dropped it.

## What remains open

- The exact capacity at any non-DF point. The benchmark interval is now $[0.632871,\ 0.707485]$ bits (the converse
  side is unrefereed).
- **[heuristic]** A macroscopic improvement over EGN probably needs a non-perturbative multi-letter converse.
- A natural sub-question is the first-order value of relay bits as $C_0\to0$ when $S_{12}<S_{13}$. Elementary calculus
  gives a CF slope of $S_{12}/(1+S_{12}+S_{13})$ and an EGN slope of $S_{12}/S_{13}$. Because the input-distribution
  loss is second order, randomized power control does not change the CF slope. Determining the true slope is open.

## Novelty check

Sources checked:
- the two prior attempts;
- the EGN author version of *Achievable rates for the relay channel with orthogonal receiver components*
  (chandra.ie.cuhk.edu.hk/pub/papers/NIT/Prim-Rel-LB.pdf: §3.1, eqs. (15)–(17), Fig. 2 at $S_{13}=0.2$, $S_{23}=0.6$ only);
- arXiv/IEEE abstract metadata for Wu–Barnes–Özgür (T-IT 65(1):255–275, 2019, arXiv:1701.02043) and
  Bai–Wu–Özgür (T-IT 69(4):2059–, 2023, arXiv:2008.10249);
- web searches: "Gaussian primitive relay channel upper bound strictly tighter than Wu Barnes Özgür";
  "primitive relay channel Gaussian capacity new upper bound 2024 2025 arXiv orthogonal receiver components";
  Bai–Wu–Özgür title.

I found no published strict improvement over $C_{\mathrm{EGN}}^{\mathrm{GP}}$ and no published evaluation of the
randomized-power-control rate at $(1,1,\tfrac12)$. R1 and R2 are new relative to the two (unrefereed) repo attempts;
they are elementary, and I make no priority claim beyond this file. Claim 8 only evaluates a known EGN bound at a new point.

## References

- Prior attempts: `attempts/gaussian-primitive-relay-finite-snr/2026-12-12-codex-new-r1-e.md` (benchmark converse,
  $\epsilon=10^{-18}$) and `attempts/gaussian-primitive-relay-finite-snr/2026-12-12-gemini.md` (Claim 2 integral inequality,
  $B\leftrightarrow B^*$ coupling, universal claim, $\epsilon=3.4\times10^{-7}$).
- T. M. Cover and A. El Gamal, "Capacity theorems for the relay channel," *IEEE Trans. Inf. Theory*, 25(5), 1979 (Theorem 7).
- X. Wu, L. P. Barnes, A. Özgür, "'The capacity of the relay channel': Solution to Cover's problem in the Gaussian case,"
  *IEEE Trans. Inf. Theory*, 65(1):255–275, 2019.
- A. El Gamal, A. Gohari, C. Nair, "A strengthened cutset upper bound on the capacity of the relay channel and applications,"
  *IEEE Trans. Inf. Theory*, 2022 (arXiv:2101.11139).
- A. El Gamal, A. Gohari, C. Nair, "Achievable rates for the relay channel with orthogonal receiver components"
  (author version read; §3.1 randomized power control).
- Y. Bai, X. Wu, A. Özgür, "Information constrained optimal transport: From Talagrand, to Marton, to Cover,"
  *IEEE Trans. Inf. Theory*, 69(4):2059–, 2023.
- D. Guo, S. Shamai, S. Verdú, "Mutual information and minimum mean-square error in Gaussian channels,"
  *IEEE Trans. Inf. Theory*, 51(4), 2005 (I-MMSE).
- Code: `attempts/gaussian-primitive-relay-finite-snr/code/` contains `ivdec.py`, `converse_certificate.py`,
  `rpc_lower_bound_certificate.py`, `rpc_search.py`, `sanity_orthogonality_1d.py`, and their `*_output.txt` files.
