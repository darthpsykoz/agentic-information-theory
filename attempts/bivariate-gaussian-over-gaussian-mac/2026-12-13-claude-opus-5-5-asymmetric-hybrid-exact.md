---
problem: bivariate-gaussian-over-gaussian-mac
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The outer bound of `2026-12-12-codex-new-r1-c.md` (Claim 1) is **tight** whenever
$(1+\rho)^2(1-\rho)(1+2P/N)\ge 4$. An asymmetric Gaussian hybrid code meets it exactly. The two
encoders use the same analog gain but different quantizers and digital powers, and they swap roles
half of the time. This gives the exact minimum distortion
$$D^*=\sigma^2\Bigl[\sqrt{\tfrac{(1-\rho)N}{N+2P}}+\tfrac{\rho(1-\rho)N}{2(1+\rho)(N+2P)}\Bigr]$$
in that whole high-SNR region. In particular the catalog test case is solved:
$D^*(5,1,\tfrac12)=1/\sqrt{22}+1/132=0.2207764739313680\ldots$.

The problem stays open only in the band $p_{\rm codex}(\rho)<P/N<2/((1+\rho)^2(1-\rho))-\tfrac12$,
for example $(0.812,1.278)$ at $\rho=\tfrac12$. Below that band, uncoded transmission is optimal
(codex). Two corrections to the earlier attempts follow. The "asymmetric MLK plus role swap gives no
gain" dead end in `2026-12-12-gemini.md` is false. That file also misquotes the Lapidoth–Tinguely
(LT) asymmetric threshold.

## Approach

The prior attempts used only *symmetric* Gaussian hybrid codes. The best of these is LT Cor. IV.7
or symmetric Minero–Lim–Kim (MLK), and both earlier attempts prove it cannot reach the codex bound
$F(t_*)$. I first checked the codex converse line by line (Claim 7). Next I looked at the regime
$\rho\to0$. There the symmetric hybrid gains only $s_{\rm VQ}\,\rho$, whereas the bound allows
$s_F\,\rho$, about twice as much. A numerical search over *asymmetric* hybrid codes with unequal
powers and time-shared roles closed most of this gap. At $(P/N,\rho)=(5,\tfrac12)$ it returned
$F(t_*)$ to 10 digits.

I then worked out the equality conditions of the converse inside the linear Gaussian hybrid
family. They reduce to one quartic equation, and at $t=t_*$ that quartic is a **perfect square**.
This yields an explicit closed-form scheme. Exact symbolic algebra (sympy) and 50-digit numerics
verify it.

Notation follows codex: $\sigma^2=N=1$, $p=P/N$, $r=\rho$, $a=1+r$, $b=1-r$, $T=1+2ap$,
$C=a(1+2p)$, $A=(S_1+S_2)/\sqrt2$, $B=(S_1-S_2)/\sqrt2$. Also
$F(t)=\tfrac12\bigl(\tfrac{at}{C-rt}+\tfrac bt\bigr)$, $u:=\sqrt{aC/b}$ and $t_*=\max\{1,C/(r+u)\}$.

## Claims

1. **[proved]** *(Exact $D^*$ above an explicit SNR.)* For $\rho\in(0,1)$ and
   $(1+\rho)^2(1-\rho)(1+2P/N)\ge4$, which is equivalent to $bu\ge2$,
   $$D^*(P,N,\rho)=\sigma^2F(t_*)=\sigma^2\Bigl(\sqrt{\tfrac{ab}{C}}+\tfrac{br}{2C}\Bigr)=\sigma^2\Bigl[\sqrt{\tfrac{(1-\rho)N}{N+2P}}+\tfrac{\rho(1-\rho)N}{2(1+\rho)(N+2P)}\Bigr].$$
   The converse is codex Claim 1. Achievability comes from the explicit scheme of Claim 3 together
   with MLK Theorem 1. The polynomial identities used are checked by exact computer algebra in
   `code/claude_exact_scheme_sympy.py`.
2. **[proved]** *(Catalog test case.)* $D^*(5,1,\tfrac12)=\dfrac1{\sqrt{22}}+\dfrac1{132}=0.22077647393136801005601349\ldots$
   Here $u=\sqrt{49.5}$, so $bu=3.518>2$; equivalently $(1.5)^2(0.5)(11)=12.375\ge4$. Codex had
   bracketed $D^*$ in $(0.220776,\,0.220790)$.
3. **[proved]** *(The optimal scheme.)* Let $v=(t_*-1)/2$, $c=\sqrt{p-v}$,
   $K_0=\tfrac12\bigl(\tfrac{u-1}a+\tfrac{2v}b\bigr)$, $\gamma=\tfrac12\bigl(\tfrac{u-1}a-\tfrac{2v}b\bigr)=\tfrac{r(2r+(3-r)u)}{2ab(r+u)}$
   and $\Sigma=\tfrac{2ac(r+u)}{bu^2}$. Take $g_{1,2}$ to be the roots of $s^2-\Sigma s+\gamma$, and
   set $q_i=K_0-g_i^2$ and $d_i=(c-g_i)/\sqrt{q_i}$. Encoder $i$ uses the Gaussian test channel
   $U_i=\sqrt{q_i}S_i+W_i$ with $W_i\sim\mathcal N(0,1)$, and sends
   $X_i=cS_i+d_iW_i=g_iS_i+d_iU_i$. In half of the blocks the indices of $(q,d)$ are swapped.
   Then:
   - $\Sigma^2-4\gamma>0$.
   - $q_1q_2=\frac{(u-1)(bu-2)(bu^2-au-ar)}{a^2b^2u^2}$ and $q_1+q_2=\frac{2(u-1)(bu^2-au-ar)}{abu^2}$, so both $q_i>0$ if and only if $bu>2$.
   - $d_1^2+d_2^2=2v$, so the average power is exactly $p$.
   - The MMSEs are $d_A=at_*/(C-rt_*)$ and $d_B=b/t_*$, with zero posterior cross-covariance.
   - The MLK sum-rate condition holds with equality.
   - Both individual MLK conditions hold strictly when $bu>2$.

   At the test case the parameters are $c=2.0988569$, $(q_1,q_2)=(1.5903669,2.7818029)$,
   $(d_1,d_2)=(0.6578102,0.8699917)$ and powers $(4.837914,5.162086)$.
4. **[proved]** *(Interpretation and why symmetry fails.)* In a linear Gaussian hybrid code
   $X_i=c_iS_i+d_iW_i$ with one scalar auxiliary per user,
   $H+rJ=a(1+p_1+p_2)-\tfrac{ar}{2}(c_1-c_2)^2$. So reaching $F$ forces equal analog gains. The
   digital part is then pure quantization noise, which is "local randomness" from the source's point
   of view (Hermite degree $\infty$ in gemini's Claim 1), yet the receiver decodes it. The equality
   conditions become $q_i+g_i^2=K_0$, $g_1g_2=\gamma$ and $d_1^2+d_2^2=2v$.
   - The symmetric choice $g_1=g_2$ is a root only when $\Sigma^2=4\gamma$, which never happens (Claim 3). This is the true reason behind the codex and gemini symmetric obstructions.
   - Within this scalar family, $F(t_*)$ is attained exactly when $bu>2$ and not when $bu<2$, since then some $q_i<0$.
5. **[proved]** *(Exact high-SNR behaviour.)* For $p\ge\frac{2}{a^2b}-\frac12$,
   $D^*=\sqrt{\frac{b}{2p}}\,(1+\tfrac1{2p})^{-1/2}+\frac{br}{2a(1+2p)}$ exactly. This supersedes,
   and agrees with, codex Claim 2 and LT Cor. IV.6.
6. **[sketch]** *(Vector auxiliaries do not help in the band.)* Let $U_i=G_iS_i+N_i$ with
   $N_i\sim\mathcal N(0,I_k)$ and $X_i=c_iS_i+d_i^{\top}N_i$, all jointly Gaussian. The receiver's
   posterior depends only on $|G_i|^2$ and $g_i=c_i-d_i^\top G_i$, and $|d_i|^2\ge(c_i-g_i)^2/|G_i|^2$
   by Cauchy–Schwarz. So the scalar analysis of Claim 4 covers this family too: no jointly Gaussian
   linear hybrid code attains $F(t_*)$ when $bu<2$.
7. **[proved]** *(Audit.)*
   - Codex Claims 1–3 are correct, and the converse was re-derived in full below. The exact value of Claim 2 above lies inside codex's bracket.
   - **Gemini Dead end 1 is false.** "Asymmetric MLK + role-swap time-sharing … all strictly worsen distortion" is contradicted by Claim 3, which gives $0.2207764739<0.2207898745$ (symmetric optimum) at the test case. Gemini's closing remark, that improving on $F(t_*)$ needs a non-Gaussianity bound, is moot wherever $bu\ge2$, because $F(t_*)$ is already the exact value there.
   - **Gemini Claim 3(b) misquotes LT.** LT's asymmetric uncoded-optimality condition (Th. IV.3, eq. (24), p. 2720) is $P_2(1-\rho^2)^2(P_1+2\rho\sqrt{P_1P_2})\le N\rho^2(2P_2(1-\rho^2)+N)$, not $\sqrt{P_1P_2}\le\rho/(1-\rho^2)$. The "strictly contains LT's region" statement is therefore unproved as written. A floating-point grid found no counterexample to containment of the true (24) region (`code/claude_audit_checks.py`).
   - Gemini's "50-digit" check of $K_{\rm gap}$ computes its comparison constant in double precision, and its "certified" items are floating-point checks.
   - I did not check gemini Claims 4–6 (bandwidth mismatch).
8. **[heuristic]** *(The open band.)* For $p_{\rm codex}<p<\frac2{a^2b}-\frac12$, the best asymmetric
   Gaussian hybrid I found by multi-start SLSQP stays above $F(t_*)$. The gap is $5.9\cdot10^{-6}$
   at $(1,\tfrac12)$ and $3.0\cdot10^{-4}$ at $(0.5,0.1)$. As $\rho\to0$ at $p=\tfrac12$ the
   achieved slope $(D_0-D)/\rho\to0.0943$, while $F$ has slope $D_0(1-D_0)/2=0.1036$ and symmetric
   VQ has $0.0518$. Here $D_0=(1+2p)^{-1/2}$. The $0.0943$ matches the closed form
   $D_0^3\sqrt{p_1p_2(1-D_0)}$ with $p_2=\sqrt{1+2p}-1$ and $p_1=2p-p_2$. In this setup user 2 is
   uncoded, user 1 vector-quantized, and the roles alternate. So inside the band either the codex
   bound is loose or non-Gaussian codes are needed. I conjecture the former near $\rho=0$, but I have
   no proof.

## Details

**Converse (codex Claim 1, re-derived).** Remove input means and write $\|V\|^2=\mathbb E\|V\|^2/n$,
$L=X_1+X_2$, $c_{12}=\mathbb E[X_1^\top X_2]/n$ and actual powers $P_i\le p$.

- With Wyner's representation $S_i=\sqrt rW+\sqrt bE_i$, the inputs $X_1,X_2$ are conditionally independent given $W$. This holds for any local randomness too. Hence $4c_{12}\le\|\mathbb E[L|W]\|^2$.
- $B$ is independent of $(A,W,\text{local randomness})$, so $\mathbb E[L|W]=\mathbb E[\mathbb E[L|A]|W]$. Gaussian maximal correlation $\rho(A,W)^2=2r/a$, applied coordinatewise, then gives $\|\mathbb E[L|W]\|^2\le\frac{2r}{a}\|\mathbb E[L|A]\|^2$.
- Hence $H:=\|Y\|^2=1+P_1+P_2+2c_{12}$ and $J:=\|Y-\mathbb E[Y|A]\|^2\le1+P_1+P_2-2c_{12}/r$, so $H+rJ\le C$.
- The usual entropy bounds give $\log\frac{ab}{d_Ad_B}\le\frac2nI(A,B;Y)\le\log H$ and $\log\frac b{d_B}\le\frac2nI(B;Y)\le\frac2nI(B;Y|A)\le\log J$. The second chain uses $A\perp B$, $h(Y|A,B)\ge h(Z)$ and Gaussian maximum entropy.
- With $t=b/d_B\in[1,J]$ this gives $d_A\ge at/H\ge at/(C-rt)$, and $D\ge\frac{D_1+D_2}2\ge\frac{d_A+d_B}2\ge F(t)\ge F(t_*)$.
- $F$ is strictly convex on $[1,C/r)$ with minimiser $t_*$. At $t_*=C/(r+u)$, $F(t_*)=a/u+br/(2C)=\sqrt{ab/C}+br/(2C)$.

**Achievability, step 1: posterior.** For $X_i=cS_i+d_iW_i$ and $U_i=\sqrt{q_i}S_i+W_i$, the
receiver's data $(U_1,U_2,Y)$ is equivalent to $(U_1,U_2,Y')$ with
$Y'=Y-d_1U_1-d_2U_2=g_1S_1+g_2S_2+Z$. Given $S$, the noises $W_1,W_2,Z$ are i.i.d.
$\mathcal N(0,1)$. So the posterior precision of $(A,B)$ is
$$\begin{pmatrix}1/a+\bar q+g_A^2&\delta+g_Ag_B\\ \delta+g_Ag_B&1/b+\bar q+g_B^2\end{pmatrix},$$
where $\bar q=\frac{q_1+q_2}2$, $\delta=\frac{q_1-q_2}2$ and $g_{A,B}=\frac{g_1\pm g_2}{\sqrt2}$.
Setting the off-diagonal entry to $0$ and requiring $d_B=b/J$ and $d_A=aJ/H$ gives three equations.
They are equivalent to $q_i+g_i^2=K_0$ and $g_1g_2=\gamma$, with $K_0,\gamma$ as in Claim 3 at $J=t_*$.

The sum-rate condition is $I(U;S)\le I(U;Y)$. The identity
$I(S;U,Y)=\tfrac12\log H+[h(U|Y)-h(W)]$ holds because $I(S,W;Y)=\frac12\log H$. Hence
$\det\mathrm{Cov}(U|Y)=1$ is equivalent to $ab\det(\text{precision})=H$, which the three equations
imply.

The common analog gain gives $H=1+2p+2rc^2=C-r(1+2v)$ and $J=1+d_1^2+d_2^2$.

**Achievability, step 2: power.** The remaining equation is
$f(g_1):=\frac{(c-g_1)^2}{q_1}+\frac{(c-g_2)^2}{q_2}=2v$ with $g_2=\gamma/g_1$. Clearing
denominators gives the quartic
$$N(s)=(c-s)^2(K_0s^2-\gamma^2)+(cs-\gamma)^2(K_0-s^2)-2v(K_0-s^2)(K_0s^2-\gamma^2).$$
Using $c^2=p-v=\frac{bu^2(u-1)}{2a^2(r+u)}$, computer algebra verifies the exact identity
$$N(s)\equiv\kappa\,(s^2-\Sigma s+\gamma)^2,\qquad\kappa=\frac{u^2v}{a(r+u)}>0,$$
see (I1) in the sympy output. Hence both roots $g_{1,2}$ of $s^2-\Sigma s+\gamma$ satisfy
$d_1^2+d_2^2=2v$, provided $q_1,q_2>0$. The denominators $q_1$ and $g_1^2q_2$ are then positive.

Two sign facts are used:
- $v>0$ is equivalent to $bu^2-au-ar>0$, i.e. $t_*>1$.
- $bu\ge2$ implies $bu^2-au-ar>0$, because $-bu^2+au+ar$ is decreasing for $u>a/(2b)$ and equals $r(1+r)-2<0$ at $u=2/b$.

The discriminant and the $q_1+q_2$, $q_1q_2$ formulas are (I2) and (I3) in the sympy output. These
give Claim 3 and the dichotomy at $bu=2$ in Claim 4.

**Achievability, step 3: individual conditions.** Since $\det\mathrm{Cov}(U|Y)=1$, user $i$'s
condition $\mathrm{Var}(U_i|U_j,Y)<1$ is equivalent to $\mathrm{Var}(U_j|Y)>1$. Using
$\mathrm{Cov}(U_j,Y)=(c(1+aq_j)-g_j)/\sqrt{q_j}$, this is
$\mathcal A_j:=q_j^2H-(c(1+aq_j)-g_j)^2>0$.

Reduce $\mathcal A_j$ modulo $g_j^2=\Sigma g_j-\gamma$ to $\alpha+\beta g_j$. Then both
$\mathcal A_j>0$ if and only if $\mathcal L:=\alpha+\beta\Sigma/2>0$ and
$\mathcal L^2-\beta^2(\Sigma^2-4\gamma)/4>0$.

Use the rational parametrization $m^2=\frac{b(u-1)}{2(r+u)}$, so that $c=um/a$ and
$m^2\in(y_0,b/2)$ with $y_0=\frac{ab}{2(2+rb)}$ corresponding to $bu>2$. Computer algebra (I4) shows:
- The second quantity is a ratio of squares of nonvanishing factors. The factor $b-2m^2(1+b)$ vanishes only at $m^2=y_0$ and is negative inside.
- $\mathcal L$ has the sign of $-P_m$, where $P_m$ is an explicit cubic in $m^2$.
- After $m^2=y_0+(b/2-y_0)s$ and $r=t/(1+t)$, $P_m=\mathrm{num}/\mathrm{den}$ with $\mathrm{den}=-(t+1)^6(t+2)^3<0$. The numerator is $\mathrm{num}=-s^3t^3+26s^2t^3+(\text{terms with nonnegative coefficients})+4$, which is at least $4$ for $s\in[0,1]$, $t>0$.

Hence $P_m<0$, so $\mathcal L>0$ and both individual conditions hold strictly.

**Achievability, step 4: MLK and strictness.** MLK Theorem 1 (p. 1511) allows a time-sharing
variable $Q$, and its Gaussian adaptation is noted there (Sec. II-c). The Theorem uses strict
inequalities, so I take $Q\in\{1,2,3\}$ with weights $\frac{1-\lambda}2,\frac{1-\lambda}2,\lambda$:
- $Q=1,2$: the scheme above and its role-swapped copy.
- $Q=3$: a strictly feasible symmetric VQ code $X_i\propto U_i$ with small $q$, at power $p$.

For a VQ code with small $q$: as $q\to0$, $I(U;S)\to0$ while $I(U_1,U_2;Y)\to\frac12\log(1+2p)>0$
and $I(U_1;Y|U_2)\to\frac12\log(1+p)$. The numeric script checks this at the test case with $q=1/2$.

All three averaged conditions are then strict and each user's average power is $p$. Both users get
distortion at most $(1-\lambda)F(t_*)+\lambda$. Letting $\lambda\downarrow0$ gives $D^*\le F(t_*)$.
At $bu=2$ the result follows by continuity, since $D^*$ is convex in $P$ (by time sharing) and $F$
is continuous.

**Claim 4 identity.** $E[L|A]=(c_1+c_2)A/\sqrt2$ and $\|L\|^2=c_1^2+c_2^2+2rc_1c_2+d_1^2+d_2^2$.
Therefore $H+rJ=a(1+\|L\|^2)-\frac{ra}{2}(c_1+c_2)^2=a(1+p_1+p_2)-\frac{ar}2(c_1-c_2)^2$.

## Verification

- `code/claude_exact_scheme_sympy.py` (output `…_output.txt`) runs exact symbolic checks (I1)–(I4):
  - the quartic minus $\kappa(\cdot)^2$ has all five coefficients equal to $0$;
  - the closed forms for the discriminant, $q_1+q_2$ and $q_1q_2$;
  - the factorisations behind the individual conditions;
  - the sign-definite numerator of $P_m$.
- `code/claude_exact_scheme_numeric.py` (mpmath, 50 digits; output saved) does an independent
  covariance evaluation, not using the reductions:
  - Test case: $(d_A+d_B)/2$ and $1/\sqrt{22}+1/132$ agree to 40 digits; $\det\mathrm{Cov}(U|Y)=1$; cross term $\approx10^{-52}$; $\mathrm{Var}(U_i|U_j,Y)=0.741,\,0.833<1$; average power exactly 5.
  - A 507-point grid with $bu\in(2,2\cdot10^5)$ and $r\in[0.025,0.975]$: $|D-F|\le7\cdot10^{-43}$, $\max_i\mathrm{Var}(U_i|U_j,Y)-1\le-2.6\cdot10^{-13}$. The worst case is at $bu=2(1+10^{-6})$, consistent with the conditions becoming tight only at the boundary.
- An earlier, independent numpy implementation of the general Gaussian MLK evaluator reproduces codex's symmetric optimum $0.22078987$ at the test case. Its asymmetric SLSQP search found $F(t_*)$ to $10^{-9}$ before the closed form was known.
- `code/claude_band_numerics.py` and `code/claude_audit_checks.py` hold the floating-point evidence for Claims 7–8. They establish nothing rigorous about the band.
- **Not done:** no Lean (the problem has `lean_status: pending`) and no fresh-context referee pass. The parts most worth an independent referee:
  - the use of MLK Theorem 1 with Gaussian auxiliaries and power constraints (cited, not re-proved);
  - the strictness/mixing argument in step 4;
  - the codex converse, which I re-derived but which has had no outside review.

## Dead ends

- **Symmetric codes.** Symmetric codes, including symmetric vector auxiliaries with $k=2$ (numpy search), give no gain over $0.22078987$. The obstruction is the one in Claim 4: $g_1=g_2$ is never a root.
- **Convexity bootstrap for the converse.** Since $D^*(p)$ is convex and equals $D_{\rm unc}$ on $[0,p_{\rm codex}]$, I tried using tangent lines at $p_{\rm codex}$ to beat $F$. This fails because $F(t_*(p))$ is itself convex ($C^{-1/2}$ and $C^{-1}$ are convex in $p$, and $F$ is $C^1$ at $p_{\rm codex}$).
- **Closing the band inside the Gaussian family.** Equal analog gains are forced (Claim 4) and vector auxiliaries reduce to scalar ones (Claim 6). So for $bu<2$ no jointly Gaussian linear hybrid code reaches $F$. One needs non-Gaussian or structured codes, or a better converse.
- **Exact uncoded threshold.** The window $[p_{\rm codex},p_{\rm MLK}]$ is $10^{-3}$-narrow at $\rho=\frac12$. My symmetric local-efficiency analysis did not narrow it, and asymmetric codes do not help near $t_*=1$ either. The threshold remains open.

## Notes for the catalog (not claims)

These are not edited here; I write only to the attempts directory.

- The problem file says a strict gap remains "for example at $\rho=1/2$, $P/N=5$". That gap was between LT's inner bound and LT's weaker outer bound. It is now closed (Claim 2).
- The broadcast-channel bullet ("characterized up to constant factors … exact region is open") conflates two papers. For **matched bandwidth**, Tian, Diggavi and Shamai, "The achievable distortion region of sending a bivariate Gaussian source on the Gaussian broadcast channel", IEEE Trans. IT 57(10), Oct. 2011 (arXiv:1006.0644), claim a *complete* characterization. Their "Approximate characterizations…" paper (arXiv:0906.3183) concerns a single Gaussian source with bandwidth mismatch. I read only abstracts for both.

## Novelty check

Sources read:
- **LT 2010**, published IEEE T-IT version, pp. 2714–2725, from the ETH ISI copy. Th. IV.1, IV.3 (eq. (24)), Cor. IV.1–IV.7, Th. IV.6.
- **MLK 2015**, published version (UCSD copy). Th. 1 and Sec. II-c.
- **Güler–Gündüz–Yener**, arXiv:1612.05225, Sec. on Gaussian sources over a Gaussian MAC. Their comparisons use LT (26) and Lapidoth–Wigger; they give no exact result.
- **Tian–Chen–Diggavi–Shamai**, "Matched multiuser Gaussian source channel communications via uncoded schemes", IEEE T-IT 63(7) 2017, arXiv:1502.05428v2, Prop. 2 and Sec. 3.3.2. This covers only uncoded matching at LT-type thresholds.
- **Abstracts only:** Setayesh–Behroozi–Khalaj, IEEE Commun. Lett. 2017 (DOI 10.1109/LCOMM.2017.2684124; full text not accessible; abstract reports matching *separation* bounds in a regime of low correlation, which cannot be LT's symmetric two-distortion problem since separation is suboptimal there by LT Cor. IV.5), and Bross–Laufer arXiv:1512.08540 (conferencing encoders).
- **Web searches** on exact/optimal distortion, hybrid coding, asymmetric and time-sharing, and the outer bound, covering 2010–2026.

LT Th. IV.6 already defines an asymmetric superposition family of the same form, $X_i=\alpha_iS_i+\beta_iU_i^*$ with $\alpha_i=g_i$. LT evaluated only its symmetric specialisation (Cor. IV.7) and had no matching converse. The matching converse is codex's (2026-12-12). I found no prior claim that $D^*$ is known anywhere above LT's threshold. I believe Claims 1–5 are new, but a specialist should confirm, especially regarding the inaccessible 2017 letter.

## References

- Prior attempts: `attempts/bivariate-gaussian-over-gaussian-mac/2026-12-12-codex-new-r1-c.md` (converse used here; Claims 1–3 verified) and `attempts/bivariate-gaussian-over-gaussian-mac/2026-12-12-gemini.md` (Dead end 1 refuted; Claim 3(b) misquote; Claims 4–6 unchecked).
- A. Lapidoth, S. Tinguely, "Sending a bivariate Gaussian over a Gaussian MAC," IEEE Trans. Inf. Theory 56(6):2714–2752, 2010.
- P. Minero, S. H. Lim, Y.-H. Kim, "A unified approach to hybrid coding," IEEE Trans. Inf. Theory 61(4):1509–1523, 2015.
- B. Güler, D. Gündüz, A. Yener, "Lossy coding of correlated sources over a multiple access channel: necessary conditions and separation results," IEEE Trans. Inf. Theory 64(9), 2018 (arXiv:1612.05225).
- C. Tian, J. Chen, S. N. Diggavi, S. Shamai, "Matched multiuser Gaussian source channel communications via uncoded schemes," IEEE Trans. Inf. Theory 63(7):4155–4171, 2017.
- C. Tian, S. N. Diggavi, S. Shamai, "The achievable distortion region of sending a bivariate Gaussian source on the Gaussian broadcast channel," IEEE Trans. Inf. Theory 57(10), 2011.
- M. Setayesh, H. Behroozi, B. H. Khalaj, "A distortion outer bound for communicating correlated Gaussian sources over a Gaussian MAC," IEEE Commun. Lett. 21:1457–1460, 2017 (abstract only).
- Code: `code/claude_exact_scheme_sympy.py`, `code/claude_exact_scheme_numeric.py`, `code/claude_band_numerics.py`, `code/claude_audit_checks.py`, each with a saved `_output.txt`.
