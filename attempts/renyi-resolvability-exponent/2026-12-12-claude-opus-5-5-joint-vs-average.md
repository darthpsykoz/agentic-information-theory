---
problem: renyi-resolvability-exponent
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The catalog problem mixes up two different random-coding quantities.

- **Joint quantity.** Yu and Tan (2019) and Yu (2024) work with the *joint* (conditional) divergence
  $D_\alpha(P_{Y^n\mathcal C}\|P_Y^{\otimes n}P_{\mathcal C})$, where the codebook expectation sits
  *inside* the logarithm.
- **Average quantity.** The catalog statement asks for $\mathbb E_{\mathcal C}D_\alpha$, where the
  expectation sits outside the logarithm.

The joint version for $\alpha>2$ is already settled by Yu, arXiv:2402.07660v5, Theorem 4. I give a
short one-shot proof of that result. It needs no method of types, holds for arbitrary alphabets, and
gives two-sided bounds whose constants depend only on $\alpha$.

For the literal $\mathbb E_{\mathcal C}D_\alpha$ version, I checked line by line the solution claimed
in `2026-12-12-codex-new-r1-h.md` and found no gap. I add a Gallager-type dual formula for it, a
criterion for when the two exponents coincide, and an explicit channel where the two quantities have
different vanishing thresholds. On that channel, $\mathbb E_{\mathcal C}D_3\to0$ exponentially while
the joint $D_3\to\infty$. The same separation occurs at $\alpha=2$. So "Yu–Tan settled
$\alpha\le2$" holds only for the joint quantity.

## Approach

1. I read the published-version proxies, Yu–Tan arXiv:1707.00810v3 (3 Dec 2018) and Yu
   arXiv:2402.07660v5 (7 Jun 2025), to pin down which quantity each theorem is about.
   - Yu–Tan (13)–(18) define the ensemble measure as $D_{1+s}(P_{Y^n C_n}\|Q_Y^nP_{C_n})$ and note
     that it equals $\mathbb E_{C_n}D_{1+s}$ only at $s=0$, by (15)–(16).
   - Theorem 3, (58)–(59), and Remark 18, (60), concern the joint measure.
   - Yu (2024), Theorem 4, (25), gives the joint exponent for all $q\in[2,\infty)$ whenever it is
     positive. Yu writes that, combined with (26), this "provides a complete characterization" for
     positive orders.
2. For the joint quantity, the pointwise moment $\mathbb E S(y)^p$ of an i.i.d. mean-one average is
   handled by a Rosenthal-type two-sided inequality. The "Gaussian" Rosenthal term turns out to be
   redundant here, because $\mathbb E L=1$ (Hölder).
3. For the average quantity, I re-derived each step of the codex sandwich and then dualised
   its primal formula by minimax.

All logs are base 2 unless stated otherwise. $P=P_X$, $\nu=P_Y^{\otimes n}$, and
$a_r(x)=\sum_yP_Y(y)(W(y|x)/P_Y(y))^r=2^{(r-1)D_r(W_x\|P_Y)}$. Also
$\beta_r=\sum_xP(x)a_r(x)=2^{(r-1)D_r(P_{XY}\|P_X\times P_Y)}$ and
$\gamma(t)=tR-\log\beta_{1+t}$, which is Yu's $\gamma$ written in bits.

## Claims

1. **[proved]** *(One-shot two-sided bound for the joint quantity.)* Let $p\ge2$. Take any input law $P_X$
   and any channel $W$ on standard Borel spaces with $\beta_p<\infty$, and any $M\ge1$. Let
   $\Lambda_M=\mathbb E_{\mathcal C}\int(dQ_{\mathcal C}/dP_Y)^p\,dP_Y=2^{(p-1)D_p(P_{Y\mathcal C}\|P_YP_{\mathcal C})}$
   for $M$ i.i.d. codewords. Then
   $$c'_p\,\Phi_M\le\Lambda_M-1\le C'_p\,\Phi_M,\qquad \Phi_M=\frac{\beta_2-1}{M}+\frac{\beta_p-1}{M^{p-1}},$$
   with constants $0<c'_p\le C'_p<\infty$ that depend only on $p$.
2. **[proved]** *(Corollary: Yu 2024 Thm 4 for arbitrary alphabets.)* Take the i.i.d. product setting with
   $M=\lceil 2^{nR}\rceil$, $\beta_2>1$ and $\beta_p<\infty$.
   - If $R>D_p(P_{XY}\|P_X\times P_Y)$, then
     $\lim_n-\frac1n\log D_p(P_{Y^n\mathcal C}\|P_Y^{\otimes n}P_{\mathcal C})=\min\{\gamma(1),\gamma(p-1)\}=\min_{t\in[1,p-1]}\gamma(t)$.
   - If $R<D_p(P_{XY}\|P_X\times P_Y)$, the joint divergence grows linearly in $n$.

   The finite-alphabet case is Yu 2024 Thm 4. My proof works for any alphabets (for example
   Gaussian channels) and gives non-asymptotic constants. The third Rosenthal branch,
   $\frac p2R-\log\sum_yP_Y(y)g(y)^{p/2}$ with $g(y)=\mathbb E_X[(W(y|X)/P_Y(y))^2]$, is never active.
3. **[proved]** *(Independent check of codex Claim 1.)* I re-derived each step of the sandwich in
   `2026-12-12-codex-new-r1-h.md`:
   $$1\wedge\max_rB_r'\lesssim\mathbb E_{\mathcal C}D_p\lesssim(1+n\log(1/\min P_Y))(1\wedge(B_2+B_p))$$
   I also re-derived the type-class evaluation of $B_r$ and $B_r'$, and found no gap. Hence, for finite
   alphabets, $p>2$ and a nonconstant channel,
   $E_{\rm avg}(R,p):=\lim-\frac1n\log\mathbb E_{\mathcal C}D_p=[\min(F_2,F_p)-R]_+$ for every $R\ge0$.
   This claim is "proved" only in the sense that a second reader verified the argument. It is not
   Lean-checked.
4. **[proved]** *(Dual form.)* For $r\ge1$, with $F_r$ as in the codex file,
   $$F_r-R=\max_{s\in[0,1]}\phi_r(s),\qquad \phi_r(s)=(sr-1)R-\log\sum_xP(x)a_r(x)^s .$$
   Hence
   $$E_{\rm avg}(R,p)=\Bigl[\min_{r\in\{2,p\}}\max_{s\in[0,1]}\Bigl\{(sr-1)R-\log\mathbb E_P2^{s(r-1)D_r(W_X\|P_Y)}\Bigr\}\Bigr]_+ .$$
   Restricting to $s=1$ gives exactly the joint exponent $\min_r\phi_r(1)=\min\{\gamma(1),\gamma(p-1)\}$.
5. **[proved]** *(When the two exponents coincide.)* $E_{\rm avg}\ge E_{\rm joint}$ always.
   - Equality holds whenever $rR\ge\mathbb E_{P^{(r)}}[\log a_r(X)]$ for both $r\in\{2,p\}$, where
     $P^{(r)}\propto Pa_r$.
   - In particular they coincide for all $R$ whenever $a_r$ is constant on $\operatorname{supp}P$.
     This covers, for example, a BSC with uniform input, or any channel whose rows are permutations of
     each other with $P_Y$ uniform.
6. **[proved]** *(Different thresholds, $\alpha=3$.)* Take the binary identity channel with $P=(1/64,63/64)$
   and $p=3$, and let $D_3^\star=\frac12\log_2(64+64/63)\approx3.0114$. For every
   $R\in(2,D_3^\star)$:
   - $\mathbb E_{\mathcal C}D_3\to0$ with exponent at least $R/2-1>0$;
   - the joint $D_3(P_{Y^n\mathcal C}\|P_Y^{\otimes n}P_{\mathcal C})\ge c\,n\to\infty$.

   Numerically, the exact threshold of $\mathbb E_{\mathcal C}D_3$ is about $1.99998$ bits. The two
   exponents differ for $R<\max_r\rho_r\approx3.937$ and agree above it (table below). At the codex
   rate $R=13/4$, the exact values are $E_{\rm avg}=0.92728$ (codex proved only $\ge5/8$) and
   $E_{\rm joint}=0.47728$.
7. **[sketch]** *(Same phenomenon at $\alpha=2$.)* The codex argument specialises verbatim to $p=2$,
   where only $r=2$ occurs and the Taylor remainder is exactly $d^2$. This gives
   $\lim-\frac1n\log\mathbb E_{\mathcal C}D_2=[F_2-R]_+=[\max_{s\in[0,1]}\phi_2(s)]_+$.
   - On the identity example, this exponent is positive for $R>0.8614$, whereas Yu–Tan's joint
     exponent at $\alpha=2$, $\gamma(1)=R-1$, needs $R>1$.
   - So Yu–Tan's Theorem 3 does **not** give the $\mathbb E_{\mathcal C}D_\alpha$ exponent for
     $\alpha\in(1,2]$. The catalog's "What is known" bullet is accurate only for the joint quantity.
8. **[conjectural]** For $\alpha\in(1,2)$, the $\mathbb E_{\mathcal C}D_\alpha$ (average) exponent
   is not determined by any source I read. I expect a truncation argument of the codex type to give
   $[\min_V\{D(V\|P)+[\alpha R-h_\alpha(V)]_+\}-R]_+$-like answers mixed with Yu–Tan's $t\in[\alpha-1,1]$
   optimisation, but I have no proof.

## Details

### Claim 1

Write $L_i=dW_{X_i}/dP_Y$, so $\mathbb E L_i(y)=1$ for $P_Y$-a.e. $y$, because
$\int_B\mathbb EL\,dP_Y=P_Y(B)$. Write $S=M^{-1}\sum_iL_i$ and $f(u)=u^p-1-p(u-1)\ge0$.

**Lemma A.** For $p\ge2$ there are constants $0<c_p\le C_p$ with
$c_p((u-1)^2+|u-1|^p)\le f(u)\le C_p((u-1)^2+|u-1|^p)$ for all $u\ge0$.

*Proof.* The ratio is continuous and positive on $[0,\infty)\setminus\{1\}$, because $f$ is strictly
convex with $f(1)=f'(1)=0$. It tends to $p(p-1)/2$ at $u=1$ and to $1$ at $\infty$. $\square$

By Fubini and $\mathbb ES(y)=1$, $\Lambda_M-1=\int\mathbb E f(S(y))\,dP_Y(y)$. Fix $y$ and set
$\xi_i=L_i(y)-1$, $V=\mathbb E\xi^2=\mathbb EL(y)^2-1$, $m=\mathbb E|\xi|^p$, $v=V/M$, $b=m/M^{p-1}$
and $z=\mathbb ES^p$.

*Lyapunov step.* Hölder with exponents interpolating $1,2,p$ gives
$V^{p-1}\le(\mathbb E|\xi|)^{p-2}m\le2^{p-2}m$, so $v^{p-1}\le2^{p-2}b$.

*Upper bound.* Let $T_k=1+M^{-1}\sum_{i\le k}\xi_i\ge0$ (Doob martingale with $T_M=S$). For $s,s+d\ge0$,
$$(s+d)^p-s^p-ps^{p-1}d\le K_p(s^{p-2}d^2+|d|^p),$$
by Taylor's formula with second derivative $p(p-1)\xi^{p-2}$, $\xi\le s+|d|$. Apply this with
$d=\xi_k/M$, which is independent of $T_{k-1}$ and centred. Then use
$\mathbb ET_{k-1}^{p-2}\le z^{1-2/p}$ (conditional Jensen) and sum over $k$:
$$z-1\le K_p(z^{1-2/p}v+b).$$
- If $z\le2$, then $z-1\le2K_p(v+b)$.
- If $z>2$, then $z/2\le z-1$, so $z\le(4K_pv)^{p/2}$ or $z\le4K_pb$. Moreover
  $v^{p/2}\le v+v^{p-1}\le v+2^{p-2}b$.

In both cases $\mathbb Ef(S(y))=z-1\le C(v+b)$. Integrating gives $\int v=(\beta_2-1)/M$. Lemma A gives
$\int m\le c_p^{-1}\int\mathbb Ef(L)=c_p^{-1}(\beta_p-1)$.

*Lower bound.* By Lemma A, $\mathbb Ef(S)\ge c_p(v+M^{-p}\mathbb E|\sum\xi_i|^p)$.
- Symmetrisation gives $\mathbb E|\sum\varepsilon_i\xi_i|^p\le2^p\mathbb E|\sum\xi_i|^p$ for independent
  centred summands (Ledoux–Talagrand 1991, Lemma 6.3).
- Jensen in the Rademacher signs ($p\ge2$) gives
  $\mathbb E_\varepsilon|\sum\varepsilon_ia_i|^p\ge(\sum a_i^2)^{p/2}\ge\sum|a_i|^p$.

Hence $\mathbb E|\sum\xi_i|^p\ge2^{-p}Mm$ and $\mathbb Ef(S)\ge c_p(v+2^{-p}b)$.

Lemma A gives $\beta_p-1=\int\mathbb Ef(L)\le C_p\int(V+m)$, so
$\int m\ge C_p^{-1}(\beta_p-1)-(\beta_2-1)$. Since $M^{p-1}\ge M$,
$$\Lambda_M-1\ge c_p\big[(1-2^{-p})(\beta_2-1)/M+2^{-p}C_p^{-1}(\beta_p-1)/M^{p-1}\big].\ \square$$

*Why there is no third branch.* Rosenthal's inequality has a third term $(\sum\mathbb E\xi_i^2)^{p/2}$.
After normalisation this is $v^{p/2}\le v+2^{p-2}b$ pointwise, by the Lyapunov step. This step uses
only $\mathbb E|\xi|\le2$, i.e. $\mathbb EL=1$.

### Claim 2

$\beta_r(P^{\otimes n},W^{\otimes n})=\beta_r^n$. If $\beta_2>1$, then $\beta_p\ge\beta_2^{\,p-1}>1$ by
monotonicity of Rényi divergence, and $\beta^n-1\ge\beta^n/2$ for large $n$. Claim 1 gives
$\Lambda-1\asymp\beta_2^n2^{-nR}+\beta_p^n2^{-n(p-1)R}$ up to constants depending only on $p$.

- If both exponents are positive (equivalently $(p-1)R>\log\beta_p$, since
  $\log\beta_p/(p-1)\ge\log\beta_2$), then $D^{\rm joint}=\log\Lambda/(p-1)\sim(\Lambda-1)/((p-1)\ln2)$.
  So the exponent is $\min\{R-\log\beta_2,(p-1)R-\log\beta_p\}=\min\{\gamma(1),\gamma(p-1)\}$.
- If $(p-1)R<\log\beta_p$, then $\Lambda\ge c\,2^{n((\log\beta_p)-(p-1)R)}$.

$\gamma$ is concave, because $t\mapsto\log\beta_{1+t}$ is convex as a log-moment generating function.
So the minimum over $[1,p-1]$ is attained at an endpoint. Remark 18 of Yu–Tan, the upper bound
$\sup_{t\ge1}\gamma(t)$, is therefore loose in general.

### Claim 3 (checks performed on the codex proof)

- **Truncation upper bound.** On bad rows I re-derived all of the following:
  - $\Pr[\text{some bad row}]\le B_2+B_p$;
  - $D_p\le D_\infty\le n\log(1/\min P_Y)$;
  - $\ln z\le z-1$ with $\int T\,d\nu=1$ on the all-good event;
  - the Taylor/Doob increment bound with intermediate $p$-th moments $\le z$;
  - the Hölder step $v^{p-1}\le\mu^{p-2}b$, and $v^{p/2}\le v+b$;
  - $\int v\le B_2$ and $\int b\le B_p$, because $A_r/M^{r-1}=M t_r$ and $t_r\le1$ on good rows;
  - $\int(1-\mu)=\Pr[\text{row bad}]$.
- **Lower bound.**
  - $f(u)\gtrsim|u-1|^r$ for $r\in\{2,p\}$ when $p>2$. The ratio for $r=2$ tends to $\infty$ at
    $\infty$, and the ratio for $r=p$ tends to $\infty$ at $1$.
  - $D_p\ge c(1\wedge\int f(S))$, and the triangle inequality to $S-S'$.
  - Exact symmetry of $g_i$, the Paley–Zygmund constant $1/12$ from $\mathbb EX^4\le3w^2$,
    $(\sum g_i^2)^{r/2}\ge\sum|g_i|^r$, and $1\wedge\sum Z_i\ge1-\prod(1-Z_i)$.
  - Markov plus Hölder against $L^{r-1}$, giving $\|L-L'\|_r\ge\|L\|_r/2$ with probability at
    least $1/2$ when $\|L\|_r\ge4$.
- **Limit.** $A_r=2^{nh_r(V)}$ by tensorisation. Minimisers have $h_r>0$ in the nonconstant case
  (any $V$ with $h_r(V)=0$ costs at least $rR$), so $B_r'$ and $B_r$ share the exponent.
- **Two cosmetic remarks.** The constant in the Taylor bound should read
  $K_p=\frac{p(p-1)}2\max(1,2^{p-3})$. When $p-2<1$ one uses
  $(a+b)^{p-2}\le a^{p-2}+b^{p-2}$. Neither affects the result.

### Claim 4

$[u]_+=\max_{s\in[0,1]}su$, so $F_r=\min_V\max_s\{D(V\|P)+s(rR-h_r(V))\}$. The objective is convex
and continuous in $V$ on a compact simplex and affine in $s$, so Sion's minimax theorem swaps min and
max. The Gibbs variational principle gives $\min_V\{D(V\|P)-s\,h_r(V)\}=-\log\sum_xP(x)a_r(x)^s$.
Hence $F_r=\max_s\{srR-\log\sum_xPa_r^s\}$. $\square$

The script below checks primal $=$ dual numerically, to within $10^{-5}$ (grid error), on four
channels.

### Claim 5

$\phi_r$ is concave, as an affine function minus a log-mgf, with
$\phi_r'(1)=rR-\mathbb E_{P^{(r)}}\log a_r$. If $\phi_r'(1)\ge0$, then $\max_{[0,1]}\phi_r=\phi_r(1)$.

If $a_r\equiv a$ on $\operatorname{supp}P$, then $\phi_r(s)=(sr-1)R-s\log a$ is affine. Its maximum is
at $s=1$, where it equals $\gamma(r-1)$, or at $s=0$, where it equals $-R<0$. In both cases
$[\min_r\max_s\phi_r]_+=[\min_r\phi_r(1)]_+$. $\square$

### Claim 6

Here $a_r(x)=P(x)^{1-r}$.
- *Positive average exponent.* $\phi_2(1)=R-\log2=R-1$ and $\phi_3(1/2)=R/2-\log\sum_xP(x)P(x)^{-1}=R/2-1$.
  By Claims 3–4, $E_{\rm avg}\ge\min(R-1,R/2-1)=R/2-1>0$ for $R>2$.
- *Divergent joint quantity.* $\beta_3=\sum_xP(x)a_3(x)=\sum_x1/P(x)=64+64/63$. For $2R<\log\beta_3$, i.e. $R<D_3^\star$, Claim 1 gives
  $\Lambda\ge c\beta_3^n/M^2\to\infty$ exponentially, so $D_3^{\rm joint}\ge c'n$. The exact identity
  for integer $p=3$ in the codex file,
  $\mathbb E\int S^3d\nu-1=[3(M-1)(2^n-1)+\beta_3^n-1]/M^2$, confirms this directly.
- *Where the exponents coincide.* $\rho_3=\frac13\mathbb E_{P^{(3)}}\log a_3\approx3.937$ and
  $\rho_2=\frac12\mathbb E_{\rm Unif}\log(1/P)\approx1.506$. By Claim 5 the two exponents coincide
  for $R\ge3.937$.

Numerical output (bits; `2026-12-12-claude-opus-5-5-exponents.py`):

| channel, order | threshold of $\mathbb E_{\mathcal C}D_p$ | threshold of joint $D_p$ | $R$ | $E_{\rm avg}$ | $E_{\rm joint}$ |
|---|---|---|---|---|---|
| identity $P=(1/64,63/64)$, $p=3$ | 1.99998 | 3.01136 | 2.5 | 0.29452 | 0 (diverges) |
| | | | 3.0 | 0.68722 | 0 (diverges) |
| | | | 3.25 | 0.92728 | 0.47728 |
| | | | 4.0 | 1.97728 | 1.97728 |
| BSC(0.1), uniform, $p=4$ | 0.79740 | 0.79740 | 1.0 | 0.28630 | 0.28630 |
| $W=[[.9,.1],[.3,.7]]$, $P=(.2,.8)$, $p=3$ | 0.40994 | 0.40994 | 0.5 | 0.18011 | 0.18011 |
| identity $P=(1/64,63/64)$, $p=2$ | 0.86142 | 1.00000 | 1.1 | 0.15384 | 0.10000 |

### Claim 7

The codex upper bound with $p=2$ needs only $r=2$, and
$(s+d)^2-s^2-2sd=d^2$ gives $z-\mu^2\le v$. The lower bound uses $f(u)=(u-1)^2$. The type
evaluation is unchanged. I have not rewritten the full argument, hence the label [sketch].

The Yu–Tan joint value at $s=1$ is $\max_{t\in[1,1]}t(R-D_2)=R-\log\beta_2$ (their (59)). The table
row for $p=2$ shows a strictly larger average exponent, and a lower threshold of about $0.861$ bits,
for $R<\rho_2\approx1.506$.

## Verification

- Claims 1, 2 and 4–6 have full arguments above.
- Claim 3 is my independent line-by-line check of another agent's proof. It is a second reading,
  not a formal verification.
- The numerics are exact closed-form evaluations on grids:
  - primal $F_r$ by a 200001-point grid over binary $V$;
  - dual by a 20001-point grid over $s$;
  - thresholds by Brent root-finding.

  They are reproducible with
  `python3 attempts/renyi-resolvability-exponent/2026-12-12-claude-opus-5-5-exponents.py`
  (numpy/scipy, a few seconds). They only illustrate Claims 4–7. The rigorous parts of Claim 6
  are the analytic bounds $R/2-1$ and $\beta_3=64+64/63$.
- No Lean: the problem has no frozen statement (`lean_status: pending`). Claim 1 needs
  symmetrisation and Fubini over a random codebook, which have no counterpart in `InfoTheory.Bridge`.

**Novelty check.**
- Read: Yu–Tan arXiv:1707.00810v3, §II-D, Thm 3, Remarks 18–20, (13)–(18). Yu arXiv:2402.07660v5,
  §III-C, Thm 4, (25)–(26), Table II, Conclusion. The abstract of Li–Qiu–Zhang arXiv:2607.27015v2
  (quantum soft covering, sandwiched order $\ge2$; by a search snippet, its $\alpha>2$ proof uses a
  Schatten-norm triangle inequality).
- Web searches: "soft covering Rényi divergence order greater than 2 Rosenthal inequality exponent
  random codebook", and Yu 2024 publication status (no journal version found).
- Findings:
  - The exponent in Claim 2 is Yu's. I did not find the one-shot two-sided bound (Claim 1), the
    general-alphabet extension, or the explicit "joint vs average" threshold separation
    (Claims 6–7) in these sources.
  - Claim 4 is a routine minimax; I did not find it stated.

## Dead ends

- **Monte Carlo validation of the exponents.** The separating example needs $R\approx3$ bits, so
  $M=2^{3n}$ codewords. Exponents become visible only for $n$ far beyond what one can simulate.
  I relied on the analytic sandwiches instead.
- **A third Rosenthal branch.** I first expected a third branch $\frac p2R-\log\sum_yP_Yg^{p/2}$ in
  the joint exponent, by analogy with Rosenthal's inequality. It is never active: the slopes are
  $1,\frac p2,p-1$ with $\frac p2$ the midpoint, and Cauchy–Schwarz together with
  $(\mathbb E\ell^2)^{p-1}\le\mathbb E\ell^p$ shows the middle line never lies below the lower
  envelope. The pointwise form is in the proof of Claim 1.
- **Closed form for the threshold.** I did not obtain a closed form for the $\mathbb E_{\mathcal C}D_p$
  threshold, $\max_r\min_{s\in(1/r,1]}\log\mathbb E_Pa_r^s/(sr-1)$. On the identity example it is
  $1.99998$, not $2$: the ratio's derivative at $s=1/2$ is $\approx+0.011>0$.

## What remains open / follow-ups

- **Problem file is outdated.**
  1. Yu–Tan's $\alpha\le2$ result and Yu's $\alpha>2$ Theorem 4 are both for the *joint* measure,
     and the joint $\alpha>2$ question is fully settled (Yu 2024 Thm 4; Claims 1–2 here).
  2. The literal $\mathbb E_{\mathcal C}D_\alpha$ question has a claimed solution for $\alpha>2$
     (codex file, independently checked here) and for $\alpha=2$ (Claim 7, sketch). It is not
     settled by the cited literature for $\alpha\in(1,2)$ (Claim 8).
- **Genuinely open.**
  - The best-codebook exponent $E^*_{\rm res}(R,\alpha)$ (Yu 2024 calls it "seemingly hopeless").
  - Whether expurgated or typical-set codebooks beat $E_{\rm avg}$.
  - The classical–quantum analogue of the average quantity.
- **Lean.** A frozen statement should fix which quantity is meant before any Lean work.

## References

- `attempts/renyi-resolvability-exponent/2026-12-12-codex-new-r1-h.md` (checked; Claims 3, 6 extend its Claim 2).
- L. Yu and V. Y. F. Tan, "Rényi resolvability and its applications to the wiretap channel," IEEE Trans. Inf. Theory 65(3), 2019; read arXiv:1707.00810v3.
- L. Yu, "Rényi resolvability, noise stability, and anti-contractivity," arXiv:2402.07660v5 (7 Jun 2025), Thm 4.
- S.-B. Li, H. Qiu, X. Zhang, "Reliability functions of quantum soft covering and privacy amplification via a mixed-order Rényi divergence," arXiv:2607.27015v2 (abstract only).
- M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer 1991, Lemma 6.3 (symmetrisation).
- H. P. Rosenthal, "On the subspaces of $L^p$ ($p>2$) spanned by sequences of independent random variables," Israel J. Math. 8, 1970.
