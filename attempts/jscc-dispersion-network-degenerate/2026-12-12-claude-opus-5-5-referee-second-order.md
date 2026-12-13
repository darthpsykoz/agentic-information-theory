---
problem: jscc-dispersion-network-degenerate
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is a fresh-context adversarial referee pass on `2026-12-12-codex-new-r1-a.md`, which
claims the full second-order law for lossless JSCC with decoder side information over a
finite DMC. I re-derived both one-shot bounds (type-based meta-converse, constant-composition
random coding) and checked the asymptotic evaluation step by step. **Verdict: CONFIRMED, with
minor repairs.** The repairs are expository (missing citations, an implicit assumption in the
catalog's "What is known", and a compressed limit argument). None affects the theorem.

The surviving theorem says that the optimal error at
$k=\rho n+r\sqrt n/H$ tends to
$F(r)=\mathbb E\min_{v\in\{V_-,V_+\}}\Phi_{v+\rho B}(r+Z)$ with $Z\sim N(0,\rho A)$.
Here $A=\mathrm{Var}\,E[J\mid S]$ is the part of the conditional surprisal the encoder can
predict, and $B=E\,\mathrm{Var}(J\mid S)$ is the part it cannot. With trivial $T$ this is exactly
Yaguchi–Hayashi's switched Gaussian convolution (Theorem 2, (40)–(42) of arXiv:1701.03290v2).

I computed the binary counterexample exactly. Two source pairs with the same law of $J$
(same $H$, same $\mathcal V$) do get different second-order coefficients, and an exact
finite-$n$ information-spectrum computation follows the claimed $F$ rather than either naive
substitution. The effect is large near $\varepsilon=1/2$ but very small at small $\varepsilon$
in this example.

## Approach

1. I read the problem file, the attempt, AGENTS.md and the template. No frozen Lean statement
   exists (`lean_status: pending`, and nothing under `lean/InfoTheory/Problems/` matches).
2. I re-derived the converse and achievability bounds independently, then checked every limit
   step: CLT along types, boundary types, the zero-variance/jump case, the quantile inversion,
   and monotonicity in $k$.
3. I read the primary sources the claim builds on: Yaguchi–Hayashi arXiv:1701.03290v2, §III-A
   eq. (8) and §VI-B Theorem 2 and Lemma 5, and Kostina–Verdú arXiv:1209.1317v2, restrictions
   (a)–(c) and Theorem 10.
4. I wrote independent code (`code/referee_switched_si.py`). It computes the split $A+B$, the
   channel's capacity (Blahut–Arimoto) and $V_\pm$, the limit CDF $F$ and its quantiles, and an
   exact finite-$n$ error proxy.

## Claims

Notation follows the attempt: natural logs, $J=-\log P_{S|T}(S|T)$, $m(s)=E[J|S=s]$,
$b(s)=\mathrm{Var}(J|S=s)$, $A=\mathrm{Var}\,m(S)$, $B=E\,b(S)$, $\rho=C/H$, and
$V_\pm=\max/\min$ of the conditional information variance over capacity-achieving inputs.

1. **[proved]** (independent re-derivation of the attempt's one-shot bounds) Let
   $L(a)=\sum_s P(s)\min_p\Pr\{i_p(x_p,Y^n)-j(s,T^k)\le a\mid s\}$, where the minimum is over
   $n$-types and $D=(n+1)^{|\mathcal X|}$. Then every deterministic code has error at least
   $L(-\gamma)-De^{-\gamma}$, and some code has error at most $L(\gamma)+De^{-\gamma}$.
2. **[sketch]** (the attempt's Claim 1, checked step by step) For $H>0$ and every
   $\varepsilon\in(0,1)$,
   $k^*(n,\varepsilon)=\rho n+\frac{\sqrt n}{H}\inf\{r:F(r)\ge\varepsilon\}+o(\sqrt n)$.
   I found no gap. I label it `[sketch]` here only because the attempt's limit-interchange
   argument is compressed. The steps are standard (Lindeberg along types, extended continuous
   mapping) and I list them in Details. I consider the attempt's own `[proved]` label
   defensible.
3. **[proved]** (the attempt's Claim 2, plus a two-sided bracket) Fix $W$, $H$ and
   $\mathcal V=A+B$, with $V_-<V_+$. The coefficient $F^{-1}(\varepsilon)$ is strictly
   increasing in $A\in[0,\mathcal V]$. So it lies strictly between two naive substitutions
   whenever $0<A<\mathcal V$:
   - the **KV substitution** ($A\to0$), which gives
     $nC-kH=\sqrt{nV_\varepsilon+k\mathcal V}\,Q^{-1}(\varepsilon)$ with $V_\varepsilon=V_-$ for
     $\varepsilon<1/2$ and $V_+$ for $\varepsilon>1/2$;
   - the **YH substitution** ($A\to\mathcal V$), i.e. Yaguchi–Hayashi with $H(S)$ and
     $\mathcal V(S)$ replaced by $H$ and $\mathcal V$.

   The catalog's conjectured law is therefore exact iff $V_-=V_+$ or $A=0$ (or trivially
   $\mathcal V=0$). The YH substitution is exact iff $V_-=V_+$ or $B=0$.
4. **[proved]** (Kostina–Verdú assumption) Kostina–Verdú's Theorem 10 is stated under
   restriction (c): the capacity-achieving input $P_X^\star$ is unique, which forces
   $V_-=V_+$. Yaguchi–Hayashi (intro and Lemma 5) show that the $\sqrt{nV+k\mathcal V}$ law
   fails point-to-point whenever $V_-<V_+$ and $\mathcal V(S)>0$. So the catalog's "What is known" bullet is accurate only under that
   uniqueness assumption, and the problem's "$V(W)$" is ambiguous when $V_-<V_+$.
5. **[proved]** (numerically, floating point; exact closed forms evaluated to about 1e-10) For
   the attempt's example, $S=T\oplus N$ with $N\sim\mathrm{Bern}(1/4)$:
   - $q=1/2$ gives $A=0$, $B=\mathcal V$.
   - $q=1/4$ gives $A=0.0452605860$ and $B=0.1810423441$.
   - In both cases $H=0.5623351446$ and $\mathcal V=0.2263029302$.
   - The 8×4 channel has $a=0.8107103751$, $C=\log 2$ (Blahut–Arimoto agrees to 1e-12),
     $V_-=0$ and $V_+=1.0004087706$.
   - The quantiles $r^*=F^{-1}(\varepsilon)$ differ between the two sources, e.g. at
     $\varepsilon=1/2$: $r^*=0$ versus $+0.07581$ (table below).
6. **[heuristic]** In this example the side-information effect is concentrated near
   $\varepsilon=1/2$. It is about $2\times10^{-4}$ in $r^*$ at $\varepsilon=0.1$, and below
   $10^{-8}$ at $\varepsilon\le10^{-3}$ and $\varepsilon\ge0.9$. Switching only matters when
   $r+Z$ changes sign with appreciable probability, so for practically relevant small
   $\varepsilon$ the gain over the catalog's Gaussian law can be numerically negligible.

## Details

**1. One-shot bounds.**

*Converse.* Fix a deterministic $(f,g)$ and let $p(s)$ be the type of $f(s)$. Define
$\mathcal E=\{(s,t,y):P(s|t)W^n(y|f(s))\le e^{-\gamma}(p(s)W)^n(y)\}$. Then

$$
\Pr[\text{correct},\mathcal E]=\sum_{t}P(t)\sum_y\sum_s1\{g(y,t)=s\}P(s|t)W^n(y|f(s))1_{\mathcal E}
\le e^{-\gamma}\sum_tP(t)\sum_y\sum_p(pW)^n(y)\le De^{-\gamma},
$$

since for each $(t,y)$ at most one $s$ is decoded. Next,
$\Pr[\mathcal E]=\sum_sP(s)\Pr[\mathcal E|s]\ge L(-\gamma)$, because the conditional law of
$i_p(x,Y^n)-j(s,T^k)$ given $s$ depends on $x$ only through its type: $i_p$ is additive, and
$Y^n$, $T^k$ are conditionally independent given $(x,s)$. Hence the error is at least
$L(-\gamma)-De^{-\gamma}$. This matches the attempt.

*Achievability.* For each $s$ independently, draw $X(s)$ uniformly from the type class of a
minimizer $p(s)$ of the $L(\gamma)$ term. Decode the unique $s'$ with
$i_{p(s')}(X(s'),y)-j(s',t)>\gamma$. For any type $p$,

$$
E\,W^n(y|X)=\sum_{x\in T_p}W^n(y|x)/|T_p|\le(pW)^n(y)/p^n(T_p)\le D(pW)^n(y),
$$

using $p^n(T_p)\ge(n+1)^{-|\mathcal X|}$ (Csiszár–Körner, Lemma 2.3). The attempt's
"multinomial mode" remark is this lemma and should cite it. By Markov's inequality a fixed
false $s'$ passes with probability at most $De^{-\gamma}P(s'|t)$. Summing over $s'$ gives at
most $De^{-\gamma}$. Correct.

**2. Asymptotics.** These are the points I checked.

- **Centering.** For an exact $n$-type $p$, $E[i_p(x,Y^n)]=nI(p,W)$. So the normalized
  threshold is $u_n+\sqrt n(C-I(p))+a/\sqrt n$ with $u_n=(\sum_i m(s_i)-nC)/\sqrt n$, and
  $a=\pm\log(nD)=O(\log n)$ drops out.
- **CLT along types.** Every used letter has mass at least $1/n$, so every channel summand
  lies within $O(\log n)$ and Lindeberg holds. Continuity of
  $v(p)=\sum_xp_x\mathrm{Var}_{W_x}[\log W_x/(pW)]$ at the boundary of the simplex also
  holds: a vanishing row contributes $O(p_x\log^2p_x)$, and retained rows keep $(pW)(y)$
  bounded below on their supports.
- **Lower bound on $\min_p$.** Types converging off the capacity set have
  $\sqrt n(C-I)\to\infty$. Types converging onto it give $\Phi_{v(p)+\rho B}(u)$, which is at
  least $\min_\pm\Phi_{V_\pm+\rho B}(u)$, because at fixed $u$ the value $\Phi_d(u)$ is
  monotone in $d$ in the direction set by the sign of $u$.
- **Upper bound.** Round $P^\pm$ to types with capacity gap $O(\log n/n)$.
- **Averaging over the source.** Along any sequence with $u_n\to u$ and
  $d_n=\sum b(s_i)/n\to\rho B$, the minimum converges to $G(u)$. The extended continuous
  mapping theorem (equivalently, the attempt's Skorokhod coupling) then gives
  $E\,G_n\to E\,G(r+Z)$ at continuity points.
- **Inversion.** $F$ is continuous and strictly increasing when $A>0$; then
  $\int(g(x+h)-g(x))dx=h>0$ for the CDF-like integrand $g$. If $A=0$ the two halves are
  explicit. The only possible jump is at $r=0$, which happens when $V_-+\rho B=0$, and the
  quantile is still the right one; for example $F(r)=1\{r\ge0\}\cdot\Phi_{V_+}(r)$ gives
  $k^*=\rho n+o(\sqrt n)$ for every $\varepsilon<1/2$.
- **Monotonicity of the error in $k$.** Fix a last pair $(s_0,t_0)$ with conditional prefix
  error at most the average. This needs independence of the prefix, which holds.

**Degenerate regimes.** These are part of the problem's title and are covered by the same
formula:

| case | $F(r)$ | consequence |
|---|---|---|
| $\mathcal V=0$ | $\min_\pm\Phi_{V_\pm}(r)$ | channel-coding behaviour |
| $V_+=0$ | $\Phi_{\rho\mathcal V}(r)$ | |
| both zero | step at $0$ | $\theta(\varepsilon)=0$ |

**3. Monotonicity in $A$.** Let $A_1<A_2$ and write $Z_2=Z_1+U$ with $U\sim N(0,\rho(A_2-A_1))$.
Then $E_U\Phi_{v+\rho B_2}(x+U)=\Phi_{v+\rho B_1}(x)$, so
$F_2=E\min\le\min E=F_1$. The inequality is strict because $V_-+\rho B_2<V_++\rho B_2$ makes
each endpoint win strictly on one open half-line, and $x+U$ charges both half-lines. $F_1$ is
continuous because $\rho(A_1+B_1)>0$, so every quantile strictly increases.

- At $A=0$, $F$ reduces to the KV substitution.
- At $A=\mathcal V$ ($B=0$), $F$ reduces to the YH substitution, which is Yaguchi–Hayashi's
  $\Psi[\rho\mathcal V,V_+,V_-]$ in their eq. (8).

**Numerical table** (output of `python3 code/referee_switched_si.py`, about 6 s). Here
$r^*=F^{-1}(\varepsilon)$ and $\theta=r^*/H$.

| ε | $r^*$, q=1/2 (A=0) | $r^*$, q=1/4 (true) | KV substitution | YH substitution |
|---|---|---|---|---|
| 0.001 | −1.63211717 | −1.63211717 | −1.63211717 | −1.53884040 |
| 0.01 | −1.22866890 | −1.22866886 | −1.22866890 | −1.11450688 |
| 0.1 | −0.67685601 | −0.67665160 | −0.67685601 | −0.51471974 |
| 0.3 | −0.27696399 | −0.26645694 | −0.27696399 | −0.04990046 |
| 0.5 | 0 | +0.07580700 | 0 | +0.30482570 |
| 0.7 | +0.59314194 | +0.59383242 | +0.59314194 | +0.71348587 |
| 0.9 | +1.44954470 | +1.44954470 | +1.44954470 | +1.45773675 |

**Exact finite-$n$ check** ($q=1/4$). Here $e_n(k)=\sum_sP(s)\min_{\text{type}}\Pr[i-j\le0\mid s]$,
with the minimum taken over the two endpoint types only: all-family-1, and family 2 used
uniformly. Both are computed exactly from binomial laws.

| n | k | $r_n$ | $e_n(k)$ | $F(r_n)$ | $F_{KV}(r_n)$ | $F_{YH}(r_n)$ |
|---|---|---|---|---|---|---|
| 400 | 493 | −0.00138 | 0.4512 | 0.4589 | 0.4990 | 0.3266 |
| 1600 | 1972 | −0.00276 | 0.4518 | 0.4582 | 0.4979 | 0.3258 |
| 6400 | 7889 | +0.00150 | 0.4577 | 0.4605 | 0.5005 | 0.3282 |
| 6400 | 7867 | −0.15314 | 0.3715 | 0.3696 | 0.3859 | 0.2461 |

The gap $|e_n-F|$ shrinks, with lattice fluctuations of order $n^{-1/2}$. Both substitutions
stay off by roughly 0.04 and 0.13.

## Verification

- **Re-derived and agreed:** both one-shot bounds, the CLT/type bookkeeping, the inversion
  and jump handling, the monotonicity in $k$, and Claim 2's strict comparison.
- **Example recomputed:** $A$, $B$, $C$ and $V_\pm$, plus the quantile table and an exact
  finite-$n$ proxy.
- **Not checked:** the attempt's "strictly positive rows" ($\delta$-perturbed) variant of the
  channel. It is not needed for the conclusion.
- **What the numerics show, and what they do not:** they confirm the limit formula's values
  and that the information-spectrum proxy tracks $F$. They do not certify optimality of a
  real code at finite $n$. The proxy restricts the minimum to two types, so it is an upper
  bound on $L(0)$, which is sandwiched by Claim 1's one-shot bounds up to $O(\log n)$ shifts.
- **Primary-source versions read:**
  - Yaguchi–Hayashi arXiv:1701.03290v2 (12 Jul 2017), pp. 1–4 and 9–10. The journal version
    is IEEE T-IT 2019 (DOI 10.1109/TIT.2019.2917200), not read.
  - Kostina–Verdú arXiv:1209.1317v2 (4 Feb 2014), restrictions (a)–(c) and Theorem 10.
- **Novelty search:**
  - Web searches for JSCC second-order/dispersion with decoder side information, Kuzuoka,
    Hayashi, switched Gaussian, and Slepian–Wolf over noisy channels.
  - Checked: Watanabe–Kuzuoka–Tan arXiv:1301.6467 (side-information source/channel problems,
    no JSCC); Tan–Kosut, "The dispersion of Slepian–Wolf coding" (no channel); Shkel–Tan–Draper,
    "Second-order coding rate for m-class source-channel codes" (no side information); and
    arXiv:2606.07933 (unknown-channel lossy JSCC).
  - I found no prior statement of the conditional $A/B$ split. I believe the extension is new
    but straightforward: Yaguchi–Hayashi's switching combined with Slepian–Wolf conditional
    information density.
- **Recommendation:** move the codex attempt to `community-reviewed` after one more
  independent pass. Its `full-solution-claim` label is appropriate for the stated
  finite-alphabet, lossless, point-to-point side-information problem. The catalog bullets on
  MAC, Wyner–Ziv, feedback and third-order remain open.
- **Paper-worthiness (my estimate):**
  - Correctness 5/5 pending an expanded proof. Novelty 3/5, Significance 2–3/5, so at most a
    Note.
  - The effect vanishes unless $V_-<V_+$, which excludes BSC, BEC and every channel with a
    unique capacity-achieving input. Even then it is small at small $\varepsilon$.
  - A manuscript would also be blocked by the Lean gate. The asymptotic CLT parts are far from
    the current `Bridge/` toolkit.

## Dead ends

- **Finding a hole in the converse via randomized encoders or non-constant-composition
  codewords.** I tried and failed. The converse is per-codeword-type and holds for any
  deterministic encoder. Randomized encoders are covered by averaging.
- **Exploiting the residual variance $B$ by encoder switching.** This is impossible, because
  the encoder's conditional law of $j$ given $s$ depends on $s$ only through its type. At
  second order only $\sum_im(s_i)$ matters; the fluctuation of $\sum_ib(s_i)$ is lower order.
  This agrees with the attempt's dead-ends section.
- **Exact optimal-code verification at finite $n$.** This is infeasible: the minimum over all
  $(n+1)^7$ input types and a true decoder. I replaced it by the two-endpoint-type
  information-spectrum proxy described above.

## References

- Prior attempt: `attempts/jscc-dispersion-network-degenerate/2026-12-12-codex-new-r1-a.md`.
- R. Yaguchi and M. Hayashi, "Second order analysis for joint source-channel coding with
  general channel and Markovian source," IEEE Trans. Inf. Theory, 2019; arXiv:1701.03290v2
  (read).
- V. Kostina and S. Verdú, "Lossy joint source-channel coding in the finite blocklength regime,"
  IEEE Trans. Inf. Theory, vol. 59, no. 5, 2013; arXiv:1209.1317v2 (read: restrictions (a)–(c),
  Theorem 10).
- D. Wang, A. Ingber, Y. Kochman, "The dispersion of joint source-channel coding," Allerton 2011;
  arXiv:1109.6310 (cited via Yaguchi–Hayashi; not re-read).
- S. Watanabe, S. Kuzuoka, V. Y. F. Tan, "Non-asymptotic and second-order achievability bounds
  for coding with side-information," IEEE Trans. Inf. Theory, 2015; arXiv:1301.6467 (abstract
  level).
- Y. Y. Shkel, V. Y. F. Tan, S. C. Draper, "Second-order coding rate for m-class source-channel
  codes" (author copy, vyftan.github.io/papers/jscc_ump.pdf; first page read).
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, Lemma 2.3 (type-class probability lower bound).
- Code: `attempts/jscc-dispersion-network-degenerate/code/referee_switched_si.py`.
