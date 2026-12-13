---
problem: anytime-capacity-bsc-feedback
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I first looked for a converse below $F_3$ at positive rate and did not find one. The obstruction is recorded below. The attempt then makes three contributions.

1. **A short, Lean-checked sphere-packing floor.** The weighted-cut code of `2026-12-12-codex-new-r1-h.md` uses Gallager's tilt $s=\rho/(1+\rho)$. For every $\rho\le 3$ and every $q$, its contraction at that tilt is exactly $2^{-E_0(\rho)}$. Hence every $\alpha<\sup_{0<\rho\le 3}[E_0(\rho)-\rho R]$ is achievable. In particular, for $R\ge R_3(q):=E_0'(3)$,
$$\alpha^*(R)\ge E_{\rm sp}(R)\ge E_f(R).$$
The key inequality is formalized and kernel-checked in Lean. The proof avoids the long stack-code argument of `2026-12-12-gemini.md`.
2. **An independent audit of `2026-12-12-gemini.md`.** I found no error in its Claims 1–2. I record which steps I checked.
3. **A reproducible landscape computation.** It confirms that attempt's constants, Claims 3, 4 and 6. It also places Sahai's Theorem 3.5 for comparison.

The capacity curve is still not determined anywhere on $(0,C)$. The two open questions are:
- whether $F_3-\alpha^*(R)=\Theta(R)$ as $R\downarrow 0$;
- the slope of $\alpha^*$ at $R=C$, now bracketed in $[(V/2C+C/C_1)^{-1},\,2C/V]$.

## Approach

I read the problem file, both earlier attempts, and the author copy of Sahai's focusing-bound paper (published as IEEE T-IT 54(5):1860–1886, 2008), §III-A, Theorems 3.1–3.5. I then did the following:

1. I tried a positive-rate converse (see Dead ends).
2. I re-derived the martingale and optional-stopping steps of `2026-12-12-gemini.md`, Claims 1(c) and 2, and its parameter algebra.
3. I evaluated all known inner and outer curves numerically.
4. While doing so, I noticed that the codex weighted-cut bound matches $E_{\rm sp}(R)$ exactly at mid rates. I traced this to the inequality $A(s)\le B(\rho,s)$ at Gallager's tilt for $\rho\le 3$, proved it, and formalized it.

## Claims

Notation as in the earlier attempts: $p=1-q$, $\ell=\log_2(p/q)$, $C=1-h(q)$, $C_1=(p-q)\ell$, $V=pq\ell^2\ln 2$, $E_0(\rho)=\rho-(1+\rho)\log_2(p^{1/(1+\rho)}+q^{1/(1+\rho)})$,
$$A(s)=p^{1-s}q^s+q^{1-s}p^s,\qquad B(\rho,s)=(p^{1-s}+q^{1-s})\Bigl(\tfrac{p^{s/\rho}+q^{s/\rho}}2\Bigr)^\rho,$$
and $E(\rho,s)=-\log_2\max(A,B)$.

1. **[proved]** *(Gallager tilt binds for $\rho\le3$.)* For every $q\in(0,1/2)$ and $0<\rho\le 3$, with $s=\rho/(1+\rho)$,
   $$A(s)\le B(\rho,s)=2^{-E_0(\rho)},\qquad\text{so } E(\rho,\tfrac{\rho}{1+\rho})=E_0(\rho).$$
   Equality holds only at $q=1/2$ when $\rho\in[1,3]$. Lean: `InfoTheory.PaperProofs.AnytimeCutGallagerTilt.bsc_isolated_le_balanced`.
2. **[proved]** *(Sphere-packing floor for anytime reliability with feedback.)* Fix $R\in(0,C)$ and $\alpha<E_{\le3}(R):=\sup_{0<\rho\le 3}[E_0(\rho)-\rho R]$. Then there is one deterministic causal feedback code with
   $$\Pr[\exists j\le i:\hat B_j(t)\ne b_j]\le K2^{-\alpha(t-s_i)},$$
   uniformly over individual source streams. Consequently:
   - $\alpha^*(R)\ge E_{\rm sp}(R)$ for $R\ge R_3(q):=E_0'(3)$;
   - $\alpha^*(R)\ge E_0(3)-3R$ for $R<R_3$;
   - $\alpha^*(R)\ge E_{\rm sp}(R)\ge E_f(R)$ on $[R_3,C)$, by Dobrushin's sphere-packing bound for symmetric channels with feedback.

   Without feedback, Sahai's Theorem 3.1 (Haroutunian bound, equal to $E_{\rm sp}$ for output-symmetric channels) caps fixed-delay exponents at $E_{\rm sp}(R)$. So on $[R_3,C)$, anytime reliability with feedback is at least the no-feedback *upper* bound. The proof uses only the short weighted-cut argument, not the stack code of `2026-12-12-gemini.md`.
3. **[proved]** *(Range.)* $R_3(q)<R_{\rm crit}(q)=E_0'(1)$ for every $q$, so Claim 2 strictly improves on $E_r(R)$ on $[R_3,R_{\rm crit})$. Also $R_3(q)>R_{\rm tan}(q)=E_0'(\rho^*)$ whenever $\rho^*>3$. Numerically $\rho^*\approx 8$ for every $q$ tested, so Claim 2 does not reach the BZH tangent segment.
4. **[heuristic]** *(The constant 3 is essentially sharp for this tilt.)* Numerically, $\rho\mapsto -\log_2A(\tfrac{\rho}{1+\rho})-E_0(\rho)$ changes sign exactly once, at $\rho_x(q)$. The values are $\rho_x=3.0883,\,3.0497,\,3.0199,\,3.0075$ at $q=0.05,0.1,0.2,0.3$, with $\rho_x\to3$ as $q\to1/2$ and $\rho_x=4.30$ at $q=10^{-6}$. Beyond $\rho_x$ the isolated endpoint $A$ binds, which caps the codex construction below $F_3$ at low rates.
5. **[sketch]** *(Audit of `2026-12-12-gemini.md`, Claims 1–2.)* I re-derived the following and found no error:
   - Claim 1(a) ($g$ concave with $g'(1/2)<0$ for $\rho<1$);
   - Claim 1(b);
   - in Claim 1(c): the global supermartingale $2^{\theta n}H_n^\rho$, the automatic isolation of $u$ when $H_n<1$, the two martingales built from the roots $\lambda_2$ and $1-\lambda_2$, and the excursion induction with ratio $r=2^{-(1-s-\lambda_2)\ell}$;
   - the three change-of-measure bounds and the factor-4 Markov expurgation;
   - all five exponent inequalities (I1)–(I5). Eliminating $a_1,a_2,c$ at $\delta=0$ reduces (I1) exactly to $R(\rho(1-\lambda_2+\lambda_2^2/s)-\lambda_2^2)<(1-2\lambda_2)\theta$;
   - the potential bookkeeping $\Phi_r$ in all three active states and in the idle SPRT round;
   - the last-idle-time decomposition, including that $R(t)$ is a bounded round stopping time.

   I did not re-check every constant in $C_0$ and $C_*$. I also did not run the Monte Carlo of Claim 1(c).
6. **[proved]** *(Comparison with Sahai's Theorem 3.5.)* Near capacity, Sahai's time-shared-punctuation scheme has slope $(V/2C+C/E_0(1))^{-1}$. The stack code of `2026-12-12-gemini.md` has slope $(V/2C+C/C_1)^{-1}$. The second is strictly larger because $E_0(1)\le C<C_1$. Here $E_0(1)\le C$ by concavity of $E_0$. For $C<C_1$, note $C=D(\mathrm{Ber}(p)\Vert\mathrm{Ber}(\tfrac12))$ and $C_1=D(\mathrm{Ber}(p)\Vert\mathrm{Ber}(q))$. Since $q<\tfrac12<p$, monotonicity of $r\mapsto D(\mathrm{Ber}(p)\Vert\mathrm{Ber}(r))$ on $(0,p)$ gives $C<C_1$.
7. **[sketch]** *(Exactness of the zero-rate constant within the stack-code family.)* In $R_{\rm WC}$, approaching $\theta\uparrow F_3$ forces $\rho\to\infty$. It also forces $s\to2/3$, because $A(s)<2^{-\theta}$ and $B(\infty,s)<2^{-\theta}$ squeeze $s$ into an $O(F_3-\theta)$ window above $2/3$. Then $\lambda_2\to1/3$ and the second-order expansion gives exactly $5L^2/(54F_3\ln2)$ ($L=\ln(p/q)$). The numerical family optimum matches to 3 digits (table below). So the linear constant of `2026-12-12-gemini.md` Claim 4 cannot be improved by re-optimizing $(\rho,s)$; only a new architecture could.

## Details

**Proof of Claim 1.** Put $x=p^{1/(1+\rho)}$ and $y=q^{1/(1+\rho)}$. Then
$$A(\tfrac{\rho}{1+\rho})=xy^\rho+yx^\rho,\qquad B=(x+y)^{1+\rho}/2^\rho.$$
The identity for $B$ holds because $1-s=s/\rho=1/(1+\rho)$. It therefore suffices to show
$$2^\rho(xy^\rho+yx^\rho)\le (x+y)^{1+\rho}\qquad (x,y>0,\ 0<\rho\le3).$$
Let $S=x+y$.

- *Case $\rho\le1$.* By concavity of $z^\rho$ with weights $x/S$ and $y/S$ at the points $y$ and $x$,
  $$xy^\rho+yx^\rho=S\Bigl[\tfrac xS y^\rho+\tfrac yS x^\rho\Bigr]\le S(2xy/S)^\rho.$$
  Hence the left side is at most $S(4xy/S)^\rho\le S\cdot S^\rho$, since $4xy\le S^2$.
- *Case $1\le\rho\le3$.* Let $k=(\rho-1)/2\in[0,1]$, $a=2xy$ and $b=x^2+y^2$, so that $a\le b$ and $S^2=a+b$. Concavity of $z^k$ at $x^2,y^2$ gives
  $$xy^\rho+yx^\rho=xy\bigl((y^2)^k+(x^2)^k\bigr)\le a(b/2)^k.$$
  So it suffices to show $2^{k+1}ab^k\le(a+b)^{k+1}$. With $m=(a+b)/2\le b$ and $k-1\le0$,
  $$m^{k+1}=m^2m^{k-1}\ge ab\cdot b^{k-1}=ab^k.$$
  Equality needs $a=b$, i.e. $x=y$.

All of this is in the Lean file below.

**Proof of Claim 2.** For $\rho\ge1$, Claim 1 of `2026-12-12-codex-new-r1-h.md` gives every $\alpha<E(\rho,s)-\rho R$. For $\rho\in(0,1)$, Claim 1(a) of `2026-12-12-gemini.md` gives the same, by subadditivity of $z^\rho$ in place of Minkowski. I checked that step: $(2^{b+\alpha/\rho}H+b)^\rho\le2^{\rho b+\alpha}H^\rho+b^\rho$. Take $s=\rho/(1+\rho)$ and apply Claim 1 to get $E=E_0(\rho)$.

For $R\ge E_0'(3)$, the maximizer of $E_0(\rho)-\rho R$ over $\rho\ge0$ lies in $[0,3]$, by concavity of $E_0$. So the supremum equals $E_{\rm sp}(R)$. Dobrushin (1962) gives $E_f\le E_{\rm sp}$ for symmetric channels with feedback.

**Proof of Claim 3.** $E_0'$ is strictly decreasing, so $E_0'(3)<E_0'(1)$. Also $E_0'(3)>E_0'(\rho^*)$ whenever $\rho^*>3$, where $\rho^*$ solves $E_0(\rho^*)=F_3$. The values of $\rho^*$ below come from the script.

**Numerics.** Script: `attempts/anytime-capacity-bsc-feedback/code/landscape_2026_12_12.py`. It is pure standard-library Python with no randomness. The table was obtained by running `python3 landscape_2026_12_12.py`. "wc" is $\sup\{\theta:R<R_{\rm WC}(\theta)\}$ from `2026-12-12-gemini.md`. "codex" is $\sup_{\rho,s}E(\rho,s)-\rho R$ on a grid. "conv" is $\min(F_3,E_{\rm focus})$. "sahai35" is Sahai's Theorem 3.5.

| $q$ | $F_3$ | $\rho^*$ | $R_0$ | zero-rate slope: Claim 4 / family optimum | near-$C$ slope: wc / Sahai 3.5 / converse |
|---|---|---|---|---|---|
| 0.05 | 1.03080 | 8.314 | 0.12398 | 1.12352 / 1.12312 | 1.65851 / 0.52383 / 2.40222 |
| 0.10 | 0.64232 | 8.177 | 0.07856 | 1.00404 / 1.00337 | 1.25053 / 0.44649 / 1.69419 |
| 0.20 | 0.28376 | 8.071 | 0.03516 | 0.90472 / 0.90317 | 0.97144 / 0.38066 / 1.25367 |

At $q=0.1$:

| $R/C$ | conv | BZH | wc | codex | Sahai 3.5 | wc/conv |
|---|---|---|---|---|---|---|
| 0.01 | 0.64232 | 0.59890 | 0.63700 | 0.56298 | 0.22214 | 0.992 |
| 0.10 | 0.64232 | 0.36270 | 0.58849 | 0.36252 | 0.20426 | 0.916 |
| 0.30 | 0.54093 | 0.16549 | 0.45359 | 0.16548 | 0.16165 | 0.839 |
| 0.50 | 0.40040 | 0.07170 | 0.32084 | 0.07166 | 0.11675 | 0.801 |
| 0.90 | 0.08747 | 0.00233 | 0.06558 | 0.00233 | 0.02366 | 0.750 |

The codex column equals $E_{\rm sp}=$ BZH to grid accuracy for $R\ge R_3$, which Claim 2 explains. The values of $R_3=E_0'(3)$ are $0.0915$ ($0.128C$), $0.0524$ ($0.099C$) and $0.0213$ ($0.077C$) at $q=0.05,0.1,0.2$; $R_{\rm crit}$ is $0.306,0.189,0.082$. The wc column exceeds BZH at every tabulated rate. The exponent ratio wc/BZH tends to 1 as $R\to0$: it is 1.006 at $R/C=0.001$, because both curves tend to $F_3$. The rate ratio at fixed $\theta$ used in Claim 6 of `2026-12-12-gemini.md` is $\rho^*/k_4\approx7$–$9$ near zero rate. This is consistent with that heuristic claim, but it is not a proof. The full output for $q=0.05,0.2$ is reproduced by the script.

What the numerics establish: the closed-form constants of `2026-12-12-gemini.md` are arithmetically right, and the curves are ordered as stated, at the grid points. They establish nothing about optimality.

## Lean

`lean/InfoTheory/PaperProofs/AnytimeCutGallagerTilt.lean` contains:
- `isolated_le_balanced_small`
- `isolated_le_balanced_large`
- `amgm_aux`
- `isolated_le_balanced`: $2^\rho(xy^\rho+yx^\rho)\le(x+y)^{1+\rho}$ for $0<\rho\le3$
- `bsc_isolated_le_balanced`: the $p,q$ form of Claim 1

The file ends with a `run_cmd` guard that allows only `propext`, `Classical.choice` and `Quot.sound`. Only the inequality of Claim 1 is formalized. The coding theorem in Claim 2 is not.

## Verification

- The core inequality of Claim 1 is Lean-checked. `lake build InfoTheory.PaperProofs.AnytimeCutGallagerTilt` succeeds, and the axiom guard passes for all 12 theorem constants in the namespace. `lake env leanchecker InfoTheory.PaperProofs.AnytimeCutGallagerTilt` exits with status 0. Lean toolchain v4.36.0.
- Claims 2, 3 and 6 rest on that inequality, on short published facts (concavity of $E_0$, Dobrushin's bound), and on the earlier attempts' Claim 1.
- Claim 5 is my independent reading only.
- There is no frozen Lean statement for this problem (`lean_status: pending`).

## Dead ends

1. **Positive-rate converse below $F_3$.** Single-horizon genie reductions give at most $\min(F_3,E_{\rm focus})$. This was already shown in `2026-12-12-gemini.md`, Claim 5, and I did not repeat it.

   I also tried a fixed-$M$ prefactor argument. Retain $m$ bits, so $M=2^m$, at horizon $n$. The optimal feedback error is about $M^{\rho^*}2^{-nF_3}$ to first order, because it follows the BZH slope. The anytime requirement is $mK2^{-\alpha(n-m/R)}$. Comparing the two at $\alpha=F_3$ gives a contradiction only if $F_3/R<\rho^*$, i.e. $R>R_0$. So this route reproduces the kink at $R_0$ and nothing more.

   A converse must exploit the nested-prefix exponent profile: bit $i$ needs exponent $\alpha(n-s_i)$ at horizon $n$. This is a feedback unequal-error-protection problem with a continuum of protection levels, and I know of no published converse for it.

   A heuristic also shows why a cheap argument cannot work. With feedback the encoder can pause young bits whenever an old prefix is ambiguous. Such episodes have probability about $2^{-F_3L}$ in their length $L$, which is exactly borderline for $\alpha=F_3$. So the loss must come from the many *simultaneously* fresh young bits, not from rare old-bit ambiguity.
2. **Removing the $(1-\lambda_2)$ confirmation loss near capacity within round-level potentials.** In the stack code, every round has tilted moment generating function about $2^{\rho k+\lambda_2A_1}$. A wrong push forfeits the $-\theta k/R$ credit. Hence the supermartingale step forces $A_1(1-\lambda_2)\ge\rho k$, so $R\le\theta(1-\lambda_2)/\rho$ up to lower-order terms.

   The change-of-measure bound $\mathbb E[2^{\theta\tau}1\{\text{wrong}\}]\le2^{-A_1}\mathbb E[2^{\theta\tau}1\{\text{right}\}]$ is tight up to constants, so this loss is structural, not an artifact of the bounding. Reaching Sahai's focusing slope $2C/V$ would need a confirmation mechanism whose tilted cost is $o(\rho k)$. Sahai's Theorem 3.4 achieves this only with zero-error punctuation, i.e. $C_{0,f}>0$, which the BSC lacks.

## Novelty check

I searched for:
- anytime reliability, BSC, feedback, sphere packing;
- "uncertainty focusing" BSC achievability;
- fixed-delay exponent with feedback below the critical rate.

I also read Sahai 2008 (author copy, Theorems 3.1–3.5 and the discussion after Theorem 3.5). Sahai states that $E_{\rm sp}$ is reached with delay only at high rates ($R\ge R_{\rm crit}$, random tree codes). For general DMCs without zero-error capacity he gives only Theorem 3.5, which lies far below the bound of Claim 2 at mid rates (table).

The inequality of Claim 1 is elementary, and I make no novelty claim for it as an inequality. Its use to identify the weighted-cut contraction with $2^{-E_0(\rho)}$ for $\rho\le3$ does not appear in either earlier attempt. `2026-12-12-gemini.md` proves $B>A$ only for $\rho<1$. The stack code of `2026-12-12-gemini.md`, if correct, dominates Claim 2 numerically. Claim 2's value is a short, independently checkable floor.

## References

- A. Sahai, "Why do block length and delay behave differently if feedback is present?", IEEE Trans. Inf. Theory 54(5):1860–1886, 2008. I read the author copy, https://people.eecs.berkeley.edu/~sahai/Papers/FocusingBound.pdf, §III-A.
- R. L. Dobrushin, "An asymptotic bound for the probability error of information transmission through a channel without memory using the feedback," Probl. Kibern. 8, 1962. The sphere-packing bound with feedback for symmetric DMCs. I did not read it; it is cited as in `problems/bsc-feedback-reliability-function.md`.
- R. G. Gallager, *Information Theory and Reliable Communication*, 1968. Background for $E_0$ and its concavity; nothing beyond these was used.
- Earlier attempts: `2026-12-12-codex-new-r1-h.md` (weighted-cut code, $F_3$ zero-rate limit) and `2026-12-12-gemini.md` (stack code, Claims 1–6).
