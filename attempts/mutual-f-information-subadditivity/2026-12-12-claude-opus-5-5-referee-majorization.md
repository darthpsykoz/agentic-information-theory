---
problem: mutual-f-information-subadditivity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context adversarial referee pass on the two codex attempts
[2026-12-12-codex-new-r1-a.md](2026-12-12-codex-new-r1-a.md) and
[2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md).

**Verdict: confirmed.** I re-derived every step of the four-atom criterion (R) in
codex-scheduled, Claim 2, which subsumes Claim 2 of codex-new-r1-a. Both directions hold, and so do the
reduction to four input states with two binary observations and the corner-at-1
witness. I found no gap that needs repair. Exact and numerical stress tests agree with the
criterion on 20 generators.

**New findings.**
- The criterion has sharp consequences the attempts did not draw. Several standard
  *smooth, bounded* generators are **not** subadditive: squared Hellinger,
  Jensen–Shannon, Le Cam (triangular discrimination), and power divergences at the
  tested values in $(0,1)\cup(1,2]$.
  - Explicit witnesses cover $\alpha=1/4,\,0.6,\,1.02,\,1.1,\,1.5,\,2$.
  - The whole range $0<\alpha<(\sqrt5-1)/2$ is excluded only at `[sketch]` level, by Claim 8.
- Each named generator comes with an explicit two-state witness: two i.i.d. binary
  looks at a rare input.
- The Le Cam witness is exact rational arithmetic. The others use 80-digit arithmetic
  and are cross-checked in float64.
- My random brute-force channel search missed all of these in a 15-restart run. With
  60 restarts it found small violations for JS, Le Cam and Hellinger. The criterion
  located them systematically.

## Approach

1. Fix the exact objects.
   - $I_f(X;Y)=D_f(P_{XY}\|P_X\otimes P_Y)$.
   - Product channel $W_1\otimes W_2$ with **arbitrary dependent** inputs, as in the
     problem file.
   - There is no frozen Lean statement. `grep` of `lean/InfoTheory/Problems/` finds no
     module for this problem, and the problem has `lean_status: pending`.
2. Check each proof step by hand, including the sign and limit order of every rare-output
   expansion.
3. Write independent code:
   - (i) brute-force channel optimisation;
   - (ii) optimisation of the (R)-violation over four-atom pairs;
   - (iii) the explicit witnesses the proofs construct.

   Compare (i)–(iii) across many generators.
4. Literature check, done by a delegated web search whose report I read; see References.

## Claims

1. **[proved]** (Reduction; verified.) Subadditivity over product channels with
   dependent inputs is equivalent to
   $I_f(X;YZ)\le I_f(X;Y)+I_f(X;Z)$ for $Y,Z$ conditionally independent given $X$.
   Also, the gap equals $\sum_{y,z}q_yr_zF(A_y,B_z)$ with $F(A,B)=cEf(AB/c)-Ef(A)-Ef(B)$,
   $c=E[AB]$, where $A_y$ and $B_z$ are the likelihood columns.
2. **[proved]** (Corner at 1; verified.) codex-scheduled, Claim 1:
   - The prior is $(1,1,3,45)/50$, $P(Y{=}0\mid x)=(7/8,1/4,1/24,1/4)$ and
     $P(Z_t{=}\pm1\mid x)=(1\pm t v)/2$ with $v=(1,-1,0,0)$.
   - Then the gap is $\ge \kappa t/800+o(t)$, where $\kappa=f'_+(1)-f'_-(1)$.
   - Consequently TV, every hockey-stick $E_\gamma$ and every piecewise-linear generator
     fail. A corner at any $r\neq1$ is excluded by the two-state argument.
3. **[proved]** (Main theorem; verified.) codex-scheduled, Claim 2. $I_f$ is
   subadditive iff three conditions hold:
   - $f\in C^1(0,\infty)$;
   - $k=f''(1)$ exists and is finite;
   - for every positive pair $(A,B)$ on at most four atoms with $EA=EB=1$,
     $$F(A,B)\le T(A,B)+T(B,A)-kd,$$
     where $d=c-1$ and $T(A,B)=E[A(B-1)f'(A)]+dE[f(A)-Af'(A)]$.

   Every failure has a witness with at most four input states and two binary
   observations.
4. **[proved]** (Matrix test; verified modulo the conjugate reformulation.) The
   bilinear-majorization test (M) of codex-new-r1-a, Claim 1, is correct in both
   directions. Its conjugate-dual restatement I checked only at the level of the
   interchange of suprema. It is superseded by Claim 3.
5. **[proved]** (New, finite computation.) **Squared Hellinger is not subadditive.**
   - Witness: $P(X{=}1)=1/100$, $P(Y{=}1\mid X{=}0)=7/2970$, $P(Y{=}1\mid X{=}1)=1/10$,
     and $Z$ an independent copy of $Y$ given $X$.
   - With $f=2(\sqrt x-1)^2$:
     $I_f(X;YZ)=0.00311375$ and $I_f(X;Y)=I_f(X;Z)=0.00155326$, so the
     gap is $+7.2253\times10^{-6}$.
6. **[proved]** (New, finite computation.) **Jensen–Shannon and Le Cam are not
   subadditive.**
   - Jensen–Shannon, $f=x\ln x-(1+x)\ln\frac{1+x}{2}$: the same family with
     $\epsilon=1/100$, $s=1/4$ gives gap $+8.0021\times10^{-6}$.
   - Le Cam, $f=(x-1)^2/(x+1)$: $\epsilon=1/100$, $s=1/5$ gives the **exact rational** gap
     $7425162147022478347651256508397846/270838924614089153746554339544359030279
     \approx 2.74\times10^{-5}$.
7. **[proved]** (New, finite computation.) Power generators
   $f_\alpha=(x^\alpha-1)/(\alpha(\alpha-1))$ fail for these $\alpha$: $\alpha=1/4$ (gap
   $7.3\times10^{-5}$), $\alpha=0.6$ (gap $1.59\times10^{-17}$), $\alpha=1.02$ and $1.1$
   (double-rare witnesses, 80 digits), $\alpha=1.5, 2, 3, -1$ (float), and $\alpha=0$ (reverse
   KL, i.e. lautum information). The $\alpha=0$ case agrees with Palomar–Verdú's
   superadditivity of lautum information over memoryless channels.
8. **[sketch]** (New corollary of Claim 3.) Suppose $f$ is $C^1$, $f''(1)$ exists, and
   $f(0)<\infty$, $f'(\infty)<\infty$. Normalise $\tilde f=f-f'(1)(x-1)$. Then
   subadditivity requires
   $$\tilde f(0)+f''(1)\le \tilde f'(\infty).$$
   - For $f_\alpha$ with $0<\alpha<1$ this reads $1-\alpha-\alpha^2\ge0$, that is,
     $\alpha\ge(\sqrt5-1)/2\approx0.618$.
   - Hellinger gives $2+1>2$, JS gives $\ln2+\tfrac12>\ln2$, and Le Cam gives $1+1>1$.
     All three are excluded.
9. **[heuristic]** For $f_\alpha$ the subadditive range might be exactly
   $[(\sqrt5-1)/2,\,1]$. There is no numerical violation for
   $\alpha\in\{0.66,0.7,0.75,0.9,0.99,1\}$, but the
   searches are not exhaustive. The two-atom grid and the random four-atom
   optimiser both missed the $\alpha=1/2$ violation until the asymptotic regime was
   targeted, so "no violation found" is weak evidence. Jeffreys
   ($\tfrac12(x-1)\ln x$), KL, and KL plus a multiple of Hellinger show no violation.
   This is consistent with Polyanskiy–Wu's exact additivity of symmetric-KL information and with
   Abin–Gohari's examples.

## Details

**Claim 1.**
- Product channel to conditionally independent observations: put $X=(X_1,X_2)$. The
  marginal $I_f(X;Y_1)$ equals $I_f(X_1;Y_1)$ because the likelihood $W_1(y_1\mid x_1)/P(y_1)$
  does not depend on $x_2$. The converse takes $X_1=X_2=X$.
- Gap identity: $P(y,z)=q_yr_zE[A_yB_z]$, and the joint likelihood is $A_yB_z/c_{yz}$.
  Use $\sum_z r_z=1$ to write the single terms as double sums.
- Checked in exact rationals on 20 random instances, together with the cancellation
  $\sum q_yr_z[T(A_y,B_z)+T(B_z,A_y)-kd_{yz}]=0$. For this check $f=x^3$, so everything is rational. See
  `code/referee_check.py::exact_checks`.
- The cancellation uses $\sum_z r_z(B_z-1)=0$ pointwise and $\sum_z r_zd_{yz}=0$. Both are
  correct.

**Claim 2.**
- $I_f(X;YZ_t)=\tfrac12(H(t)+H(-t))$. Each summand of $H$ is a perspective of $f$ along an
  affine path, so it is convex in $u$.
- The jump of its one-sided derivatives is $|a(v-m_y)|\,(f'_+(a)-f'_-(a))\ge0$. The
  prefactor derivative $m_yf(a)$ is the same on both sides.
- I recomputed by hand: $q=(1/4,3/4)$, $A_0=(7/2,1,1/6,1)$, $A_1=(1/6,1,23/18,1)$,
  $m=(1/20,-1/60)$, $L=17/400$ and $E|v|=16/400$.
- $I_f(X;Z_t)/t\to\kappa E|v|/2$, and $I_f(X;YZ_t)$ gains at least $\kappa L/2$. Hence the gap$/t$ tends to a limit
  $\ge\kappa/800$.
- Exact check: for $f=|x-1|$ the gap is $t/400$ for $t\in\{1/3,1/7,1/1000\}$.
- Float check: for $f=x\ln x+x^{1.5}-1+\kappa'|x-1|$, gap$/t\to 2\kappa'/800$ as $t\to0$.
  This matches the bound with equality, since the only kink is at 1.
- The two-state corner-at-$r$ witness gives gap$/t\approx0.0020$ ($r=2$) and $0.0028$
  ($r=1/2$) for $x\ln x+0.3(x-r)_\pm$.

**Claim 3, necessity.**
- **First rare-output limit.** Take column $A$ with weight $\lambda$ and complement
  $1-\lambda(A-1)/(1-\lambda)$. As $\lambda\downarrow0$, $(1-\lambda)F(A',B)/\lambda\to-T(B,A)$.
  - This uses $F(1,B)=0$, the symmetry of $F$, and the derivative (3). I re-derived (3):
    $c(u)=1+ud$, and the single-column term has derivative $E[(B-1)]f'(1)=0$.
  - The result is (4): $\sum_zr_zK(A,B_z)\le0$.
- **Existence of $f''(1)$.**
  - Take three uniform states, $v=(1,0,-1)$, $A=1\pm h(1,-1,0)$, and $B_\pm$ with
    weights $s/(s+t)$ and $t/(s+t)$. The column constraint $r_+B_++r_-B_-=1$ holds.
  - The linear terms cancel exactly, and
    $E[(A-1)f'(1+uv)]=\pm\frac h3 f'(1+u)$, using $f'(1)=0$.
  - Both signs give $|D_+(t)-D_-(s)|\to0$ with the two one-sided difference quotients
    of $f'$. The $o(\cdot)$ remainders are one-variable functions of $t$ and of $s$
    separately, so the joint limit is legitimate.
  - Cauchy's criterion then gives a finite common limit.
  - Float check: for $x\ln x+\min(x-1,0)^2$, whose $f''$ jumps at 1, this three-state witness
    gives gap $1.3\times10^{-4}>0$, and brute force also finds violations.
- **Second limit.** $\frac{d}{du}K(A,1+u(B-1))|_0=T(A,B)-kd$.
  - Verified: $\frac{d}{du}T(1+uw,A)|_0=kE[(A-1)w]=kd$, because
    $f'(1+uw)/u\to kw$ and $E[(A-1)(B-1)]=d$.
  - The limit order $\lambda\to0$ first, then $\mu\to0$, matches the proof. Numerically, for
    smooth $f$, gap$/(\lambda\mu)$ converges to the (R)-violation even with $\lambda=\mu$. See the
    WITNESS column of `referee_check.py` and the 80-digit runs.

**Claim 3, sufficiency.**
- With $c$ fixed, LHS$-$RHS is linear in the weights: $F$ is, and $T$ is once $d$ is fixed.
  The four moment constraints $1,EA,EB,EAB$ cut out a compact polytope, and a vertex has at
  most four positive weights. So (R) on four atoms extends to every finite support.
- Averaging over $(y,z)$ kills the right side.
- Boundary cases. If $f(0)=\infty$ and a single-channel zero occurs, the right side is
  infinite. If $f(0)<\infty$, all likelihoods are $\le1/\min_x p_x$. Uniform-noise smoothing and
  continuity of $f$ on $[0,M]$ then pass to the limit. Correct.
- Normalising by $f'(1)(x-1)$ leaves $F$, $T$ and $I_f$ unchanged, which I checked
  directly.
- For KL, RHS$-$LHS$=c\ln c-c+1$. Verified numerically to $2\times10^{-15}$ on 2000 random
  four-atom pairs.

**Claim 4.**
- Sufficiency: split outputs into copies of mass $1/n$. This preserves every ratio, and
  $C=E[ab^\top]$ has unit row and column averages.
- Necessity: the concave envelope $U$ is finite and concave on the relatively open
  domain. A supporting hyperplane exists, and recentring $H$ by $J$ uses $\langle J,C\rangle=1$.
- Both are correct.

**Claims 5–7 (witnesses).** The two-state family is
- $P(X{=}1)=\epsilon$,
- rare output $Y{=}1$ with likelihood column $A=((1-s)/(1-\epsilon),\,s/\epsilon)$ and
  $P(Y{=}1\mid x)=\lambda A(x)$, with $\lambda A(1)=0.1$ (or $0.01$),
- $Z$ an i.i.d. copy of $Y$ given $X$.

Gaps are computed directly from the joint law by `code/bounded_generators_witnesses.py`
(stdlib only):

| generator | $\epsilon$ | $s$ | gap | arithmetic |
|---|---|---|---|---|
| $2(\sqrt x-1)^2$ | 0.01 | 0.3 | $+7.2253\times10^{-6}$ | 80-digit; float64 via two independent formulas agrees to 12 digits |
| $2(\sqrt x-1)^2$ | 0.001 | 0.1 | $+1.918\times10^{-6}$ | 80-digit |
| Jensen–Shannon | 0.01 | 0.25 | $+8.0021\times10^{-6}$ | 80-digit and float64 |
| Le Cam | 1/100 | 1/5 | $+2.7415\times10^{-5}$ | exact rational |
| Le Cam | 1/1000 | 1/5 | $+5.052\times10^{-6}$ | exact rational |
| $f_{1/4}$ | 0.01 | 0.3 | $+7.34\times10^{-5}$ | 80-digit |
| $f_{0.6}$ | $10^{-12}$ | $10^{-3}$ | $+1.59\times10^{-17}$ | 80-digit |

The 80-digit error is about $10^2$ correctly rounded operations on numbers of size at most
$10^{12}$. It sits far below $10^{-50}$, so every sign is certain.

**Claim 8 (sketch).** Take the two-atom diagonal pair $A=B$ above with $\epsilon\to0$ and
then $s\to0$. Here $d\approx s^2/\epsilon$.
- The joint ratios are $\approx 0$ on the bulk atom and $\approx1/\epsilon$ on the rare
  atom. So $F/d\to\tilde f(0)+\tilde f'(\infty)$.
- $E[A(B-1)\tilde f'(A)]/d\to\tilde f'(\infty)$, while $E[\tilde f(A)-A\tilde f'(A)]=O(s)+o(1)$.
- Hence the (R)-violation divided by $d$ tends to
  $\tilde f(0)+\tilde f'(\infty)-2\tilde f'(\infty)+k=\tilde f(0)+k-\tilde f'(\infty)$.
- For $f_\alpha$, $0<\alpha<1$: $\tilde f(0)=1/\alpha$, $\tilde f'(\infty)=1/(1-\alpha)$, $k=1$, which gives
  $(1-\alpha-\alpha^2)/(\alpha(1-\alpha))$.
- Numerically confirmed at 120 digits:
  - $f_\alpha$: limits $0.9998$ ($\alpha=1/2$, predicted 1) and $0.1664$ ($\alpha=0.6$, predicted
    $0.1667$);
  - JS $0.4999\to1/2$, Le Cam $0.9998\to1$, Hellinger $0.9998\to1$;
  - $\alpha\in\{0.66,0.7,0.75,0.9,0.99,1\}$ negative.

What the sketch omits is the uniform control of the error terms, for example $\epsilon M^\alpha$ and
$E[A^\alpha B]/d=O((\epsilon/s)^{1-\alpha})$. That control is routine for each explicit $f$.

## Verification

**Code.** Both scripts are in `attempts/mutual-f-information-subadditivity/code/`.
- `python3 referee_check.py` takes about 4 minutes and needs numpy and scipy. `--quick`
  takes about 2 minutes. Output is saved in `referee_check_output.txt`. The script contains:
  - exact checks of Claims 1–2;
  - corner-rate checks;
  - a table of 20 generators comparing BRUTE (random restarts plus Nelder–Mead over
    $n\le5$ states and $|Y|,|Z|\le3$), CRIT (four-atom (R) optimiser) and WITNESS (the
    channels the proofs build);
  - a power-family scan.
- `python3 bounded_generators_witnesses.py` uses the stdlib only and runs in under a minute.
  It produces the Claims 5–7 table.

**Results.**
- **Agreement.** The two methods agree on every generator once the explicit witnesses are
  included.
  - Brute force found violations for $\chi^2$, $f_\alpha$ with $\alpha\in\{1.1,1.5,2,3,-1\}$, reverse KL,
    $0.9$KL$+0.1\chi^2$, hockey sticks $\gamma\in\{2,1/2\}$, KL$+0.3(x-2)_+$ and the $f''$-jump generator.
    The criterion flags all of these.
  - KL$+0.05|x-1|$, the piecewise-linear generator, Hellinger, JS and Le Cam depend on the
    search budget.
    - In the `--quick` run (15 restarts), brute force found **nothing** for any of them.
    - In the full run (60 restarts, `code/referee_check_output.txt`), it found gaps of
      $6\times10^{-5}$, $0.11$, $3.5\times10^{-5}$, $3.8\times10^{-5}$ and $1.4\times10^{-4}$.
    - The corner witness gives gaps $1.25\times10^{-7}$ (KL$+0.05|x-1|$) and $1.9\times10^{-6}$
      (piecewise linear) at $t=10^{-3}$.
  - The generic four-atom CRIT optimiser **missed** the Hellinger violation. This is the
    only "DISAGREE" row of the full table.
    - Claim 5's explicit witness and the targeted two-atom asymptotics of Claim 8 settle
      that row in favour of the criterion.
    - Le Cam's unbounded CRIT run found $10^{10}$-scale violations, which I confirmed in exact
      rationals.
- **Lesson.** Neither random channel search nor generic optimisation of (R) is a
  reliable certificate of subadditivity. Both depend on the search budget. The violations
  sit in thin or extreme regions: a rare input state with likelihood $\sim1/\epsilon$.
- **Not established.** I did not prove that any generator other than KL satisfies (R), and I
  checked no new positive example. Jeffreys, KL$+c\cdot$Hellinger, $f_{0.75}$ and $f_{0.9}$ pass all
  my searches; that is evidence only.

**Literature.** A delegated agent fetched and read:
- arXiv:2610.21231v1 (Abin–Gohari, 15 Oct 2026);
- arXiv:2608.28556v1 (Cruz–Calmon–Yu);
- arXiv:2601.15639v1 (Abin et al.);
- the Polyanskiy–Wu author copy (16 Aug 2024), §7.8;
- Palomar–Verdú, *Lautum information*, IEEE Trans. IT 2008.

It found:
- Abin–Gohari give only a sufficient condition, Theorem 1, which needs $f\in C^4$ and a
  condition on $g=x^2f''$. They state that it is not a complete characterization. There is no
  differentiability-necessity result and no finite-atom test.
- For pure $f_\alpha$ with $\alpha<1$ their condition (3) fails at $x\to\infty$, because
  $(g'-\eta)^2/(-g'')\sim x^{2-\alpha}$ is superlinear. So Claims 5–8 do not contradict them.
- Polyanskiy–Wu assert that TV information is not subadditive, but the copy read gives no actual
  TV counterexample. Their BSC example is an equality. The corner witness supplies one.
- Cruz–Calmon–Yu treat product-measure tensorization only.
- Searches for "mutual f-information" with subadditivity, necessary/sufficient, Hellinger,
  Jensen–Shannon and total variation found no prior statement of the criterion (R), the
  $C^1$/$f''(1)$ necessity, or the Hellinger/JS/Le Cam counterexamples.

I did not separately search Raginsky's SDPI / $\Phi$-entropy papers, Calmon et al. or Jiao et
al. Priority is therefore "not found in the sources checked", not established.

**Catalog note.** The problem file's bullet on the Latała–Oleszkiewicz class ($\alpha\in[1,2]$)
concerns $\Phi$-entropy tensorization. It must not be read as subadditivity of mutual
$f_\alpha$-information. That fails at every tested $\alpha\in\{1.01,1.02,1.1,1.5,2\}$ (Claim 7).

## Dead ends

- **Random brute-force channel search as an independent check.** With 15 restarts it
  reported "ok" for five generators that are provably not subadditive: small corners,
  Hellinger, JS and Le Cam. With 60 restarts it found them. Its "ok" verdicts were dropped
  as evidence.
- **Generic four-atom Nelder–Mead on (R) with bounded log-ratios.** It also missed the
  bounded-generator violations, because these need $\epsilon\to0$ with $s=\epsilon M$ fixed.
  Targeting the two-atom rare-state family (Claim 8) fixed this.
- **Exact power-family threshold.** I did not determine whether $f_\alpha$ is subadditive on all of
  $[(\sqrt5-1)/2,1]$. Near the threshold the (R)-violation vanishes only asymptotically, and a
  fine scan near $\alpha\approx0.62$ was not completed in this session.

## References

- [2026-12-12-codex-new-r1-a.md](2026-12-12-codex-new-r1-a.md): matrix test (M), and the scalar test
  (R) under differentiability at 1.
- [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md): corner-at-1 witness and the
  unconditional four-atom criterion.
- H. Abin and A. Gohari, "On the subadditivity of mutual f-information," arXiv:2610.21231v1, Oct.
  2026. Read via the delegated fetch: Thm. 1, Cor. 1, Ex. 1.
- R. Cruz, F. P. Calmon and Yu, "A complete characterization of tensorizable f-divergences,"
  arXiv:2608.28556v1, Aug. 2026. Abstract and main theorems only.
- H. Abin et al., "A class of subadditive information measures and their applications,"
  arXiv:2601.15639v1, 2026. Abstract.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, CUP 2025. Author copy
  dated 16 Aug 2024, §7.8, pp. 135–136, including (7.51).
- D. P. Palomar and S. Verdú, "Lautum information," IEEE Trans. Inf. Theory, vol. 54, no. 3,
  2008, Thm. 3.
