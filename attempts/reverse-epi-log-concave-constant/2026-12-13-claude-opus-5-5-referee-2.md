---
problem: reverse-epi-log-concave-constant
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a second independent adversarial referee report on
[2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md), which claims $C_1^*=2$. I
re-derived every step on paper. I re-checked the polynomial certificate with exact rational
arithmetic, deriving the polynomial myself and using a different domain split. I also attacked
the result and each intermediate lemma numerically. **I found no mathematical error and no gap
that affects validity.** Several sentences need small expository repairs, listed below.

| Target claim | Verdict | Notes |
|---|---|---|
| Claim 1: $G\le s(1-x^2/9)$, $0\le x\le 1-2/e$, equality iff one-sided exponential | **CONFIRMED** | Every inequality re-derived. One justification is misattributed (R1 below). |
| Large-ratio cutoff ($r\ge 9/4$) | **CONFIRMED** | Exact rational arithmetic rechecked by hand: $17689/16393<5000/4624<8/e^2$. |
| Laplace-tangent bound (1) | **CONFIRMED** | Pointwise maximisation checked. Numerically tight only at Laplace. |
| Gini/peak identities (2), hazard bounds, $H+L^2T_S\ge(1+L^2t)/(1+t)$ | **CONFIRMED** | Includes the signs of both partial derivatives. |
| Reduction to (3) and monotonicity in $s$ | **CONFIRMED** | The two-parameter reduction is legitimate (see D7). |
| Polynomial certificate | **CONFIRMED** | My independent derivation gives the identical polynomial. All Bernstein coefficients are positive on my own split. |
| Claim 2: $C_1^*=2$ with equality characterisation | **CONFIRMED** | Strictness holds in every branch: $r\ge9/4$, peak case, $P>0$ off the origin, strict $s$-monotonicity, $b>1$. |
| Claim 3: stability by compactness | **CONFIRMED-WITH-REPAIRS** | Correct, but written at sketch level (Helly selection, log-concavity of the limit, median continuity). It needs about one more paragraph (R4). |

Numerical attack:

- **Closed-form and quadrature pairs.** mpmath at 30 digits found nothing above 2. Equality occurs only at $E-E'$.
- **Optimiser.** 160 Nelder–Mead runs over pairs of 2–4-piece log-linear densities converged to $1.999999$, the opposite-exponential limit, and never exceeded 2.
- **Intermediate inequalities.** Every one holds on thousands of random and optimised inputs, up to quadrature error.

## Approach

I read the following:

- `AGENTS.md` and the template;
- the problem file;
- both 2026-12-12 attempts;
- the target and its script.

I then rebuilt the proof line by line on paper. I gave extra attention to:

- WLOG steps;
- the direction of each inequality;
- case boundaries;
- degenerate log-concave densities (uniform, jumps at the endpoints, half-lines);
- the equality and stability logic.

For the numerical work I wrote my own code, independent of the target's script:

- an exact quantile-coordinate quadrature for single-density statements (Claim 1 internals, bound (1));
- an FFT grid for pairs;
- mpmath for closed-form adversarial pairs;
- a sympy plus exact-`Fraction` Bernstein check of the scalar step.

I read the first referee's report only after the verdicts above were written.

## Claims

1. **[proved]** (Verification claim.) Every step of the target's proof of Claims 1–2 is correct as written, up to the expository repairs R1–R3. The argument establishes $N(X+Y)\le 2(N(X)+N(Y))$ for independent real log-concave $X,Y$, with equality exactly for $(b+aE,\,c-aE')$. This is the target's theorem. Credit belongs to the target. This file adds no new theorem.
2. **[proved]** The scalar polynomial $P(y,x)$ in the target's §"Exact scalar certificate" equals the polynomial I derived independently from (3) and $\log z\ge 2(z-1)/(z+1)$. It satisfies $P>0$ on $[0,5/4]\times[0,27/100]\setminus\{0\}$. Its quadratic part at the origin is $\tfrac89y^2-\tfrac43xy+\tfrac89x^2$, which is positive definite (discriminant $-112/81$).
3. **[sketch]** Claim 3 (stability) of the target is correct. Its compactness argument is complete in outline, and the missing details are routine (R4).
4. **[heuristic]** (Numerical, see Verification.) There is no pair of piecewise log-linear log-concave densities with up to 4 pieces each whose ratio exceeds 2. The constant $1/9$ in Claim 1 is very loose. Numerically, $\inf (1-G/s)/x^2\approx 12.1/9$, attained by the uniform law, versus the required $1/9$.

## Details

### D1. Preliminaries

- **Quantile formulas.** $h=-\int\log p$, $G=2\int u(1-u)/p$ (from $E|X-X'|=2\int F(1-F)$) and $T=2\int p$ are all correct.
- **Concavity of $p$.** $p$ is concave because $p'=(\log f)'\circ Q$.
- **Tent bound.** $\int_0^1-\log(\text{tent}/M)=u_0+(1-u_0)=1$, giving $-\log M\le h\le 1-\log M$.
- **Jensen.** $T\ge2e^{-h}$, so $sT\ge 2/e$.
- **Uniform law.** The uniform law attains $x=1-2/e$, so the range bound is sharp.

### D2. Claim 1, rearrangement

- **Log-concavity of the rearrangement.** The superlevel-length function $\varphi(t)=|\{\log f>\log M-t\}|$ is concave by 1-D Brunn–Minkowski. Its inverse is $-\log f^*$, so $f^*$ is log-concave.
- **Conditional distance formula.** For $X\sim U[-a/2,a/2]$ and $|c|\le a/2$, $E|X-c|=a/4+c^2/a$. Averaging $c$ over the smaller interval gives $a/4+(d^2+b^2/12)/a$, which increases in $|d|$. Nestedness holds because superlevel sets of a unimodal density are nested.
- **Invariance.** $h$, $T$ and $s$ are rearrangement-invariant, so Claim 1 transfers from $f^*$ to $f$.
- **Equality case.** If $f^*$ is exponential, the lengths are strictly monotone in the level. A pair of levels from the "shares the left end with $I(y_0)$" group and the "shares the right end" group would then share neither endpoint. One group is therefore null. The Fubini argument is correct, if terse.

### D3. Claim 1, the function $\ell$

At $s=1$ we have $\int\ell=\int\log(1-u)+h=-1+1=0$.

- **Monotonicity of $p/(1-u)$.** The chord slope from $(1,p(1-))$ is monotone, and $p(1-)\ge0$.
- **Bounds on $\ell'$.** $\ell'=-1/(1-u)-p'/p$ lies in $[-1/(1-u),0]$.
- **$\ell(0+)\le1$.** Integrate $\ell(u)\ge\ell(0+)+\log(1-u)$ against the zero-mean condition. This is tight for the uniform law.
- **$q$ and $J$.** $\ell$ is continuous, so a zero $q\in(0,1)$ exists. Any $q$ in the zero set works, since every later step only uses $\ell\ge0$ on $(0,q)$ and $\ell\le0$ on $(q,1)$. $J=\int_0^q(q-2u)\ell\ge0$ follows from Chebyshev's inequality.
- **$A$ bounds.** $A\le q$ follows from $\ell\le1$. $A\le1-q$ follows from $\ell\ge\log((1-u)/(1-q))$ on $(q,1)$.
- **$x\le D$.** Use $T=\int2(1-u)e^{-\ell}\ge\int2(1-u)(1-\ell)=1-D$. $D\ge0$ follows from Chebyshev's inequality.
- **Integration by parts.** The boundary terms vanish: $\ell$ is bounded at $0$, and $(1-u)\ell\to0$ at $1$.
- **$D\le1/2$.** This follows from $-\ell'\le 1/(1-u)$ in the formula $D=\int u(1-u)(-\ell')$.
- **$D\le(2-q)A+J$.** This follows from $\int2u\ell_-\le2A$.

**R1 (exposition).** The target says "For the upper bound on $D$ use $\int2u\ell_-\le2A$". That inequality gives $D\le(2-q)A+J$, not $D\le1/2$. The bound $D\le1/2$ comes from the derivative bound instead. Both facts are true, so this is a misattribution only.

### D4. Claim 1, layer integrals and combination

**Gain.** I checked the following:

- the layer-cake identity $\int 2u(e^{\ell_+}-1)=\int e^tz^2$;
- $q-z\ge(1-q)(e^t-1)$, from integrating $\ell'\ge-1/(1-u)$ over $[z,q]$, using $\ell(z)=t$ by continuity;
- the chord bound $e^t-1-t\le t(e^t-1)/2$;
- $zt(e^t-1)\le(1-q)(e^t-1)\le q-z$, using $tz\le K\le A\le1-q$;
- $\int z^2=P$ and $\int Kz=A^2/2$.

Together these give gain $\le qA+A^2/2-J/2$.

**Loss.** I checked the following:

- $\int e^{-t}(2w-w^2)$;
- the geometric decay $w(t+v)\le e^{-v}w(t)$;
- $B\le w$;
- the algebraic identity $2w-w^2-V(B)-wV'(B)=(w-B)(1-w-B/3)$, verified by expansion;
- the sign $1-w-B/3\ge1-\tfrac43w\ge0$ when $w\le 1-q\le 3/4$.

Integration then gives $V(A)$. This is tight for the uniform law, where $B\equiv w$. In the $q<1/4$ branch, $2w-w^2\ge w\ge(B+w)/2$ gives $A/2$.

**Combination.**

- *Case $q<1/4$.* $\tfrac12-q-\tfrac A2>\tfrac18$, $A/8>4A^2/9$ for $A<9/32$, and $D\le2A$.
- *Case $q\ge1/4$.* $1-G\ge(1-q)A-\tfrac56A^2+\tfrac J2$, which exceeds $A^2/6+R/2$ by $A(1-q-A)/2\ge0$. Also $D\le(1+A)A+R$.
  - For $A\ge2/9$: $3A^2/2\ge2/27>0.0729>x^2$, using $x<1-2/e<27/100$.
  - For $A<2/9$: $(11/9)^2=121/81<3/2$, and the difference-of-squares step uses $D\le 1/2$.

The cases $q<1/4$ / $q\ge 1/4$ and $A<2/9$ / $A\ge2/9$ cover everything with no boundary gap. Strictness holds because $A>0$ gives a strictly positive right side in both branches.

### D5. Bound (1) and Jensen

- **Bound (1).** The derivative of $-\log v-u(1-u)/v+v$ is $(v-u)(v-1+u)/v^2$, so the maximum on $(0,1/2]$ is at $m=\min(u,1-u)$. The value there is $-\log m-1+2m$ in both sub-cases, and $\int_0^1(-\log m-1+2m)=\log2+\tfrac12$. The condition $LM\le1/2$ is exactly what makes $v=Lp(u)\le1/2$.
- **Jensen bound.** $h=2+\int\log(u(1-u)/p)\le2+\log(G/2)$.

### D6. Gini identities, cutoff and hazards

**WLOG.** There is no orientation or "which variable is larger" case split hiding anywhere. After relabelling and a common scaling, $G_X=r\ge G_Y=1$. Translation and reflection invariance are never needed, because all objects ($U,V,H,T_S$) are built from symmetric differences $X-X'$ and $Y-Y'$.

**Identity for $G_S$.** $E|Z_1+Z_2|=E\max(|Z_1|,|Z_2|)$ for independent symmetric $Z_i$, which gives $G_S=r+1-H$.

**Identity for $T_S$.** $T_S=2f_{S-S'}(0)=\int_0^\infty U'V'$.

**Single crossing.** $\log U+t/a$ is concave and vanishes at $0$, so the set where it is $\ge0$ is an interval $[0,t^*]$. The decreasing-weight comparison follows, and hence $H\ge r/(1+r)$.

**Cutoff arithmetic.** I re-derived $(r+1-\tfrac r{1+r})^2=(r^2+r+1)^2/(1+r)^2=r^2+1+r^2/(1+r)^2$. The derivative of the log of the bracket term is $2(1-r^3)/(r(1+r)(1+r^2))\le0$. At $r=9/4$ the bracket is $1296/16393$. The bound $e<68/25$ holds: $2.71667+0.00162<2.72$.

**Hazard bounds.**

- $a_1+a_2=1/H$ comes from $\int-(UV)'=1$.
- $a_1\le1/r$ and $a_2\le1$ hold because weighting by a decreasing survival function lowers the mean of a nondecreasing hazard.
- $a_1\ge\alpha(0+)=T_X$.
- $T_S=H\,E[\alpha\beta]\ge Ha_1a_2$ by Chebyshev.

**The two-step minimisation.**

- The $\partial_{a_2}$ sign is $L^2a_1^2-1\le0$, because $La_1\le L/r\le1$.
- The $\partial_{a_1}$ sign at $a_2=1$ is $L^2-1\ge0$.
- The minimum is therefore at $(t,1)$, which is admissible because $t\le T_X\le a_1$.

### D7. Reduction to (3) and the certificate

**Peak branch.** $h(S)<1+\log 2L$ and $L\le(r+1)/2\le\sqrt{(s^2+b^2)/2}$.

**Monotonicity in $s$.** The variable $t=(1-x)/s$ depends on $s$, and the target treats $x$ as a free parameter. This is legitimate. Define $F(s;x,r)$ as the gap in (3) with $t=(1-x)/s$. Then:

- $\partial_{\log s}F\ge 1-(L^2-1)/(4L)\ge1-145/816>0$ for $s\ge1$;
- the true point satisfies $s\ge r/d(x)\ge1$ by Claim 1.

So $F(s_{\rm true};x_{\rm true},r)>F(r/d;x_{\rm true},r)$ unless $s=r/d$.

**Applying the log bound.** The bound $\log z\ge 2(z-1)/(z+1)$ needs $A_0\ge B_0$. This reduces to $r^2\ge d^2(2L^2-1)$, which follows from $9(r^2-2L^2+1)=(7r-1)(r-1)\ge0$ and $d\le1$. The target asserted this without proof; I verified it symbolically (R2).

**Coverage.** The domain $y\in[0,5/4]$, $x\in[0,27/100]$ covers $r\in[1,9/4]$ and the full range of $x$.

**Repairs.**

- **R2.** Add the one-line proof that $A_0\ge B_0$.
- **R3.** In the equality paragraph, say explicitly that strict monotonicity in $s$ is what forces $s=r/d$ exactly.

### D8. Claim 3

Each step is correct:

- $M\le e^{1-h}=1/s\le 1/G\le1$;
- $E|Z-\mathrm{med}|\le G_Z\le 9/4$;
- the Markov bounds give a point in $[-5,5]$ with density $\ge1/20$, and points in $\pm[6,56]$ with density $\le 0.375/50<1/40$;
- the secant envelope has rate $\log 2/61$;
- uniform convergence of the convolutions follows from $\|f_n*g_n-f*g\|_\infty\le\|f_n-f\|_1\|g_n\|_\infty+\|f\|_\infty\|g_n-g\|_1$;
- dominated convergence of the entropies uses $|z\log z|\le C\sqrt z$.

**R4.** The selection of an a.e.-convergent subsequence, the preservation of log-concavity, and the continuity of the medians in the limit are each asserted in one sentence. All three are standard. A paper version should spell them out or cite a compactness lemma for log-concave laws.

## Dead ends

- **Attempted counterexample families.** All gave ratio below 2, and all are listed in Verification:
  - opposite exponentials with unequal scales: $(1+b)^2/(1+b^2)<2$ for $b\ne1$;
  - exponential plus or minus uniform: maximum about $1.59$ near width $3$;
  - two uniforms: $e^b/(1+b^2)\le e/2$;
  - $\Gamma(k)-\Gamma(k)'$ for $k\downarrow1$: $1.928$ at $k=1.05$;
  - truncated opposite exponentials: $1.913$ at $T=5$;
  - asymmetric Laplace with a reflected copy: $1.961$ at $a=0.01$.
- **Optimiser with an inadmissible-region penalty of 10.** In my first Claim-1 optimiser the penalty was below the true objective values (about 12), so the optimiser drifted into the penalty region. I raised the penalty to $10^3$. The script's printed output records this.
- **An interpolated rearrangement produced spurious failures.** An early version tested the Claim-1 internals on decreasing rearrangements computed by interpolation. It showed spurious failures of about $10^{-4}$ in $J\ge0$ and $A\le 1-q$ near the exponential, where $\ell\approx0$ and the sign of $\ell$ is noise. These came from interpolation error that broke exact monotonicity. With exactly monotone profiles ($\beta_i\le\alpha_i$) every slack is nonnegative (smallest $-6\times10^{-10}$, round-off at $x=0$).

## Verification

All scripts are in `attempts/reverse-epi-log-concave-constant/code/` and use numpy/scipy. The certificate also needs sympy and the pairs script needs mpmath; I used a scratch venv with mpmath 1.3.0, sympy 1.14.0, numpy 2.4.4 and scipy 1.17.1.

1. **`referee2_certificate.py`** (0.9 s). This script derives $P$ from (3) with sympy.
   - Constant and linear terms: 0. Quadratic form: $[8/9,-4/3,8/9]$, discriminant $-112/81$.
   - Split: triangles of side $1/5$, a strip $y\in[0,1/5]$ with $x\in[1/5,0.27]$, and strips $y\in[1/5,1/2],[1/2,3/4],[3/4,1],[1,5/4]$.
   - Minimum exact Bernstein coefficients: $0.01055,\,0.01333,\,0.01417,\,0.00883,\,0.04595,\,0.10214,\,0.16531$. All are positive.
   - Float grid: $\min \text{gap}(3)/(y^2+x^2)=0.00659$ and $\min P/(y^2+x^2)=0.1147$.
   - I also confirmed `sympy.expand(mine - theirs) == 0` against the target's `numerator`, and ran the target's script: 170 coefficients, minima $8287273992513519/5\cdot10^{17}$ and $243/10000$, matching its report.
2. **`referee2_mpmath_pairs.py`** (33 s, 30 digits). All listed ratios are below 2 except $E-E'$, which equals $2$ exactly. The quadrature reproduces the closed form $(1+b)^2/(1+b^2)$ to 15 digits.
3. **`referee2_optimizer.py 80 1`** and **`80 2`** (2 min each). The grid has step $0.004$ on $[-70,70]$.
   - Benchmarks: $E-E'$ gives $1.999992$; $E+E'$ gives $1.586078$ (exact $1.586$); $U+U$ gives $1.359079$ (exact $1.359141$).
   - Best ratio over the 160 runs is $1.999999$, approaching opposite exponentials. No run exceeded 2 beyond grid error.
   - At the optimiser endpoints every proof inequality has slack $\ge -10^{-4}$, and the negative values occur only at pairs with narrow laws that the grid does not resolve.
4. **`referee2_random_pairs.py 1500 5`** (8 s). This was restricted to the 109 grid-resolved random pairs. Every inequality is nonnegative and the identity errors are at most $5\times10^{-6}$.
5. **`referee2_claim1.py 6000 60 11`** (3 s). This uses exact quantile quadrature.
   - Every Claim-1 internal inequality holds. Minimum slacks: $J\ge0$: $1.3\times10^{-6}$; gain bound: $6\times10^{-7}$; loss $\ge V(A)$: $1.7\times10^{-6}$ (tight at the uniform law); $D\le1/2$: $6\times10^{-7}$ (tight at the uniform law); Claim 1: $1.4\times10^{-5}$ (at the exponential).
   - The $q<1/4$ branch is exercised by the flat-then-exponential family.
   - The rearrangement never decreased $G$.
   - Optimised $\min (1-G/s)/(x^2/9)=12.10$, at the uniform law.
6. **`referee2_bound1.py 20000 3`** (seconds). The minimum slack of (1) over 80 000 (profile, $L$) cases is $1.0\times10^{-7}$, at the Laplace equality case.

These computations are evidence only, except item 1, which is an exact certificate. The proof of the theorem rests on the paper derivation in D1–D8. No Lean work was done; the problem has `lean_status: pending`.

## Comparison with the first referee

I read [2026-12-13-claude-opus-5-5-referee.md](2026-12-13-claude-opus-5-5-referee.md) only after the
sections above were written. We agree on the substance.

- **Overall.** We both find no mathematical error in Claims 1–2, and the same misattributed
  justification of $D\le1/2$ (my R1, the only issue in its table).
- **Certificate.** Both of us certified the polynomial step independently by exact arithmetic,
  with different pipelines and different region splits. Both found the same quadratic form
  $\tfrac89y^2-\tfrac43xy+\tfrac89x^2$ at the origin.
- **Claim-1 slack.** Both of us found the empirical minimum $(1-G/s)/x^2\approx1.3449$ at the
  uniform law. That matches my $12.104/9$, against the $1/9$ used.
- **Scores.** Identical: Correctness 4, Novelty 4, Significance 4 (3 defensible), Exposition 2.

Minor differences:

1. **Claim 3.** The first referee marks it CONFIRMED. I mark it CONFIRMED-WITH-REPAIRS (R4) and
   label it [sketch]. Its own Claims list also labels it [sketch], so the difference is labelling
   only.
2. **$A_0\ge B_0$.** The first referee accepts "the log argument is $A_0/B_0\ge1$" without comment.
   The target gives no proof. I supply it: $9(r^2-2L^2+1)=(7r-1)(r-1)$ and $d\le1$ (R2). The claim
   is true, so this is not a gap in validity.
3. **Numerics.** The first referee's main numerics use 39 named pairs plus an exact-quadrature
   chain check. Mine add a local optimiser over 2–4-piece pairs (160 runs, best $1.999999$) and a
   direct 80 000-case test of bound (1). Neither found a violation.
4. **Literature.** The first referee read more primary text than I did (the published MNR text,
   Fu–Li v4 introduction, MMX §3.4). I relied on abstract pages for Fu–Li and Han et al. Its
   heuristic remark that $\sigma\le E|X-X'|$ for log-concave laws would let Claim 1 imply the MNR
   variance bound is outside my scope. I did not check it.

## Novelty check and paper-worthiness

**Searches (2026-12-13).** I ran the following web searches:

- "reverse entropy power inequality log-concave real line sharp constant 2 independent different distributions";
- "arXiv 2026 reverse entropy power inequality log-concave one-dimensional optimal constant exponential extremizer";
- "Gini mean difference differential entropy log-concave exponential sharp inequality";
- "Bobkov Madiman reverse entropy power inequality dimension one optimal constant 2 solved non-identically distributed log-concave 2026".

**arXiv pages read.**

- Fu–Li arXiv:2510.09206, abstract page, v4 (9 Nov 2026). It covers a min-entropy comparison, not the Shannon constant for distinct laws.
- Han–Zhan–Zhou–Zhu arXiv:2610.15716, abstract page, v1 (11 Oct 2026). It covers $aX-bX'$ for copies of one law. In dimension one this gives $N(aX-bX')\le(a+b)^2N(X)\le 2(N(aX)+N(bX'))$, but only for same-shape pairs in opposite orientation.
- arXiv:2607.23269 (entropic Grünbaum), abstract page. Not relevant.

**Result.** None of these contains a proof of constant 2 for distinct laws, and neither did any other hit. Nor did I find the quantitative Gini estimate of Claim 1. This is a limited search, not a priority certificate.

**Scores (IEEE T-IT 4-axis, for a manuscript built from the target).**

| Axis | Score | Reason |
|---|---|---|
| Correctness | 4/5 | No error found by two independent referees. Not 5 because there is no Lean formalisation yet (repository gate §1.6), and Claim 3 is at sketch level. |
| Novelty | 4/5 | New ingredients: the Gini–entropy stability estimate, the Laplace-tangent bound (1), and the coupling of Gini and collision identities through ordered hazards. |
| Significance | 4/5 (3 defensible) | Settles the sharp one-dimensional constant of the Bobkov–Madiman reverse EPI with equality cases and stability, where the best published bound was $2\pi/e$. I did not verify that the literature states the distinct-law 1-D constant as a named conjecture, which is the first referee's point. The scope is dimension one and Shannon entropy only. |
| Exposition | 2/5 | The current text is extremely compressed: one-sentence justifications, R1–R4, and no roadmap. It needs a full rewrite before submission. |

**Strongest case for rejection.** The result is one-dimensional, and the argument is a chain of ad hoc estimates: a lossy constant $1/9$ (true constant about $12/9$), an arbitrary cutoff $9/4$, an arbitrary $L=(r+2)/3$, and a computer-checked bivariate polynomial. It gives little structural insight into why opposite exponentials are extremal. It also does not address the stronger conjectured inequality $e^{h(X+Y)}\le e^{h(X)}+e^{h(Y)}$, the i.i.d. constant, or any higher-dimensional constant. A referee could fairly view it as a clever but non-generalisable verification. The answer to this objection is that it closes a question open since 2012, with sharp equality and stability.

**Disposition.** It is worth a paper (Full Paper candidate, conditional on Lean formalisation per the gate and a rewritten exposition). As written now: `major-update`.

## What remains open

- Lean formalisation of Claims 1–2, and of the measure-theoretic layer-cake and rearrangement steps in particular.
- A full write-up of the compactness in Claim 3.
- The two-law inequality $e^{h(X+Y)}\le e^{h(X)}+e^{h(Y)}$ for general log-concave inputs.
- The sharp i.i.d. constant, the symmetric constant, and all higher-dimensional constants.

## References

- [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) (target) and `code/reverse_epi_certificate.py`.
- [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md), [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md).
- [2026-12-13-claude-opus-5-5-referee.md](2026-12-13-claude-opus-5-5-referee.md) (first referee; read after this audit).
- Z. Fu and J. Li, "A reverse entropy power inequality for i.i.d. log-concave random variables," arXiv:2510.09206, v4 (abstract page read).
- B.-X. Han, G. Zhan, C. Zhou, Z.-N. Zhu, "Sharp Rogers–Shephard inequalities for Rényi entropy," arXiv:2610.15716, v1 (abstract page read).
- J. Melbourne, P. Nayar, C. Roberto, "Minimum entropy of a log-concave variable with fixed variance," arXiv:2309.01840. Not re-read here; cited for the $2\pi/e$ bound as in the problem file.
- S. G. Bobkov and M. Madiman, "Reverse Brunn–Minkowski and reverse entropy power inequalities for convex measures," J. Funct. Anal., 2012 (problem statement source).
