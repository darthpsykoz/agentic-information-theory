---
problem: renyi-epi-fixed-dimension
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
`2026-12-14-codex-scheduled.md` (the "target"). The target claims two things for
$c^*(2,1)$. First, the extremizers are classified up to translations and common dilation.
Second, the constant is enclosed to 32 decimal places by a rational certificate.

**Verdict.** I re-derived every step by hand and found **no mathematical error**. I also
re-implemented every finite check independently: exact rationals, sympy Sturm root counting
and `mpmath.iv` intervals, with no code shared with `order_two.py`. All checks pass, so both
claims stand as stated.

The target imports one unverified input, the imbalance exclusion $U/V<1.05$ of
`2026-12-12-codex-new-r1-c.md`. I re-derived that argument and re-certified it with new code.
That closes the dependency at the level of this audit. The dependency on the 2026-12-08
attainment theorem, which led the 2026-12-13 referee to archive, is also removed. The target
re-proves attainment and the Euler–Lagrange equations in specialized form, and I checked that
proof.

**Sharpening** [proved, by the target's argument plus new exact certificates]. I replaced the
degree-26 trial with a degree-42 trial found by Newton collocation. That raises the rigorous
enclosure from **32 to 92 decimal places**:
$$
c^*(2,1)=0.95417446932176931336638884615398602205754143258301781243332284997936878538759931430950412509\ldots
$$
These are the first 92 digits, certified. At its own degree the target's trial is also far
from optimal: Newton collocation at degree 26 lowers the residual from $9.8\cdot10^{-19}$ to
$1.4\cdot10^{-25}$.

| Target claim | Verdict |
|---|---|
| 1a. Unique even nonincreasing maximizer $u$ of $J$ at unit mass and unit squared norm | **PASS** |
| 1b. Every minimizer is a pair of separate translates of $(S_su,S_su)$, $s>0$ (equal scales) | **PASS** (relies on the 12-12 imbalance exclusion, independently re-verified here) |
| 1c. $c^*(2,1)=1/(2j^2)\in(0.95417446932176931336638884615398,\ \ldots399)$ | **PASS**; sharpened to 92 digits |
| 2. Thresholded triple-convolution iteration converges, $\|u_n-u\|_2\le3\cdot10^{-17}4^{-n}$ | **PASS** (the contraction is in fact below $0.2$ per step) |
| Imported: 12-12 Claim 2 ($U/V<1.05$ for every minimizer) | **PASS** (math re-derived; new certificate covers $[1.05,4.6]$ with 946+188 boxes) |

**Scores (IEEE T-IT axes):** Correctness 4/5 (capped, since no Lean); Novelty 4/5;
Significance 3/5; Exposition 2/5.
**Recommendation: Draft as Note.** See the end of this file for the results a manuscript may
include.

## Approach

1. **Which inequality.** The problem file defines
   $c^*(\alpha,d)=\inf N_\alpha(X+Y)/(N_\alpha(X)+N_\alpha(Y))$. This is the linear form
   (exponent $\lambda=1$) with **two** independent summands, possibly differently distributed.
   The entropy power is $N_\alpha=\exp(\tfrac2d h_\alpha)$ with no $2\pi e$ factor; the
   constant ratio is unaffected by that choice.
   - At $\alpha=2$, $d=1$: $N_2(f)=(\int f^2)^{-2}$.
   - The ratio is $1/[M^2(U^{-2}+V^{-2})]$ with $U=\int f^2$, $V=\int g^2$, $M=\int(f*g)^2$.
   - For identical inputs at unit mass and unit norm it equals $1/(2J(f)^2)$. So
     $c^*(2,1)=1/(2j^2)$ is exactly the claim that minimizers have equal inputs.

   The target uses this normalization throughout. There is no frozen Lean statement
   (`lean_status: pending`); `RenyiEntropyPowerSharp.lean` encodes the dimension-free bound
   and is out of scope.
2. I audited the target line by line (Details §A–§G). I then audited the imported 12-12
   exclusion (§H).
3. I wrote independent code (Verification) and ran a sharpening search (§I).
4. I read the primary literature listed in the Primary-source log.

## Claims (referee's own)

1. **[proved]** All of the target's displayed inequalities hold as stated. This rests on the
   hand re-derivations in §A–§G and the independent exact checks in
   `code/referee_order_two_exact.py` and `code/referee_scale_test.py`.
2. **[proved]** The 12-12 imbalance exclusion holds: every minimizing pair has
   $\max(U,V)/\min(U,V)<1.05$. The argument is re-derived in §H and certified by
   `code/referee_ratio_exclusion.py`.
3. **[proved]** The residual in (3) has rigorous sup $\le 9.81\cdot10^{-19}$ (Bernstein
   subdivision). This is sharper than the target's sum-of-absolute-coefficients bound
   $1.64\cdot10^{-18}$ and its stated $\epsilon=2\cdot10^{-18}$. It does not add a 33rd
   digit with the target's trial, because the enclosure straddles $\ldots398600$.
4. **[proved]** The 92-digit enclosure above holds, with
   $0\le j-J(v_{42})\le 1.9\cdot10^{-93}$ for the degree-42 trial in
   `code/referee_trial_n21.txt`. The residual sup is $\le1.147\cdot10^{-47}$, and
   $\|u-v_{42}\|_2\le 4\epsilon\sqrt L/0.42<1.4\cdot10^{-46}$.
5. **[heuristic]** Even-polynomial collocation residuals decay geometrically:
   $1.4\cdot10^{-25}$, $2.9\cdot10^{-36}$ and $1.1\cdot10^{-47}$ at degrees 26, 34 and 42.
   This suggests $u$ extends analytically past $[-r,r]$, and arbitrarily many digits are
   cheap. This is evidence only.

## Details

### A. Existence (target §"Normalization and first variation")

- **Rearrangement.** Rearrangement does not decrease $M$, by Riesz plus $L^2$ duality.
- **Ruling out degenerate scales.** The target writes "$M\le V$". In fact
  $M\le\min(U,V)$ by Young's inequality $\|f*g\|_2\le\|f\|_1\|g\|_2$. With the normalization
  $U+V=2$ (by common dilation, which must be stated), this gives ratio
  $\ge U^2/(U^2+V^2)\to1>c^*$ if $V\to0$. So both norms stay bounded below.
- **Domination.** The bound $\min((2|x|)^{-1},|x|^{-1/2})$ needs $U\le2$, which holds under
  that normalization.
- **Compactness.** The domination bound to the power $4/3$ is integrable, so Helly selection
  plus dominated convergence give $L^{4/3}$ convergence. Young's inequality with
  $(4/3,4/3;2)$ then gives $L^2$ convergence of $f*g$.
- **Mass restoration.** I re-derived the mass-restoration bound
  $1/[M^2(n^{-4}U^{-2}+m^{-4}V^{-2})]$. It is correct. Any loss of mass or norm strictly
  improves the limit, which is impossible at the infimum. The identical-input problem works
  the same way.
- **This removes the 12-08 dependency** that the 2026-12-13 referee flagged. The argument is
  compressed (repair R1) but complete.

### B. Euler–Lagrange equation (2) and the support bounds

- **Weights.** $w=N(f)/(N(f)+N(g))=V^2/(U^2+V^2)$. This matches the 12-08 equations at
  $\alpha=2$, $\beta=1$. With $f$ even, $\check g*H=g*f*g=f*g*g$.
- **Identical-input case.** At $w=1/2$, $U=1$, $M=j$ the equation reads
  $T_u=j(1+u)/2$ on $\{u>0\}$ and $T_u\le j/2$ elsewhere. This is the exact inequality used
  in (8) and in Claim 2.
- **Support bounds.** Integrating (2) over the positive set gives the stated
  $L_f,L_g$ bounds.
- **Lower bound on $M$.** Comparing with $(v,v)$ gives
  $M\ge J(v)(1-e^2)/\sqrt{1+e^2}\ge J(v)(1-1.5e^2)$.
- **Support length.** The worst bound over $e\in[0,1/40]$ is $1.7774<2.06$. I proved this
  exactly by Sturm counting on the numerators.

### C. Localization (4)

- **Periodization and Parseval.** The identity $S=(PU-1)/2$ and the inequality
  $(PM-1)/2\le\sum f_k^2g_k^2$ are correct (periodization only adds nonnegative cross terms).
  The coefficient $f_1$ dominates all $|f_k|$ because $|\sin k\theta|\le k\sin\theta$ on
  $[0,\pi]$, given support inside the centred period.
- **Cap constants.** I re-derived $b=(s-zc)/\pi$ and $q=(z/2-3sc/2+zc^2)/\pi$.
- **Completing the square.** The completed-square cap
  $f_1\le c+\tfrac12(PbU+q/b)-\tfrac12Pb\|f-W\|^2$ is correct.
- **Majorization.** The two-term majorant needs $x^2\ge S/2$, which holds since $x\ge.688$
  and $S<.556$. The rearrangement plus summation-by-parts argument is correct.
- **Cap-lowering step.** $\partial H/\partial x=2x(2y^2-R)\ge.53$ along the path. So a drop
  of $.002$ would save more than $.00086$, giving gap $<.00163$.
- **Exact check of the gap polynomial.** I re-checked it with Sturm counting: its maximum on
  $[0,1/40]$ is $0.00085350<0.00086$. The margin is small, but the decision is exact.
- **The radius bound at $.73$.**
  - $\cos(2\pi\cdot.73/2.06)\in[-0.6098,-0.6097]$, computed in interval arithmetic.
  - The tail is bounded by $\sup_{k\ge2}|f_k|\sum_{k\ge2}g_k^2\le .084^{3/2}$, giving
    $(f*g*g)(.73)\le0.3194<.33<.34\le M\min(w,1-w)$.
  - Hence the radius is at most $.73\cdot1.025<.75$.
- **Final triangle inequality.** It gives $(.0565+.004+.0281)/.987<.09$.

### D. Trace estimate (5) and quadratic bounds (6)–(8)

- **Hilbert–Schmidt norm.** The HS norm of $h\mapsto v*h$ on even $L^2(I)$ is
  $\int_I\tfrac12(1+A(2x))dx=L/2+1/4$, which I re-derived.
- **Removed directions.** The two removed directions are orthonormal, and the norms of their
  images are $B/L$ and $[J-2C/L+B/L^2]/(1-1/L)$. My exact value of the remainder is
  $0.0097063<.01$.
- **Projection.** For $h=q-v$: $\langle v,h\rangle=-a^2/2$ and the projection is
  $\sqrt3a^2/2$.
- **Expansion of $J(q)$.** The coefficient 6 is right, using
  $\langle v*v,h*h\rangle=\|v*h\|^2$ for even functions. The bound
  $\|h*h\|\le\sqrt L a^2$ is Young's inequality.
- **Linear term.**
  - On $\operatorname{supp}v$ the bound uses (3).
  - Off the support, $h=q\ge0$ and $T_v\le T_v(r)\le J/2+\epsilon$ by monotonicity. This
    needs $p$ nonincreasing on $[0,1]$, which I checked exactly.
- **Constants.** $J-6(.183)^2-4(.183)(.117)-(.117)^2>.42$ holds, so (6) holds.
- **Consequences (7)–(8).** These follow. Uniqueness among rearranged identical-input
  maximizers follows from (8).

### E. Scale detection (9)–(11)

- **Pairing identity.** $m_q(s)=\langle D_s,q*q\rangle$ is correct. Only the polynomial part
  of $D_s$ is seen, because $1.5<1.55\cdot40/41$ and $.75+r<1.55\cdot40/41$.
- **Slope.** I computed it by a different route, using $E(X+Y)^i$ for $X,Y$ i.i.d. with
  density $v$ rather than the target's $K_i$. The exact minimum of
  $m_v'(s)-(.589+.3(w'-1))$ on $w'\in[40/41,40/39]$ is $1.07\cdot10^{-4}>0$, decided by
  Sturm counting. The projection error is at most $0.025180<.026$, and $\|D\|^2=0.58996<.591$.
- **Transfer to $u$.** The cost is $\le10^5\cdot2\sqrt L\cdot3\cdot10^{-17}$, which is
  negligible.
- **(10).** The linear term is $2\langle D_s*u-\alpha u-\beta,h\rangle+\alpha\langle u,h\rangle$
  with $\langle u,h\rangle=-a^2/2$ and $\int h=0$. The quadratic term is
  $\le\sqrt{1.025\cdot.591\cdot1.5}\,a^2$. Both are correct.
- **(11).** I re-expanded it myself and got
  $M\le j-1.170e^2+.108e(a+b)-(.20475-3.2e)(a^2+b^2)$. The rest checks out:
  - the $e^2$ margin after subtracting $1.5je^2$ is $.084>.08$;
  - the $(a^2+b^2)$ coefficient is $\ge.12475$;
  - negative definiteness holds since $.108^2<2(.08)(.12)$.

  The convexity remark about the $.3(w'-1)$ term is correct:
  $\ln\frac{1+e}{1-e}\ge2e$. So equal scales and $F=G=u$ follow.

### F. Undoing rearrangement

- **Equality chain.** $M=\int H(f*g)\le\int H^*(u*u)\le\|H\|\|u*u\|=M$. It uses
  $\|f^**g^*\|=\|f*g\|$, which holds by minimality.
- **Monotonicity inputs.** $u*u$ is strictly radially decreasing on $(0,2b)$, and the level
  lengths of $H^*$ fill $(0,4b)$.
- **Burchard's Theorem 1.** The one-dimensional set version is applied to triples of levels
  satisfying strict triangle inequalities. It gives intervals with compatible centres. The
  overlap of the level families for different $\delta$ forces a common centre.
- **Monotonicity of $u$.** $u=2T_u/j-1$ on its support, and $T_u$ is strictly decreasing
  there, so $u$ is strictly decreasing on its support. Burchard's *function* theorem, which
  needs strictly decreasing rearrangements, is not needed. The target correctly uses only the
  set theorem.

**Conclusion.** Minimizers are exactly the pairs $(S_su(\cdot-a),S_su(\cdot-b))$. Here $u$ is
even, so reflections are included.

### G. Claim 2 (iteration)

- **Unique maximizer.** $q'$ uniquely maximizes $\langle T_q,z\rangle$ over densities on $I$
  of norm one: subtract the threshold, take the positive part, and apply Cauchy–Schwarz. So
  the iterate does not depend on which admissible threshold is chosen.
- **Key inequality.** I re-derived $j b'^2/4\le-\langle T_u,k\rangle$. It follows from
  $T_u\le j(1+u)/2$, $\langle u,q'\rangle=1-b'^2/2$ and $\langle T_u,u\rangle=j$.
- **Cubic expansion.** The bounds $\|u*h*h\|\le\sqrt La^2$ and $\|h*h*h\|\le La^3$ hold.
- **Contraction.** Two passes give $b'\le2a$, then $b'\le0.191a<a/4$.
- **Fixed point.** $u$ is a fixed point with threshold $j/2$.

### H. Imported imbalance exclusion (12-12, Claim 2) — re-derived

- **Support bounds.** With $t=V/U\ge1$ the bounds are
  $UL_f<t^2((1+s)^{3/2}-1)$, where $s=t^{-2}$, and $UL_g<(1+s)^{3/2}-s^{3/2}$. Both are
  $\le1.83$, by the chord bound $(1+s)^{3/2}\le1+1.83s$ and monotonicity of
  $1+1.83v^2-v^3$ on $[0,1]$. So $U\ge1.9$ gives supports in a unit period.
- **Cap and second coefficient.** The cap is $P_1=c_0+Q/B$. I re-derived
  $P_2=s^3/(3\pi B)$ from $\int_{-z}^z(\cos\theta-c_0)\cos2\theta\,d\theta=\tfrac43s^3$.
- **Deletion bound.** $u=(\sqrt D-\sqrt{\delta/b})_+^2$ is correct (Parseval with the factor 2).
- **Majorants.** The three-term majorant is decreasing because $2D<p$ and $X'>S/2$, which
  follows from $d>0$. The saving is $(R-Y')u+(S-X')v-2uv\ge(q-E)u+(p-D)v$, and the
  minimization over $\delta$ gives $Dmab/(ab+m)$.
- **Subtraction from $H$.** In the near case $Y>R/2$, so $\min(q,Y)=q$. Hence subtracting the
  saving from $H$ is legitimate.
- **Final test and large $t$.** The final test $C(1+2H)^2(1+l^2)<(Ul)^2$ uses monotonicity
  of $t^2/(1+t^2)$. For $t>4.6$, $t^2/(1+t^2)>.954187$.
- **Independent certificate.** `referee_ratio_exclusion.py` uses its own cap grid
  ($z\in\frac1{2000}\mathbb Z$, golden-section choice) and `mpmath.iv` constants. It covers
  $[1.05,1.17]$ with 946 boxes and $[1.17,4.6]$ with 188 boxes. The original reported 950 and
  188.

### I. Sharpening

- **Search.** `referee_search_trial.py` runs Newton collocation on the Euler–Lagrange
  residual over even polynomials of degree $2n$ with $p(1)=0$. It is float-only and serves
  only to propose a trial.
- **Certification.** The degree-42 trial (`referee_trial_n21.txt`, integers over $10^{60}$)
  is certified by `referee_order_two_exact.py --trial` and `referee_scale_test.py --trial`.
  Every finite input that the target's proof of (4)–(7) needs holds for it:
  - $r\in(.629,.630)$, $p$ nonincreasing, $J\in(.72388,.72389)$;
  - $\|v+xv'\|<1.11$, $\|W-v\|<.004$, trace remainder $<.01$;
  - residual $\le1.147\cdot10^{-47}$.

  The scale test (9) also passes for it, though it is not needed: the classification already
  holds with the old trial. The enclosure then follows from (6)–(7) with the new $v$. The
  92-digit decision is exact.

## Repairs (none affects correctness)

- **R1.** The existence paragraph is too compressed. State the normalization $U+V=2$, replace
  "$M\le V$" with "$M\le\min(U,V)$ (Young)", and state the $U\le2$ requirement for the
  domination bound.
- **R2.** The proof needs the 12-12 imbalance exclusion in full. A manuscript must include it.
  It is not a citation to an unverified note.
- **R3.** Uniqueness is for maximizers only. JLPP's question (§6), whether solutions of
  $C_3(f)=af+b$ are unique, is answered only locally: within an $L^2$ ball of radius $.095$
  around $u$, by (8). The target says this honestly; a paper should too.
- **R4.** Several margins are thin, though every decision is exact:
  - $6.5\cdot10^{-6}$ in the Fourier gap;
  - $1.07\cdot10^{-4}$ in the slope;
  - $2.1\cdot10^{-7}$ in the cap constant $0.70335779<0.703358$.

  Present them with the exact values.
- **R5.** Garbled citations: "Section 6 … ``2–6" and "Theorem 1 and `5". Fix both.
- **R6.** Report the sharp residual $9.81\cdot10^{-19}$, or adopt the degree-42 trial and
  quote 92 digits.

## Verification

All of the following were run on 2026-12-14 with Python 3.14, sympy 1.14.0 and mpmath 1.3.0
in the scratch venv. Commands are run from `attempts/renyi-epi-fixed-dimension/code/`.

| Script | What it checks | Runtime | Status |
|---|---|---|---|
| `referee_order_two_exact.py` | Exact $J(v)$ (via direct symbolic convolution), residual sup, $r$, monotonicity, $\|v+xv'\|$, trace, interval Fourier constants, $\|W-v\|$, digits | 2 s (9 s with `--trial referee_trial_n21.txt`) | exact rationals plus `mpmath.iv`; certified |
| `referee_scale_test.py` | $\|D\|^2$, slope, projection error, Fourier gap polynomial, support lengths, the $.73$ radius bound, the scalar chain of (11) | 10 s (26 s with `--trial`) | exact Sturm counting; certified |
| `referee_ratio_exclusion.py` | 12-12 imbalance exclusion on $[1.05,4.6]$ | 0.4 s | exact rationals plus `mpmath.iv`; certified |
| `referee_search_trial.py N` | Newton search for a degree-$2N$ trial | 5–60 s | float; NOT a certificate |

Key outputs:

- **Default trial.** $J(v)=0.723887548003572173221673509898200324173\ldots$. The residual sup
  is $9.808\cdot10^{-19}$, both rigorous and scanned. The trace remainder is $0.0097063$.
  The enclosure is $[\ldots5398598,\ \ldots5398602]\times10^{-39}$, which certifies 32
  places, matching the target.
- **Degree-42 trial.** $J=0.72388754800357217322167350989820032428773914670993\ldots$, the
  residual is $\le1.147\cdot10^{-47}$, $j-J\le1.88\cdot10^{-93}$, and 92 places are
  certified.
- **The target's own script** `order_two.py` also passes (run only for comparison).

## Primary-source log

- **Jaye–Livshyts–Paouris–Pivovarov**, arXiv:1904.08038**v2** (10 Dec 2019). I read the full
  text of §§4–6. Prop. 4.1 is the parabola counterexample. §6 gives the iteration
  $f_j=(C_3f_{j-1}-C_3f_{j-1}(1))/(\ldots)$ and says "We do not know if the solution of
  $C_3(f)=af+b$ is unique". The target's Claims 1–2 answer the maximizer version of this.
- **Ram–Sason**, arXiv:1601.06555**v3** (20 Jul 2016). I read the abstract page. The paper
  gives dimension-free constants and makes no fixed-dimension sharpness claim.
- **J. Li**, "Rényi entropy power inequality and a reverse," arXiv:1704.02634**v2** (Studia
  Math. 242 (2018) 303–319). I read the abstract page. It improves the exponent and studies
  reverse forms. It gives no fixed-dimension constant.
- **Bobkov–Marsiglietti** (arXiv:1609.04897), **Rioul** (arXiv:1902.06120),
  **Marsiglietti–Melbourne** (arXiv:1710.00800) and **Wu–Yu** (arXiv:2504.01837): I saw only
  their search listings and abstracts. None treats the sharp fixed-dimension constant at
  $\alpha=2$.
- I did not open Bobkov–Chistyakov (IEEE T-IT 2015), Savaré–Toscani (IEEE T-IT 2014) or
  Madiman–Melbourne–Xu in this session. They are dimension-free or address concavity, so they
  do not bear on novelty.
- **L. Eriksson**, airr.science ARR-2026-67SN2D3KKY88XA4D, v1, 13 Dec 2026. I read only the
  landing page. It is an unrefereed, AI-screened posting. It claims
  $0.855\le c^*(2,1)<0.954175$ and does not characterize extremizers. It is consistent with
  the target and gives no priority conflict on classification.
- **Autoconvolution literature** (White, Can. Math. Bull. 2023; Crmarić–Kovač–Rupčić
  arXiv:2611.12685): these treat the *minimum* of $\|f*f\|_2$ under support constraints, or
  different ratios. I found no prior evaluation of
  $\sup\|f*f\|_2^2/(\|f\|_1^2\|f\|_2^2)=j\approx0.7238875$ for nonnegative $f$.
- **Burchard**, Ann. Math. 143 (1996): cited from the target. Theorem 1 for sets, $n=1$, is a
  standard statement and was not re-read here.

**Searches (2026-12-14):**
- "sharp constant Rényi entropy power inequality order 2 real line extremizer autoconvolution L2 norm 0.9541"
- "maximize L2 norm of autoconvolution f*f nonnegative function given L1 and L2 norms sharp constant extremizer"
- "Rényi entropy power inequality sharp constant fixed dimension collision entropy i.i.d. extremizer 2024 2025 2026 arXiv"

None of these found a prior classification or high-precision value. This does not establish
priority.

## Overlap with `paper/reverse-epi-log-concave-sharp-constant/`

That paper's Proposition (label `prop:renyi2`, Section "Related Inequalities") proves the
**reverse** inequality for **log-concave** laws:
$$e^{h_2(X+Y)}\le e^{h_2(X)}+e^{h_2(Y)},$$
which is Li's norm property. In entropy-power terms it is the upper bound
$N_2(X+Y)^{1/2}\le N_2(X)^{1/2}+N_2(Y)^{1/2}$. Equality holds exactly for one-sided
exponentials, with any scales and orientations.

The target concerns the **forward** lower bound $N_2(X+Y)\ge c(N_2(X)+N_2(Y))$ over **all**
densities, with compactly supported non-polynomial extremizers. The directions, function
classes, extremizers and methods (hazard rates versus Fourier, rearrangement and Burchard) are
all different. **There is no mathematical overlap.** A manuscript may cite the reverse result
as context in one sentence.

## Scores and Strongest Case for Rejection

- **Correctness 4/5.** No error was found, and every finite step was independently
  re-certified. The score is capped because there is no Lean formalization. The argument is
  long, with many thin exact margins.
- **Novelty 4/5.** This is the first classification of extremizers and the first
  high-precision value of a sharp fixed-dimension Rényi EPI constant at a finite order
  $\alpha\ne1$. It answers the maximizer form of JLPP's uniqueness question. The equal-scale
  argument, a trace estimate combined with a dilation test function, is new as far as I
  found.
- **Significance 3/5.** It settles the extremizer part of the flagship case
  $(\alpha,d)=(2,1)$, but gives no closed form. It is a single $(\alpha,d)$ pair, and the
  method is computer-assisted and tailored. Nothing is said about $\alpha\ne2$ or $d\ge2$.
- **Exposition 2/5** (as an attempt). It is very dense, with compressed existence, garbled
  citations and unlabelled constants. It is repairable.

**Strongest case for rejection.** The problem asks for a closed form, and none is given. The
"classification" says the minimizer is a function $u$ known only as the fixed point of an
iteration. A referee could call it a certified numerical computation dressed as a
characterization. The proof also depends on many hand-tuned constants (the polynomial $D$,
$P=2.06$, $z=1.914$) and on exact margins as small as $2\cdot10^{-7}$. It offers no structural
insight that would transfer to other orders or dimensions. And the equality-of-scales result,
the conceptual heart, is proved only through a perturbative argument around a numerically
found profile.

## Recommendation

**Draft as Note.** Novelty is 4 and Significance 3. Full-paper status would need either a
second order, say $\alpha=3$, by the same method, or structural information about $u$. Lean
is a hard gate before submission.

A manuscript may include:
1. Attainment and the Euler–Lagrange equations for $\alpha=2$, $d=1$, as in §A–§B.
2. The imbalance exclusion $U/V<1.05$, proved in full with the certificate (12-12, §H).
3. The theorem that every minimizer is a pair of separate translates of $(S_su,S_su)$, $u$ is
   the unique even nonincreasing maximizer of $J$, and $c^*(2,1)=1/(2j^2)$.
4. The convergent thresholded iteration (Claim 2).
5. The certified enclosure, preferably the **92-digit** one from the degree-42 trial, as a
   numerically proved corollary.

It must label the following as remarks: local-only uniqueness of Euler–Lagrange solutions,
and the heuristic geometric decay (Claim 5). It must not claim a closed form.

## What remains open

- A closed form, or even an algebraic or transcendental characterization, of $c^*(2,1)$.
- Global uniqueness of even solutions of $C_3(f)=af+b$.
- The same results for other $(\alpha,d)$.
