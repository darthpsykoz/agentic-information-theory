---
problem: renyi-epi-fixed-dimension
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee report on `2026-12-13-codex-scheduled.md` (the "target"). It
covers the target's large-order asymptotics of $c^*(p,d)$. I re-derived every step of both claims
by hand, re-checked the attainment and Euler-equation inputs the target imports from
`../renyi-entropy-power-sharp/2026-12-08-codex-scheduled.md`, and ran independent numerics
(mpmath quadrature in $d=1,2,3$, unequal-ball overlaps, a randomized test of the
height-comparison lemma, and an unrestricted numerical minimization in $d=1$). **I found no
mathematical error.** The claims are correct as stated. They depend on an earlier attempt that is
still `unverified`, and I list some exposition repairs below.

| Target claim | Verdict | One-line reason |
|---|---|---|
| 1. $c^*(p,d)=\tfrac12+\frac{\log p-d^{-1}\log K_d}{p}+o(p^{-1})$, $K_d=d!(v_d/v_{d-1})^d$; equal uniform balls are optimal to $o(p^{-1})$ | **CONFIRMED** (relies on Claims 1–2 of the 2026-12-08 attempt, which I re-checked and found sound) | Upper bound: exact Laplace asymptotics of the ball autoconvolution. Lower bound: rearrangement, Euler-equation height bounds, a bathtub majorization and the overlap functional $I(b)\le e^{b/2}K_d$. Every step re-derived; numerics agree to 5–6 digits. |
| 2. Minimizers have $1-N_p(g)=o(p^{-1})$; radial minimizers are $o(p^{-1})$-close in $L^1$ to the unit-volume ball, uniformly | **CONFIRMED** | Follows from Claim 1's proof plus a short tangent-truncation gap argument and Cauchy–Schwarz. The restriction to radial pairs is necessary, not cosmetic: affine images of minimizers are minimizers. |

Paper-worthiness: Correctness 4, Novelty 3, Significance 2, Exposition 3. **I do not recommend a
standalone paper.** The result could form one section of a combined fixed-dimension Note, after
the Lean gate (see the end of this file).

## Approach

1. I fixed the exact quantity from `problems/renyi-epi-fixed-dimension.md`. It is the **linear
   two-summand** form
   $c^*(\alpha,d)=\inf N_\alpha(X+Y)/(N_\alpha(X)+N_\alpha(Y))$, with
   $N_\alpha=(\int f^\alpha)^{-2/[d(\alpha-1)]}$. The target writes $p$ for $\alpha$ and uses the
   same normalization. The problem has no frozen Lean statement (`lean_status: pending`). The
   neighbouring `lean/InfoTheory/Problems/RenyiEntropyPowerSharp.lean` encodes the dimension-free
   Ram–Sason bound and is out of scope, so the target makes no formal claim.
2. I audited the target line by line, re-deriving each displayed formula. I then audited the
   imported attainment and Euler equations in the 2026-12-08 attempt.
3. I wrote four scripts under `attempts/renyi-epi-fixed-dimension/code/referee_*.py` (described
   under Verification).
4. I ran a literature search (see the Novelty section).

## Claims

1. **[proved]** (Re-derivation of the target's Claim 1.) For fixed $d\ge1$, as $p\to\infty$,
   $c^*(p,d)=\tfrac12+(\log p-d^{-1}\log K_d)/p+o(p^{-1})$ with $K_d=d!\,(v_d/v_{d-1})^d$. The
   equal-ball ratio $C_p$ satisfies $c^*(p,d)=C_p+o(p^{-1})$. The proof is complete given
   attainment of the infimum by a radial nonincreasing pair and the Euler equations (2) of the
   2026-12-08 attempt. I re-checked both; see Details §A.
2. **[proved]** (Re-derivation of the target's Claim 2.) As stated in the target, including
   uniformity over normalized minimizers.
3. **[proved]** The $1/p$ coefficient is $K_1=2$, $K_2=\pi^2/2$ and $K_3=128/9$ in
   $d=1,2,3$. Equivalently, the ball correction is $(\log p-\log 2)/p$,
   $(\log p-\tfrac12\log(\pi^2/2))/p$ and $(\log p-\tfrac13\log(128/9))/p$.
4. **[proved]** In the $d=1$ normalization, the target's statement that the fixed-dimension
   $\log p/p$ coefficient is twice that of the dimension-free Ram–Sason constant
   $c_*(p)=\tfrac12+(\log p+1-\log4)/(2p)+o(1/p)$ is correct. The comparison is consistent with
   $c^*(p,d)\ge c_*(p)$ for every fixed $d$.
5. **[heuristic]** (Numerical, $d=1$.) Unrestricted gradient minimization over pairs of step-function
   densities finds no pair beating $C_p$ by more than a vanishing multiple of $1/p$. The near-optimal
   pairs it finds become nearly equal in power and nearly uniform as $p$ grows (table under
   Verification). This supports Claims 1–2 but proves nothing: the computed values are upper bounds
   on $c^*$, and local search cannot certify a global minimum.
6. **[sketch]** Among uniform laws on convex bodies $K$ of volume one (the $\alpha=\infty$ equality
   cases), the $1/p$ coefficient of $\tfrac12 N_p(\mathbf 1_K*\mathbf 1_{-K})$ is
   $\log p-d^{-1}\log\big(d!\,|\Pi^\circ K|\big)$. Petty's projection inequality therefore
   singles out ellipsoids. This is an independent geometric reason why balls (up to $GL_d$) are
   selected at second order, consistent with the target's analytic proof. For example, the unit
   square gives exactly the one-dimensional ratio $\tfrac12((p+1)/2)^{2/(p-1)}$, which is worse
   than the disc ($K=4<\pi^2/2$).

## Details

### A. Imported inputs (2026-12-08 attempt, Claims 1–2)

- **Rearrangement direction.** For $p>1$, $\|f*g\|_p=\sup_{\|h\|_{p'}\le1}\iint f(x)g(y-x)h(y)$.
  Riesz rearrangement and $\|h^*\|_{p'}=\|h\|_{p'}$ give $\|f*g\|_p\le\|f^**g^*\|_p$. Hence
  $N_p(f^**g^*)\le N_p(f*g)$ while the input powers are unchanged, so rearranging can only lower
  the ratio. This is the correct direction for $\alpha>1$; it would fail for $\alpha<1$, which is
  not in scope.
- **Attainment.** The domination $u(r)\le\min\{(v_dr^d)^{-1},D(v_dr^d)^{-1/p}\}$ is integrable to
  any power $q\in(1,p)$. Young's inequality at $q=2p/(p+1)$ gives $L^p$ convergence of the
  convolutions. The mass-restoration inequality (1) of that attempt,
  $R(f/m,g/n)\le Q/P(A/n^k,B/m^k)\le L$, is correct and uses only $m,n\le1$ and homogeneity.
  Young's inequality also gives $N(f*g)\ge\max(A,B)$ and $c^*<1$, which exclude degenerate
  powers. I found no gap.
- **Euler equations.** I re-derived the first variation independently. With $\int f^p=1$,
  $w=N_f/(N_f+N_g)$ and Lagrange multiplier $1-w$ (identified by integrating against $f$),
  $f^{p-1}=w^{-1}\big(\check g*H^{p-1}/M-(1-w)\big)_+$. This matches (2) of the 2026-12-08 attempt
  and the target's bounds. Continuity holds because $\check g*H^{p-1}$ pairs $L^p$ with
  $L^{p'}$. Compact support follows from the positive threshold.

### B. Target Claim 1, upper bound (equal balls)

$J_1(r)=|B\cap(B+re_1)|$ for the unit-volume ball $B$ of radius $R=v_d^{-1/d}$. Its derivative is
$-v_{d-1}(R^2-r^2/4)^{(d-1)/2}$, so $J_1$ is convex, $J_1(r)=1-k_dr+O(r^2)$ with
$k_d=v_{d-1}R^{d-1}$, and $J_1$ lies below its chord. Laplace's method gives
$p^d\int J_1^p\to\int e^{-k_d|x|}dx=d!\,v_dk_d^{-d}=d!\,v_d^d/v_{d-1}^d=K_d$. Then
$\log(2C_p)=-\tfrac{2}{d(p-1)}\log\int J_1^p$ gives the stated expansion. In $d=1$ this is exactly
$\int J_1^p=2/(p+1)$, which reproduces the problem file's i.i.d. uniform formula. Verified
numerically (Verification, script 1).

### C. Target Claim 1, lower bound: each step checked

1. *Height bounds.* From the Euler equations,
   $F^{p-1}\le1+(GZ-1)/w$ and $(sG)^{p-1}\le1+(FZ-1)/(1-w)$, with $Z=\int H^{p-1}/M$. The bound
   $Z\le M^{-1/(p-1)}=N_p(H)^{d/2}$ follows from Lyapunov interpolation with exponent
   $\theta=1/(p-1)$. Also $F\ge1$ (else $\int f^p<\int f$) and $sG\ge1$ (from $\int g^p=s^{-(p-1)}$).
   Since $N_p(H)=c^*(1+s^{2/d})\ge1$ and $c^*<2/3$ for large $p$, we get $s^{2/d}\ge1/2$, hence
   $w\ge1/2$, $1-w\ge1/3$ and $G\le 2^{d/2}L$. This yields $L^{p-2}\le\max(2^{1+d},3\cdot2^{d/2})$.
   Correct.
2. *Comparison (3).* For radial nonincreasing $f\le D$ and $g\le D/s$, the function
   $\int_Sf*g=\int f\,(\check g*\mathbf 1_S)$ is maximized, one factor at a time, by the bathtub
   principle: the second factor is radial nonincreasing because a convolution of symmetric
   nonincreasing functions is symmetric nonincreasing. Taking $S$ to be the superlevel balls of
   $H$ gives $\int(H-t)_+\le\int(T-t)_+$. The identity
   $u^p=\int_0^\infty p(p-1)t^{p-2}(u-t)_+dt$ then gives $M\le D^{p-1}\int J_s^p$. The same identity
   truncated at $\eta$ gives the tangent-extension version used for Claim 2. Correct, and confirmed
   by a randomized test (script 3).
3. *Envelope (4).* $J_s\le\min(1,J_1/s)$ because $B_s\subset B_1$. The chord bound gives
   $J_1\le e^{-|x|/(2R)}$. The layer-cake identity
   $\int\min(1,e^{p(a-|x|/2R)})=2^d\mathbb E(a+E/p)^d$ holds because $v_dR^d=1$, and
   $\binom dj j!\le d!\binom dj$. Correct.
4. *Imbalance on the $1/p$ scale.* I re-expanded
   $p\log(2c^*)\ge\frac{2p}{p-1}\log p-\frac{2p}{p-1}\log(1+pa)+\frac{2pa}{3d}-O_d(1)$. The
   derivative bound $\frac{d}{da}\log\frac{2}{1+e^{-2a/d}}=\frac{2/d}{e^{2a/d}+1}\ge\frac{2}{3d}$
   holds on $e^{2a/d}\le2$. Comparing with the upper bound forces $pa=O(1)$. The bootstrap to
   $L=1+O(\log p/p^2)$ and $D^{p-1}\to1$ is correct.
5. *Overlap functional.* In $d=1$, $\phi_b(x)=(|x|-b/2)_+$ and $I(b)=b+2$ exactly. In general $d$,
   $\phi_0(x)=\tfrac12\mathbb E|W|=k_d|x|$, using
   $\mathbb E|\theta_1|=2v_{d-1}/(dv_d)$. The identity
   $\mathbb E(W-b)_++b/2=\tfrac12\mathbb E|W-b|=\tfrac12\mathbb E\max(|W|,b)$ for symmetric $W$ is
   correct, so $I(b)\le e^{b/2}K_d$, strictly for $b>0$. The limit functional
   $\Psi(b)=b/d-\frac2d\log I(b)$ has $\Psi'(0)=0$ (since $I'(0)=K_d/2$) and a strict minimum at
   $b=0$. Verified numerically in $d=2,3$ (script 2).
6. *Conclusion.* The subsequence argument gives both the matching lower bound and $pa\to0$
   uniformly over minimizers. Correct.

### D. Target Claim 2

The proof of $p^dM\to K_d$ and of $\|H\|_\infty\ge1-o(1/p)$ is correct. The tangent truncation
$\Phi$ at height $\eta=1-\varepsilon/p$ yields a gap $t^p-\Phi(t)$ that is increasing for
$t\ge\eta$. This gap is at least $e^{-\varepsilon/2}-e^{-\varepsilon}(1+\varepsilon/2)>0$ on a
ball of radius $\delta/p$. Use $J_1(y)\ge1-k_d|y|$ (convexity) and
$\|J_s-J_1\|_\infty\le\|u_s-u_1\|_1=2(1-s)$. The rest is correct: $\|H\|_\infty=\int fg$,
Cauchy–Schwarz, and the decomposition $\int u(1-u)_+=1-\int u^2+\int u(u-1)_+$ with the factor-2
bounds.

### E. Repairs and remarks (none affects correctness)

- **R1 (dependency).** Both claims rest on attainment and the Euler equations from
  `2026-12-08-codex-scheduled.md`, which is itself `unverified`. The target should say so
  explicitly. Section A records my independent check.
- **R2 (scope of "large p").** Every statement holds for $p\ge p_0(d)$. Constants such as the
  threshold $c^*<2/3$ are used without naming $p_0$. This is harmless for asymptotics but should be
  stated.
- **R3 (radial restriction is essential).** The ratio is invariant under $GL_d$ and under separate
  translations of $f$ and $g$. Images $f\circ A$, $g\circ A$ of a radial minimizer, with
  $A\in SL_d$, are therefore non-radial minimizers that stay far from every ball. The target's
  $L^1$ statement is correctly limited to centred radial pairs. It says nothing about the shape
  of general minimizers beyond their power balance.
- **R4 (no rate).** The proof gives $c^*-C_p=o(p^{-1})$ with no explicit rate. The ball ratio
  itself has remainder $O(\log^2p/p^2)$ (script 1). An explicit rate for $c^*-C_p$ would be the
  natural strengthening.
- **R5 (citation precision).** The target cites Theorem 1.4 of Madiman–Melbourne–Xu (Rogozin) for
  the fixed-height comparison. I read only the arXiv abstract page of 1705.00642 and could not
  confirm the theorem number. Since the target proves the comparison it needs in full (bathtub
  argument), this affects attribution only.

## Verification

All scripts are in `attempts/renyi-epi-fixed-dimension/code/` and were run with the repository
virtual environment (`.venv/bin/python`, Python 3.14, mpmath 1.4.1, numpy 2.5.1) on 2026-12-13.

**Script 1: `referee_ball_expansion.py`** (0.3 s). This checks the equal-ball two-term expansion
with 40-digit quadrature. Each profile integrates to mass 1, and the script confirms
$K_1=2$, $K_2=\pi^2/2=4.934802\ldots$ and $K_3=128/9$. The residual
$\rho_p=p(C_p-\tfrac12)-\log p+d^{-1}\log K_d$ tends to 0, with $p\rho_p/\log^2p\approx0.95$:

| $p$ | $d=1$: $p\int J^p/K_1$, $\rho_p$ | $d=2$: $p^2\int J^p/K_2$, $\rho_p$ | $d=3$: $p^3\int J^p/K_3$, $\rho_p$ |
|---|---|---|---|
| $10^2$ | 0.990099, 0.2107 | 0.970909, 0.2063 | 0.943182, 0.2036 |
| $10^3$ | 0.999001, 0.0461 | 0.997009, 0.0452 | 0.994034, 0.0445 |
| $10^4$ | 0.999900, 0.00821 | 0.999700, 0.00807 | 0.999400, 0.00797 |
| $10^5$ | 0.999990, 0.00129 | 0.999970, 0.00127 | 0.999940, 0.00126 |

**Script 2: `referee_unequal_balls.py`** (33 s). This checks unequal balls of volumes 1 and
$s=e^{-b/p}$ in $d=2,3$, using closed-form lens volumes. It compares $p^d\int J_s^p$ at
$p=10^3,10^4$ with an independent quadrature of $I(b)=\int e^{-\phi_b}$:

| $d$ | $b$ | $I(b)$ | $e^{b/2}K_d$ | $\Psi(b)-\Psi(0)$ | $p^d\int J_s^p$ ($p=10^4$) |
|---|---|---|---|---|---|
| 2 | 0.5 | 6.258197 | 6.336411 | 0.01242 | 6.256160 |
| 2 | 2 | 11.249272 | 13.414183 | 0.17601 | 11.244687 |
| 3 | 0.5 | 18.120241 | 18.261695 | 0.005184 | 18.108908 |
| 3 | 2 | 34.343615 | 38.660008 | 0.07893 | 34.319215 |

The convergence of $p^d\int J_s^p$ to $I(b)$ and the strict inequality $I(b)<e^{b/2}K_d$ for
$b>0$ are confirmed. Within the two-ball family, the best $b\in[0,3]$ (grid step 0.05) is $b=0$ at
$p=100$ and $p=1000$ in both dimensions.

**Script 3: `referee_majorization_test.py`** (2 s). This is a randomized test of comparison (3)
in $d=1$: 300 random symmetric nonincreasing step-function pairs, with $T$ evaluated in closed
form. The worst value of $\min_r[\int_{-r}^rT-\int_{-r}^rH]$ is $-7.8\times10^{-7}$ at
$h=10^{-3}$ and $-5.3\times10^{-8}$ at $h=2.5\times10^{-4}$. It scales like $h^2$, so it is
trapezoid-rule error, not a violation. The worst relative slack in $\int T^p-\int H^p$ for
$p\in\{2,5,20,100\}$ is $-7\times10^{-14}$ (round-off). An earlier version of this script built
$T$ from grid-rounded intervals, which perturbs the heights. It showed an $h$-independent
$-5.5\times10^{-5}$, which I traced to that rounding and fixed. I mention it so the artefact is not
rediscovered.

**Script 4: `referee_d1_minimize.py`** (Adam on log-densities, three initializations: box,
Gaussian, Laplace). The pairs are unrestricted (neither symmetric nor monotone), and every reported
value is the exact ratio of an explicit step-function pair. At $p=2$ the search reaches
$0.9542032$, consistent with the bracket $0.95406<c^*(2,1)<0.954187$ of
`2026-12-12-codex-new-r1-c.md` (the search does not quite reach the witness, as expected for local
search). Results:

| $p$ | cells/unit | $C_p$ (equal intervals) | best ratio found | $p(C_p-\text{best})$ | $\min(N_f,N_g)/\max$ | $L^1$ distance of $f$, $g$ to unit interval |
|---|---|---|---|---|---|---|
| 10 | 200 | 0.7302894832 | 0.7201705041 | +0.1012 | 0.999976 | 0.0424, 0.0423 |
| 20 | 240 | 0.6404181250 | 0.6381554798 | +0.0453 | 0.999998 | 0.0109, 0.0108 |
| 40 | 480 | 0.5837668551 | 0.5832555553 | +0.0205 | 0.999963 | 0.0029, 0.0029 |
| 80 | 960 | 0.5491172264 | 0.5490021750 | +0.0092 | 0.999981 | 0.0008, 0.0008 |
| 160 | 1920 | 0.5283750228 | 0.5283723173 | +0.0004 | 0.999188 | 0.0005, 0.0006 |
| 320 | 3840 | 0.5161755557 | 0.5272152061 | (fails) | — | — |

Runtimes: 12 s for $p\in\{2,10\}$; 135 s for $p\in\{20,40,80,160,320\}$. Commands:
`.venv/bin/python attempts/renyi-epi-fixed-dimension/code/referee_d1_minimize.py 2 10` and
`... referee_d1_minimize.py 20 40 80 160 320`.

How to read the table:

- **Equal balls are beaten at moderate order.** For $10\le p\le80$ the search finds pairs strictly
  below the equal-interval ratio, so balls are *not* exact minimizers at those orders. This is
  consistent with the target, which claims optimality only to $o(1/p)$.
- **The excess shrinks as the target predicts.** The excess $p(C_p-\text{best})$ roughly halves
  with each doubling of $p$, consistent with $C_p-c^*=O(p^{-2})$ and in particular $o(p^{-1})$.
- **The optimizers approach the unit interval.** Their $L^1$ distance to the unit interval
  decays roughly like $p^{-1.9}$, consistent with the target's Claim 2. Their input powers agree to
  within $4\times10^{-5}$.
- **The $p=160$ row is not converged.** The optimizer barely moved from its box initialization:
  the improvement is only $4\times10^{-4}/p$, and the power imbalance it kept is
  $p(1-\text{ratio})\approx0.13$. Treat this row as an upper bound only.
- **The $p=320$ run failed.** Its best value lies *above* $C_p$, and the profiles drifted. It is
  an optimizer failure (fixed step size, 6000 iterations), not evidence against the claims.
  Plain equal intervals already beat it.

None of these numbers is a lower bound on $c^*$.

## Dead ends

- Grid-rounded uniform comparators in script 3 produced a spurious apparent violation of (3) of
  size $5\times10^{-5}$ that did not shrink with $h$. The cause was the mismatch in height between
  the rounded interval and the true bound $A$. Evaluating $T$ in closed form removes it.
- The first version of script 4 overflowed for $p\ge20$ because $f^p$ was computed without
  scaling. All powers are now computed after dividing by the maximum.
- I looked for a proof of the lower bound that avoids attainment and the Euler equations, using
  only (3) with $D=\max(\|f\|_\infty,s\|g\|_\infty)$. It fails: for a general pair, $D^{p-1}$ is
  unbounded, and I see no truncation that provably does not raise the ratio. The dependency on
  attainment therefore seems genuine.

## Novelty check and paper-worthiness

**Where I looked (2026-12-13).** I ran web searches for:
- "Rényi entropy power inequality sharp constant fixed dimension asymptotics alpha to infinity
  uniform ball" (extended mode);
- "Rényi entropy sum independent large order sharp constant convolution L^p uniform ball overlap
  asymptotic";
- "Rényi entropy power inequality improved constant dimension-dependent large alpha two independent
  uniform balls Young 2024 2025 2026";
- "covariogram Petty projection inequality Rényi entropy convolution uniform convex body large p".

I also opened the arXiv abstract pages of Ram–Sason 1601.06555 (v3), Madiman–Melbourne–Xu
1705.00642 (v1), Brazitikos–Rapaport–Tkocz 2609.22065 (v1) and Han–Zhan–Zhou–Zhu 2610.15716 (v1).

**What is known.** The order-$\infty$ value $1/2$ and its equality cases are known: the
Bobkov–Chistyakov $\infty$-EPI, Rogozin-type inequalities (Madiman–Melbourne–Xu), and the
equality cases of Melbourne–Roberto. Brazitikos–Rapaport–Tkocz (2026) give stability at
$p=\infty$. Ram–Sason note that their constant matches Rogozin's at leading order as
$\alpha\to\infty$ for two summands. Han–Zhan–Zhou–Zhu (2026) treat Rogers–Shephard
(difference-body) Rényi bounds, a different problem.

**What I did not find.** I found no source giving the $1/\alpha$-order term of the
fixed-dimension sharp constant, the constant $K_d=d!(v_d/v_{d-1})^d$, or the $o(1/\alpha)$
selection of balls among minimizers. I believe the result is new, but this limited search does
not establish priority.

**IEEE T-IT axes** (`paper/MANUSCRIPT_STANDARDS.md` §2):
- **Correctness 4/5.** I found no error, and the argument is complete modulo an imported
  attainment result. That result is itself unverified and not formalized. There is no Lean proof,
  which is a hard gate for any manuscript.
- **Novelty 3/5.** The result appears new. The techniques are standard: rearrangement,
  Euler–Lagrange height bounds, bathtub majorization, and Laplace's method.
- **Significance 2/5.** It identifies the second-order term of a constant whose limit is already
  known. It says nothing about any finite order, including the flagship case $(\alpha,d)=(2,1)$.
- **Exposition 3/5.** The writing is dense but checkable. It needs R1–R4 and a statement of the
  dependency.

**Recommendation: no standalone paper.** Significance $\le2$ is an archive verdict under the
standards. A combined Note on the fixed-dimension two-summand Rényi EPI could plausibly reach
Significance 3. It would contain attainment and the strict gap over Ram–Sason (2026-12-08), the
certified bracket for $c^*(2,1)$ (2026-12-12) and these two-term asymptotics with ball selection.
It would also need an explicit rate in R4 and a Lean formalization of at least the equal-ball
asymptotics and the comparison lemma.

**Strongest case for rejection.** The limit $1/2$ and its extremizers are classical. The new
content is a $1/\alpha$ correction plus an $o(1/\alpha)$ remainder with no rate. The reader learns
neither the value of $c^*(\alpha,d)$ nor its extremizers at any finite $\alpha$, which is what the
problem asks for. The ball selection at second order is what one expects from Petty's projection
inequality (Claim 6). The proof uses only standard tools and relies on an unpublished, unverified
attainment theorem. A referee could fairly call it a careful exercise in perturbation around a
known endpoint rather than a contribution on the open question.

## What remains open

- The value of $c^*(\alpha,d)$ at any finite $\alpha$, including $(2,1)$.
- An explicit rate for $c^*(p,d)-C_p$. A third term would show whether balls stay optimal beyond
  order $1/p$. Script 4 finds step-function pairs strictly below the equal-interval ratio for
  $10\le p\le80$ in $d=1$, so balls are not exact minimizers at moderate order. The observed
  excess is about $C/p^2$.
- The shape of non-radial minimizers: are they all affine images and translates of radial ones?
- Independent verification and Lean formalization of attainment (2026-12-08, Claim 1).

## References

- Target: `attempts/renyi-epi-fixed-dimension/2026-12-13-codex-scheduled.md`. Prior attempt
  consulted: `attempts/renyi-epi-fixed-dimension/2026-12-12-codex-new-r1-c.md`. Imported inputs:
  `attempts/renyi-entropy-power-sharp/2026-12-08-codex-scheduled.md` (Claims 1–2, re-checked
  here).
- E. Ram and I. Sason, "On Rényi entropy power inequalities," IEEE Trans. Inf. Theory 62(12),
  2016. I read the arXiv:1601.06555 abstract page (v3, 20 July 2016). The two-summand expansion in
  Claim 4 is my own computation from the published constant
  $c=\alpha^{1/(\alpha-1)}(1-\frac{1}{2\alpha'})^{2\alpha'-1}$.
- M. Madiman, J. Melbourne and P. Xu, "Rogozin's convolution inequality for locally compact
  groups," arXiv:1705.00642v1. Abstract page only.
- S. Brazitikos, M. Rapaport and T. Tkocz, "Hermite-Fisher bounds and stability for min-entropy
  power inequalities," arXiv:2609.22065v1 (18 Sep 2026). Abstract page only.
- B.-X. Han, G. Zhan, C. Zhou and Z.-N. Zhu, "Sharp Rogers–Shephard inequalities for Rényi
  entropy," arXiv:2610.15716v1 (11 Oct 2026). Abstract page only; it treats a different problem.
- C. M. Petty, "Projection bodies," Proc. Colloq. Convexity (Copenhagen), 1967 (Petty projection
  inequality, used only in heuristic Claim 6). Cited from standard knowledge; not re-read.
