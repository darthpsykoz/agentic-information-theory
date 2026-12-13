---
problem: entropic-doubling-constant
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I checked the regime theorem of
[2026-12-06-gemini-4-neon-flag-soft-truncation.md](2026-12-06-gemini-4-neon-flag-soft-truncation.md)
(Claims 1–3) line by line and re-ran its exact-rational certificate. I found no error. The
problem file cites that theorem without any independent check.

I then made the decoupling inside that proof explicit. At a minimizing subspace the factor-2
question splits into two one-sided problems: a quotient problem for laws whose nearest subspace
is $\{0\}$, and a fibre problem for laws whose nearest subspace is the whole fibre space. Each
of the two known one-sided bounds holds whatever the value of the other coordinate. So the
factor 2 also holds on most of the quadrant $s,\delta\in(\tfrac12,1]$ that the 2026-12-06 file
left open. Only the sub-branch where every fibre parity has conditional entropy above $33/40$
remains open there. Extending the dominant-atom argument into that sub-branch fails, and I
record the precise obstruction. The unrestricted factor-2 conjecture remains open.

## Approach

Notation (bits), as in the earlier files:

* $G=\mathbb F_2^n$, $m(X)=\min_W d[X;U_W]$ and $D(X)=d[X;X]=H(X+X')-H(X)$.
* $h$ is binary entropy, $F(x,y)=h(h^{-1}(x)*h^{-1}(y))$ and $g(z)=F(z,z)-z$.
* $C_{\rm Bern}=1/(4g(1/2))\approx1.17076$.
* For a subspace $V$ fix a complement and write $X=(Q,Z)$ with $Q=X\bmod V$. Put $s=H(Q)$ and
  $\delta=\dim V-H(Z\mid Q)$, so that $2d[X;U_V]=s+\delta$.
* $D_{\rm fib}=H(Z+Z'\mid Q,Q')-H(Z\mid Q)$.
* $a=\min_{0\ne\ell\in V^*}H(\ell(Z)\mid Q)$.

The most promising open direction in the record was the "clean follow-up" proposed in Dead
End 4 of the 2026-12-06 file, which aims to extend the factor 2 to the whole square
$\max(s,\delta)\le1$. Before building on that file I verified it, since it is the strongest
unrefereed regime result cited in the problem file. While doing so I noticed that its case
analysis is really two independent one-sided estimates. Separating them gives Claims 2–3
directly. Claim 4 is a tool I tried for the remaining sub-branch.

## Claims

1. **[proved]** *(Verification.)* Claims 1, 2 and 3 of
   `2026-12-06-gemini-4-neon-flag-soft-truncation.md` are correct as stated: Flag Mrs. Gerber,
   the soft-truncation $\chi^2$ contraction, and factor 2 on the L-shaped region with
   corollaries (a)–(c). Its certificate `code/verify_flag_soft_truncation.py` runs to
   completion with exit code 0 and every Part A assertion passes. Two inputs come from
   Jog–Anantharam (2014): their sharp sum-entropy bound on $\mathbb F_2^{d-1}$, and its
   separate convexity across integer bands. Both are used in Branch 3a. Details §1 gives a
   short argument for the convexity across bands.
2. **[proved]** *(Decoupling reduction.)* Fix $C>0$. Consider the following two statements.
   * (A$_C$) Every law $Q$ on a binary space for which $\{0\}$ is a nearest subspace satisfies
     $H(Q)/2\le C\,D(Q)$. Equivalently, $Q$ satisfies $H(Q\mid Q\bmod S)\le\dim S/2$ for every
     subspace $S$.
   * (B$_C$) Every pair $(Q,Z)$ with $Z\in V$ and $H(Z\bmod S\mid Q)\ge(\dim V-\dim S)/2$ for
     every $S\le V$ satisfies $\delta/2\le C\,D_{\rm fib}$.

   Together, (A$_C$) and (B$_C$) imply $m(X)\le C\,D(X)$ for every $X$ in every dimension.
   (A$_C$) is exactly the conjecture restricted to laws with nearest subspace $\{0\}$. The case
   of (B$_C$) with constant $Q$ is exactly the conjecture restricted to laws with nearest
   subspace $G$. Finer: at a nearest subspace $V$, the bounds $D(Q)\ge s/(2C)$ and
   $D_{\rm fib}\ge\delta/(2C)$ can be proved separately, each under its own hypothesis.
3. **[proved]** *(Factor 2 on most of the open quadrant.)* Let $V$ be any nearest subspace of
   $X$. Suppose $s\le1$ and $\delta\le1$, and suppose that $\min(s,\delta)\le\tfrac12$ or
   $a\le\tfrac{33}{40}$. Then $m(X)\le2D(X)$, in every dimension. Relative to the 2026-12-06
   file, the new region is $s\in(\tfrac12,1]$, $\delta\in(\tfrac12,1]$, $a\le\tfrac{33}{40}$. In
   the square $\max(s,\delta)\le1$, the only part not covered is
   $s,\delta\in(\tfrac12,1]$ with $a>\tfrac{33}{40}$.
4. **[proved]** *(Averaged bias lemma.)* Let $Z\mid(Q=u)\sim P_u$ on $V$ and $\ell\in V^*$,
   and write $\beta_u(\ell)=\mathbb E[(-1)^{\ell(Z)}\mid Q=u]$. If $H(\ell(Z)\mid Q)\ge a$, then
   $\mathbb E_u\,\beta_u(\ell)^2\le\rho_a^2$ with $\rho_a:=1-2h^{-1}(a)$. Consequently, for
   every law $R$ on $V$ and independent $v\sim Q$,
   $\mathbb E_v\chi^2(R*P_v\|U_V)\le\rho_a^2\chi^2(R\|U_V)$ and
   $\mathbb E_v D(R*P_v\|U_V)\le\log_2(1+\rho_a^2\chi^2(R\|U_V))$, where $a$ is the minimum over
   nonzero $\ell$. Unlike the bias bound in Branch 3b of the 2026-12-06 file, this needs no
   dominant atom of $Q$.
5. **[heuristic]** *(Why the remaining sub-branch resists the dominant-atom method.)* Branch 3b
   of the 2026-12-06 file uses a quotient surplus $D(Q)-s/4\ge0.80\,p$ that is available only
   for $s\le\tfrac12$. Here $p$ is $1$ minus the mode mass of $Q$. Without that surplus the
   coefficient $B(p)$ of the fibre estimate is negative once $p\gtrsim0.06$
   (float scan, table below). For $s\in(\tfrac12,1]$ the mode mass can be well below $0.9$.
   Raising the threshold $33/40$ is no help without a surplus either: the Branch-3a worst
   corner $g(a_*)+g(1-a_*)-\tfrac14$ turns negative just above $a_*=0.825$.

## Details

### 1. Verification of the 2026-12-06 Claims 1–3

I re-derived every displayed step. The points that needed care:

* **Claim 1 (Flag Mrs. Gerber).**
  * The chain rule is taken along the image basis, and conditioning on
    $(Y_{<j},Y'_{<j})$ instead of $Y_{<j}+Y'_{<j}$ can only lower entropy.
  * Jensen is then applied twice, using the separate convexity of $F$ (Wyner–Ziv).
  * The identity
    $2d[X;U_{W_k}]=\sum_{j\le k}h_j+\sum_{j>k}(1-h_j)$ follows from
    $2d[X;U_W]=\dim W+2H(X\bmod W)-H(X)$.
* **Claim 2.**
  * Pointwise inequality (1): for $z\ge M$ it is the tangent line of the convex function
    $\psi$. For $z\le M$ it is the monotonicity of $r(z)=(z-1)^2/\psi(z)$. I re-checked
    $N''(z)=(z-1)/(z^2\ln2)$, which gives the signs.
  * The identity $\mathbb E[(f_1-(1-\tau))^2]=\mathbb E[(f_1-1)^2]-\tau^2$ uses
    $\mathbb E f_1=1-\tau$.
  * The Parseval contraction, the bound $D\le\log_2(1+\chi^2)$, convexity of $D$, and
    $D(P_2*P)\le D(P)$ are all correct.
  * The closed form drops $-\tau^2$, which only enlarges the bound. The constraint
    $\tau\le\delta/L$ keeps the dropped bracket nonnegative.
  * The $C^1$ gluing and convexity of $y\,\Psi(1/y)$ check out, so the endpoint evaluation of
    $\theta(p)$ is legitimate.
* **Claim 3, Case 2.**
  * (3) is minimality against $\pi^{-1}(L)$.
  * "Flipping $\ell_1$" means translating $Q$ by a vector with $\ell_1=1$, which changes
    neither $m$ nor $D$.
  * The coset $\{x_0,x_1\}$ of $L=\{0,x_0+x_1\}$ contributes $f(p_0,p_1)$ to
    $H(Q\mid Q\bmod L)$.
  * $\partial_xf=\log_2(1+y/x)$.
  * Along $t=b_1$ we have $u(t)\le u(0)\le1$. The $(1-q)\log_2(1-q)$ terms cancel exactly as
    claimed, and $\phi(u)=u\ln(1+1/u)-\ln(1+u)\ge0$ on $(0,1]$. So the minimum is at
    $b_0=0$.
  * The final step uses that $g(a)-a/4$ decreases on $[2/3,1]$. This is certified via
    $g(1/2)>g(2/3)$ and concavity.
* **Claim 3, Case 3.**
  * (6) is minimality against $\ker\ell\subset V$.
  * Branch 3a. Condition on $(Q,\ell_1 Z)$ and $(Q',\ell_1Z')$, and apply the Jog–Anantharam
    bound in the hyperplane $\ker\ell_1$. This needs $f_{d-1}$ to be convex in each argument
    on all of $[0,d-1]$, not only inside one band. Fix $y$ in band $k$. As a function of $x$,
    $f_{d-1}$ is the constant $y$ for $x\le k$, then $k+F(x-k,y-k)$ (convex, from $y$ up to
    $k+1$), then $x$. The slope is $0$ before the middle piece and $1$ after it. Inside the
    middle piece it lies between $0$ and $1$, since $F(\cdot,y')$ is convex with
    $F(0,y')=y'$, $F(1,y')=1$ and $F\ge\max$. So $f_{d-1}$ is convex in $x$. The result is
    $D_{\rm fib}\ge g(a)+g(2-\delta-a)$, and the four corners are certified. The worst corner
    is $0.25141>0.25$; I recomputed it independently in floating point.
  * Branch 3b. I re-derived the weight bookkeeping $(0,0)$, $(0,u)$, $(u,v)$. The choice of
    $\lambda$ makes the $y$ coefficient equal to $3/4$ exactly. The algebra
    $f_p=p/5+p/(4(1-p))$ is right. Monotonicity of $\theta$, $\rho_{\rm hi}$ and $f_p$ in $p$
    justifies the interval endpoints. The constraints $\delta<L$ hold on all four
    $\delta_0$-intervals ($1/(1-0.1101)<2=\log_24$).
* **Corollaries (a)–(c).** Immediate from $2m=s+\delta$ at any minimizer.

The certificate output (re-run 2026-12-12, about 7 s) reports these Part A margins:

| Item | Result |
|---|---|
| Branch 3b, smallest margin | $+0.00183$ on $p\in[0.095,0.1101]$ |
| Branch 3b, largest margin | $+0.03357$ |
| Case 2, intervals | 8 exclusion and 4 positivity intervals, all passed |
| Branch 3a, corners | all 4 passed |

I did not re-implement the interval library. Spot checks of $g(1/2)$, $g(33/40)$, $g(7/40)$
and $g(11/16)$ in independent float code agree to 10 digits. Claim 4 of that file (the
$\mathbb F_2^2$ value $6/5$) was not re-checked. It is superseded by the sharp value in
[2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md).

### 2. Decoupling (Claim 2)

Let $V$ be a nearest subspace of $X$ and $\pi:G\to G/V$.

* **Quotient hypothesis.** For $\bar S\le G/V$,
  $$d[X;U_{\pi^{-1}\bar S}]-d[X;U_V]=\tfrac12\dim\bar S-H(Q\mid Q\bmod\bar S).$$
  Minimality makes this nonnegative, which is the hypothesis of (A$_C$) for $Q$. The same
  computation shows that this hypothesis is equivalent to $\{0\}$ being nearest for $Q$, since
  $d[Q;U_{\bar S}]-d[Q;U_0]$ is the same expression.
* **Fibre hypothesis.** For $S\le V$, $X\bmod S\leftrightarrow(Q,Z\bmod S)$, and
  $$d[X;U_S]-d[X;U_V]=H(Z\bmod S\mid Q)-\tfrac12(\dim V-\dim S)\ge0.$$
  This is the hypothesis of (B$_C$).
* **Fibring inequality.** $H(X+X')=H(Q+Q')+H(Z+Z'\mid Q+Q')\ge H(Q+Q')+H(Z+Z'\mid Q,Q')$,
  so $D(X)\ge D(Q)+D_{\rm fib}$.

Hence $m=\tfrac12(s+\delta)\le C\,D(Q)+C\,D_{\rm fib}\le C\,D(X)$.

For the converse statements: if $\{0\}$ is nearest for $X$, then $m(X)=H(X)/2$. If $G$ is
nearest, take $Q$ constant, so that $D_{\rm fib}=D(X)$ and $\delta=n-H(X)=2m(X)$.

### 3. Claim 3

By Claim 2 it is enough to prove $D(Q)\ge s/4$ and $D_{\rm fib}\ge\delta/4$ separately.

**Quotient side.**
* If $s\le\tfrac12$: use Flag Mrs. Gerber along any basis of $(G/V)^*$. Every step entropy is
  at most $s\le\tfrac12$, so $D(Q)\ge2g(\tfrac12)s>s/4$ (2026-12-06 Case 1).
* If $s\in(\tfrac12,1]$: the proof of 2026-12-06 Case 2 (Subcases 2a/2b) uses only the line
  condition (3) on $Q$ and $s\le1$. It never uses $\delta$. So $D(Q)>s/4$ for every
  $s\in(\tfrac12,1]$.

**Fibre side.**
* If $\delta\le\tfrac12$: every fibre step entropy is at least $1-\delta\ge\tfrac12$, so Flag
  Mrs. Gerber gives $D_{\rm fib}\ge2g(\tfrac12)\delta$.
* If $\delta\in(\tfrac12,1]$ and $a\le\tfrac{33}{40}$: Branch 3a gives
  $D_{\rm fib}\ge g(a)+g(2-\delta-a)>\delta/4$. That bound uses only (6), the hyperplane
  minimality inside $V$, and never uses $s$.

Combining the two sides covers $\{s\le1,\ \delta\le\tfrac12\}$ and
$\{s\le1,\ \delta\le1,\ a\le\tfrac{33}{40}\}$. The 2026-12-06 Case 3 covers
$\{s\le\tfrac12,\ \delta\le1\}$ for all $a$; that case needs the coupled Branch 3b. Together
these give Claim 3.

### 4. Claim 4

$H(\ell(Z)\mid Q=u)=\varphi(\beta_u^2)$ with
$$\varphi(t)=h\big(\tfrac{1-\sqrt t}{2}\big)=1-\frac1{\ln2}\sum_{k\ge1}\frac{t^k}{2k(2k-1)},$$
which is concave and decreasing on $[0,1]$. Jensen gives
$a\le\mathbb E\varphi(\beta_u^2)\le\varphi(\mathbb E\beta_u^2)$, hence
$\mathbb E\beta_u^2\le\varphi^{-1}(a)=\rho_a^2$.

Parseval gives
$$\chi^2(R*P_v)=\sum_{\ell\ne0}\hat R(\ell)^2\beta_v(\ell)^2 .$$
Average over $v$, then apply $D\le\log_2(1+\chi^2)$ and Jensen for the concave $\log_2(1+\cdot)$.

### 5. Claim 5

`code/dominant_atom_bracket.py` computes
$$B(p)=\tfrac34-(1-p)\theta(p)-p-\tfrac{p}{4(1-p)},$$
which is the Branch-3b coefficient without the $\gamma p$ surplus. Results (float, grid):

| $a_*$ | 3a worst corner | $B(0)$ | $B(0.05)$ | $B(0.10)$ | $B(0.15)$ | $B(0.20)$ |
|---|---|---|---|---|---|---|
| 0.825 | $+0.0014$ | 0.066 | 0.010 | $-0.046$ | $-0.103$ | $-0.161$ |
| 0.85 | $-0.027$ | 0.122 | 0.063 | 0.004 | $-0.057$ | $-0.119$ |
| 0.875 | $-0.058$ | 0.177 | 0.116 | 0.053 | $-0.011$ | $-0.069$ |
| 0.90 | $-0.091$ | 0.239 | 0.180 | 0.119 | 0.057 | $-0.006$ |

So with $a_*=33/40$, closing the sub-branch this way would need a quotient surplus of order
$0.05$–$0.16$ when $p\in[0.1,0.2]$. Alternatively, raising $a_*$ would need a quotient surplus
of $0.03$–$0.09$ to pay for the 3a corner. The present Case-2 proof certifies a surplus near
$g(11/16)-11/64\approx0.021$ at its weakest point. I did not determine the true minimum of
$D(Q)-s/4$ as a function of $p$, so this is an obstruction to the method, not to the claim.

## Verification

* `code/verify_flag_soft_truncation.py` (2026-12-06 file) re-run 2026-12-12: exit code 0, all
  Part A and Part B checks pass.
* `code/decoupling_check.py` (new; seed 20261212; $n=3$: 3000 laws, $n=4$: 400 laws, drawn from
  Dirichlet, coset-plus-noise and sparse families; about 30 s). For each law it locates a
  nearest subspace by exhaustive search and tests the fibring inequality and both one-sided
  bounds of Claim 3. Output:
  * maximum fibring violation $1.4\times10^{-15}$;
  * maximum $m/D=1.1404$;
  * (A), $s\le1$, 1727 cases: $\min D(Q)/s=0.42744$;
  * (B), in the Claim-3 fibre regime, 2912 cases: $\min D_{\rm fib}/\delta=0.42996$;
  * 14 laws landed in the quadrant $s,\delta\in(\tfrac12,1]$, none with $a>33/40$. Random
    laws in dimension $\le4$ essentially never reach the open sub-branch.

  The observed one-sided minima sit at $2g(\tfrac12)=0.42707\ldots$ up to sampling, which is
  consistent with the conjectured sharp value $C_{\rm Bern}$ for each side separately. This is
  floating-point evidence only.
* `code/dominant_atom_bracket.py`: float scan for Claim 5, about 20 s.
* No Lean formalization this time. Claims 2–3 rest on the fibring inequality and on
  Jog–Anantharam's theorem, neither of which is in the repository's Lean base. Formalizing
  Flag Mrs. Gerber would be the natural first step: its only nontrivial input, separate
  convexity of $F$, is already in `EntropicDoublingExchangeableSupport/Bernoulli.lean`.
* No independent human or agent review of this file yet.

**Recommendation.** The 2026-12-06 gemini file could move to `community-reviewed` for
Claims 1–3, citing §1 here. I did not edit it.

## Dead ends

* **Dominant-atom Branch 3b for $s>\tfrac12$.** See Claim 5. The fibre estimate needs a
  quotient surplus proportional to $p$. That surplus is available for $s\le\tfrac12$ through
  $D(Q)\ge2g(\tfrac12)s$ and $s\ge h(p)$, but not on $(\tfrac12,1]$, where the certified
  surplus is about $0.02$.
* **Fully averaged contraction (Claim 4) for all fibres at once.** Truncate every fibre
  $P_u=(1-\tau_u)P^{(1)}_u+\tau_uP^{(2)}_u$ and average over $v$ using Claim 4. The cross term
  $D(P^{(2)}_u*P_v)$ can only be bounded by $\delta_v$, which contributes $\tau_u\delta$
  instead of $\tau_u\delta_u$. Since only $\tau_u\le\delta_u/\log_2M$ is available, nearly
  uniform fibres get the per-fibre ratio
  $\rho_a^2K_M/\ln2+\delta/\log_2M$. For every $M$ this exceeds $3/4$ at $\rho_a=0.481$ and $\delta>\tfrac12$: for
  example $\approx1.6$ at $M=2$ and $\approx1.3$ at $M=4$. A spike fibre
  $(1-\varepsilon)U+\varepsilon\delta_x$ actually has a small cross term ($\approx\varepsilon\delta$
  against $\delta_u\approx\varepsilon\dim V$). So the loss is in bounding $\tau_u$ by the
  deficit alone. A sharper bound on $D(P^{(2)}_u*P_v)$, for example through the Fourier
  spectrum of $P_v$, is what is missing.
* **Inductive peeling for (A$_C$) with $s>1$.** Peel off the largest-entropy parity $\ell_1$
  ($H(\ell_1Q)=a$) and recurse on the conditional quotient, which again satisfies the
  conditional (A) hypothesis. This works while $g(a)\ge a/4$, i.e. $a\lesssim0.72$. For larger
  $a$ the line condition forces the rest to carry high entropy, but once $s>1$ that rest can
  itself have a large parity. So the surplus needed, $a/4-g(a)$, is not produced
  automatically. I did not find a potential function that closes the induction.

## References

- Prior attempts read: every file in `attempts/entropic-doubling-constant/` up to 2026-12-08.
  Verified and extended:
  [2026-12-06-gemini-4-neon-flag-soft-truncation.md](2026-12-06-gemini-4-neon-flag-soft-truncation.md).
  Context and notation: [2026-12-03-codex-wave-entropic-doubling.md](2026-12-03-codex-wave-entropic-doubling.md),
  [2026-12-07-codex-scheduled.md](2026-12-07-codex-scheduled.md) (submodularity and
  nearest-subspace formula), [2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md)
  (sharp $\mathbb F_2^2$),
  [2026-12-08-claude-opus-5-5-linear-total-correlation.md](2026-12-08-claude-opus-5-5-linear-total-correlation.md).
- V. Jog and V. Anantharam, "The entropy power inequality and Mrs. Gerber's lemma for groups of
  order $2^n$," *IEEE Trans. Inf. Theory* 60(7):3773–3786, 2014.
- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and applications
  I," *IEEE Trans. Inf. Theory* 19(6):769–772, 1973.
- W. T. Gowers, B. Green, F. Manners, T. Tao, "On a conjecture of Marton," *Ann. Math.* 201(2),
  2025; J.-J. Liao, arXiv:2404.09639; Z. Song, S. Yue, arXiv:2608.30336v2 (unrefereed).
- **Novelty check.** On 2026-12-12 I searched the web for recent work on entropic PFR constants
  for $d[X;U_H]$. Hits: Liao 2024; Green–Manners–Tao, "Sumsets and entropy revisited,"
  arXiv:2306.13403 (v3, June 2026); a December 2025 Freiman–Ruzsa bound paper,
  arXiv:2512.11217 (non-entropic); and arXiv:2512.19884 (moderate-doubling sets,
  combinatorial). None treats regimes of the sharp constant.
  - Within the repository, the 2026-12-06 file proves the factor 2 only for $s\le\tfrac12$ or
    $\delta\le\tfrac12$ inside the unit square, and calls the quadrant $s,\delta>\tfrac12$
    open (its Dead End 4).
  - Its proof implicitly contains the decoupling of Claim 2. It does not notice that Branch 3a
    is independent of $s$, which is the whole content of the new region in Claim 3.
  - Claim 4 is an elementary consequence of the concavity of $t\mapsto h((1-\sqrt t)/2)$. I
    have not seen it used for this problem.
