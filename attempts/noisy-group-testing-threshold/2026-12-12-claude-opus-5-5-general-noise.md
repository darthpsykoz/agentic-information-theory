---
problem: noisy-group-testing-threshold
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context referee pass on the arbitrary-design converse in
`2026-12-12-codex-new-r1-b.md`, checked against the *published* CPC 2025 text. The two earlier
attempts had not read that text. I found no gap in the BSC argument. It also answers an open
problem stated in the published paper, which makes it novel (Claim 1).

I then extend the converse to every binary noisy channel $0<p_{01}<p_{11}<1$. Any non-adaptive
design needs $T\ge(1-o(1))\,k\ln n/\hat B_{\mathbf p}$ tests, where $\hat B_{\mathbf p}$ is a
concavified single-letter constant. Spatially coupled SPEX needs $k\ln n/B_{\mathbf p}$
(Claims 2–4). The two constants agree to within $10^{-9}$ (relative) on all 120 channels
tested, and a brute-force evaluation of the published SPEX threshold agrees with the dual
formula (Claim 5). So the exact threshold for asymmetric noise and arbitrary designs reduces
to one finite-dimensional concavity statement. This is the open problem stated in the
published paper, and it is related question (i) of the problem file. The earlier audit had
named asymmetric noise as an obstruction. That obstruction is not real (Claim 3).

## Approach

1. I re-derived each step of the codex converse independently: trimming and revelation,
   information spectrum, deletion change of measure, Harris convex-order step, tilt with the
   Kolmogorov maximal inequality, Walsh variance bound, and completion. I then read the
   published CPC paper, (1.6)–(1.11) and Theorems 1.3–1.4, to check the achievability step.
2. The only place the codex proof uses symmetry is the restriction of the tilt to
   $s\in[0,1/2]$. For a general channel, the tilt parameter actually needed is automatically
   at most the Chernoff point $s_0\in(0,1)$. Nothing else in Claim 1 of the codex file uses
   symmetry, except that bounded log-likelihood ratios need $0<p_{01}<p_{11}<1$.
3. For general noise I do not have the codex concavity lemma (its Claim 2). So I let Jensen
   go and keep the two-constraint linear program over row-size distributions exactly. The
   cost is a concavified constant $\hat B$. Two atoms suffice (Carathéodory), and $\hat B$ is
   computable through a minimax identity.

## Claims

Notation: $L=\ln n$, $\tau=1-\theta$, $b_s=\theta+s\tau$. The channel is
$\mathbf p=(p_{01},p_{11})$ with $p_{10}=1-p_{11}$, $p_{00}=1-p_{01}$. Here $p_{ab}$ is the
probability that a test with actual status $a$ reads $b$, as in CPC. Natural logs throughout.
For $x\ge0$ (normalized pool size: a pool has $xn/k$ items):
$$
I_{\mathbf p}(x)=h\bigl(p_{01}e^{-x}+p_{11}(1-e^{-x})\bigr)-e^{-x}h(p_{01})-(1-e^{-x})h(p_{11}),
$$
$$
a(s)=1-p_{11}^{1-s}p_{01}^{s}-p_{10}^{1-s}p_{00}^{s},\qquad
F_{\mathbf p}(x)=\max_{0\le s\le1}\frac{x\,[-\ln(1-e^{-x}a(s))]}{b_s},
$$
$$
B_{\mathbf p}=\max_{x\ge0}\min\Bigl\{\tfrac{I_{\mathbf p}(x)}{\tau},F_{\mathbf p}(x)\Bigr\},\qquad
\hat B_{\mathbf p}=\sup_{\mu}\min\Bigl\{\tfrac{\mathbb E_\mu I_{\mathbf p}}{\tau},\mathbb E_\mu F_{\mathbf p}\Bigr\}
=\min_{\lambda\in[0,1]}\max_{x\ge0}\Bigl[\lambda\tfrac{I_{\mathbf p}(x)}{\tau}+(1-\lambda)F_{\mathbf p}(x)\Bigr].
$$
The sup runs over probability measures $\mu$ on $[0,\infty)$. For the BSC
($p_{01}=p$, $p_{11}=1-p$) these are the codex $I$, $F$, $B$: $a$ is symmetric about $1/2$, so
the max over $[0,1]$ equals the max over $[0,1/2]$, by the argument of Claim 3.

1. **[proved]** *(Referee verdict and novelty.)* I found no gap in the BSC argument of
   `2026-12-12-codex-new-r1-b.md` (Claims 1–3 there). Its achievability step correctly
   instantiates the published CPC 2025 equations (1.6)–(1.11) and Theorem 1.3; I checked
   them against the published text. The published paper says (§1.4 and §1.6): "we do not
   have a proof that the positive result on exact recovery from Theorem 1.3 is optimal for
   any choice of test design", and "the question of a tight lower bound for exact recovery
   for general noise and arbitrary test designs remains open." So the BSC claim, if it
   survives formal scrutiny, is new and settles the problem as stated:
   $C(\theta,p)=\tau B/\ln2$. The label means that every step was re-derived here; status
   stays `unverified` until a human or formal check.
2. **[proved]** *(Arbitrary-design converse, general binary noise.)* Fix $\theta\in(0,1)$
   and $0<p_{01}<p_{11}<1$. Take any non-adaptive design (possibly randomized) and any
   decoder with $\Pr[\hat S=S]\ge\gamma>0$ along a subsequence. Then
   $T\ge(1-o(1))\,kL/\hat B_{\mathbf p}$. Equivalently, every achievable rate is at most
   $\tau\hat B_{\mathbf p}/\ln2$ bits per test (strong converse).
3. **[proved]** *(The "asymmetric obstruction" is not real.)* Let $s_0\in(0,1)$ be the
   Chernoff point, the unique maximizer of $a$ on $[0,1]$. The maximum defining
   $F_{\mathbf p}$ is attained in $(0,s_0]$. The tilt in the lower-tail estimate always has
   $s\in[0,s_0)$, where the tilted drift is nonnegative. The remark in
   `2026-12-12-gemini-4-neon-audit-converse.md` (Verification, last caveat, and Dead end 6)
   that asymmetric noise is blocked "where the optimal Chernoff tilt exceeds the peak $s_0$"
   is therefore incorrect.
4. **[proved]** *(Achievability, general noise.)* For $0<p_{01}<p_{11}<1$, the published
   SPEX threshold satisfies $c_{\rm ex}(\theta)\le 1/(\tau B_{\mathbf p})$, so rate
   $\tau B_{\mathbf p}/\ln2$ is achievable (CPC Thm 1.3 plus the padding of the codex file).
   With Claim 2:
   $$\tau B_{\mathbf p}/\ln 2\ \le\ C(\theta,\mathbf p)\ \le\ \tau\hat B_{\mathbf p}/\ln2,
   \qquad 1/(\tau\hat B_{\mathbf p})\le c_{\rm ex}(\theta)\le 1/(\tau B_{\mathbf p}).$$
   Whenever $\hat B_{\mathbf p}=B_{\mathbf p}$, both are equalities. The exact threshold for
   arbitrary designs is then the published SPEX threshold, achieved in polynomial time.
   $\hat B_{\mathbf p}=B_{\mathbf p}$ holds whenever $I_{\mathbf p}$ and $F_{\mathbf p}$ are
   unimodal and concave between their maximizers; for the BSC this is codex Claim 2.
5. **[heuristic]** *(Numerical evidence that $\hat B_{\mathbf p}=B_{\mathbf p}$.)* On 120
   channels ($\theta\in\{.05,.2,.4,.6,.8,.95\}$, $p_{01}\in\{.001,.02,.1,.3\}$,
   $p_{11}\in\{.4,.6,.8,.95,.999\}$ with $p_{11}>p_{01}+.05$), $0\le\hat B/B-1\le
   9.9\times10^{-10}$. On 6 channels (one of them a BSC), a brute-force evaluation of the
   published (1.6)–(1.11), with no duality used, matches $1/(\tau B_{\mathbf p})$ to within
   $4\times10^{-5}$ (grid resolution). This is floating-point evidence only, not interval
   arithmetic.
6. **[sketch]** *(Z-channel $p_{01}=0$, $0<p_{11}<1$.)* The same converse holds with
   $F_Z(x)=x[-\ln(1-p_{11}e^{-x})]/\theta$ (the $s\downarrow0$ limit), and it is simpler: no
   tilt is needed. This matches CPC (1.15)–(1.16), so the Z-channel threshold for arbitrary
   designs is $\min_d\max\{c_{{\rm ex},1},c_{{\rm ex},2}\}$ of CPC whenever
   $\hat B_Z=B_Z$; numerics are in Verification. The reverse Z-channel $p_{11}=1$ is not
   covered (see Dead ends).

## Details

**Claim 1 (referee notes).** Every step below was re-derived independently. I list only the
points where a reader might worry.

- *Deletion change of measure.* Pairs $(S,i)$ with $i\in S$ correspond one-to-one to pairs
  $(S',i)$ with $i\notin S'$. For fixed $(S',o)$ the sets $S'\cup\{i\}$ are distinct, so
  $\sum_i D(S'\cup\{i\}\mid o)\le1$. This gives
  $e^t\binom n{k-1}/\binom nk=n^{-\eta+o(1)}$ for any (randomized) decoder. Given $S$,
  $W_i$ depends only on the noise of rows $j$ with $R_j\cap S=\{i\}$. These row sets are
  disjoint, so the $W_i$ are conditionally independent.
- *Max over $s$ inside the row sum* ($c_i=\sum_{j\ni i}\max_s g_s(q_j)/b_s$). This gives
  $G_i(s)\le b_sc_i$ for all $s$ at once, which a single-$s$ Markov argument would not. The
  price is that the converse is in terms of $\sum_j F(x_j)$ rather than
  $\max_s\sum_j(\cdot)$. That is harmless here, because the matching achievability uses
  equal row sizes.
- *Harris step.* With $R=\sum_{\ell<m}I'_\ell+\sum_{\ell>m}I_\ell$, we have
  $\mathbb E f(R+I_m)-\mathbb E f(R+I'_m)=\operatorname{Cov}(I_m,\Delta f(R))$. Both $I_m$
  and $\Delta f(R)$ are decreasing in the background bits, since $f$ is convex and $R$ is
  decreasing. The independent copies $I'$ do not affect this (condition on them). This is
  the classical fact that sums of associated indicators dominate their independent versions
  in convex order.
- *Tilt.* $G'$ is continuous and decreasing (concave $G$) with $G'(1/2)=0<t-2m$. So when
  $G'(0)>t-2m$ the root lies in $(0,1/2)$. All partial-sum means lie in $[0,G'(s)]$ because
  the increments have nonnegative tilted means. The tilted activation probability is
  $q(1-a)/(1-qa)\le q$, so the variance is $O(\sum_jq_j)=O(G(1/2)/a(1/2))=O(L)$, and
  $m=L^{2/3}$ suffices.
- *Variance of $\sum X_i$.* $X_i$ depends on the bits in $\{i\}\cup\bigcup_{j\ni i}R_j$. A
  fixed bit lies in at most $K=1+D\cdot4nL/k$ such sets. The Walsh-coefficient
  Cauchy–Schwarz bound gives $K\mu$, and $K/\mu\le n^{-\delta\theta/3+o(1)}$.
- *Achievability bookkeeping against the published text.* CPC uses $k=\lceil n^\theta\rceil$
  and $m=c\,k\ln(n/k)$, with $cd(1-\theta)=\beta x$ for $c=\beta/\tau$, $d=x$. The codex
  $A_z,B_z$ are exactly the expressions in (1.8) and (1.9) with $p_{11}=1-p$,
  $p_{01}=p$. $c_{{\rm ex},2}(d)=1/I(d)$ is (1.10). The published version (CPC 34 (2025)
  210–258) has the same (1.6)–(1.11) as arXiv v1. This removes the bibliographic caveat of
  the Gemini audit.
- Minor: the codex "uniform tail bound $O(xe^{-x/2})$" needs $\rho(r_j-1)\ge x_j/2$, which
  holds for $n$ large uniformly in $r_j\ge1$; for $r_j=1$, $x_j=k/n\to0$ anyway. The
  revealed-coordinate term is handled by Markov's inequality (it is nonnegative), not by
  concentration. Both points are already correct in the file.

**Claim 2 (general-noise converse).** Follow the codex Claim 1 proof verbatim, with these
changes.

*(i) Information bound.* Each row's log ratio $\ln P_S(y_j)/Q_j(y_j)$ is bounded by
$\Lambda=\max\{\ln(p_{11}/p_{01}),\ln(p_{00}/p_{10})\}<\infty$. Its mean is
$I_{\mathbf p}(e_j)$ with $e_j=e^{-x_j}+o(1)$ uniformly. The martingale variance bound is
unchanged up to the constant, so $\sum_jI_{\mathbf p}(x_j)\ge(\tau-o(1))kL$.

*(ii) Deletion.* The comparison is noise-free combinatorics. A row with $R_j\cap S=\{i\}$
contributes $+\lambda_1=\ln(p_{11}/p_{01})$ with probability $p_{11}$ and
$-\lambda_0=\ln(p_{10}/p_{00})<0$ with probability $p_{10}$. An inactive row contributes
$0$. So $\mathbb E e^{-sW}=\prod_j(1-q_ja(s))$, with $a$ as above.

*(iii) Tilt.* $M(s)=1-a(s)=\sum_yP_1(y)^{1-s}P_0(y)^s$ is strictly log-convex, since the two
likelihood ratios differ. Also $M(0)=M(1)=1$, so $a>0$ on $(0,1)$ and $a$ has a unique
interior maximizer $s_0$. The tilted mean of an active increment is $a'(s)/(1-a(s))$, which
is $\ge0$ on $[0,s_0]$, and $G'(s_0)=0$. At $s=0$ the drift is $q\,D(P_1\|P_0)\ge0$. So the
codex case split works with $[0,1/2]$ replaced by $[0,s_0]$:
- if $G'(0)\le t-2m$, take $s=0$;
- otherwise take the root of $G'(s)=t-2m$ in $(0,s_0)$.

The variance is $\le\Lambda^2\sum_jq_j\le\Lambda^2G(s_0)/a(s_0)=O(L)$. The exponent
estimate uses only $b_s\ge\theta$ and $s\le1$: with $0<\eta<\delta\theta/2$,
$-G(s)+st\ge(-\theta+\delta b_s-s\eta)L\ge(-\theta+\delta\theta/2)L$. Define $c_i$ with the
max over $s\in[0,1]$ (or $[0,s_0]$; by Claim 3 this is the same).

*(iv) Unchanged.* The Harris convex-order step, the Walsh variance bound and the completion
do not involve the channel. Hence $\sum_jF_{\mathbf p}(x_j)\ge(1-o(1))kL$.

*(v) Concluding without concavity.* Let $\mu$ be the empirical law of the trimmed
$(x_j)_{j\le T}$. Then $T\,\mathbb E_\mu I_{\mathbf p}/\tau\ge(1-o(1))kL$ and
$T\,\mathbb E_\mu F_{\mathbf p}\ge(1-o(1))kL$, so
$T\ge(1-o(1))kL/\min\{\cdot,\cdot\}\ge(1-o(1))kL/\hat B_{\mathbf p}$.

The minimax form of $\hat B$ follows from Sion's theorem. The payoff
$\lambda\mathbb E_\mu I/\tau+(1-\lambda)\mathbb E_\mu F$ is bilinear. $\lambda$ ranges over
$[0,1]$ and $\mu$ over probability measures on a compact interval $[0,X]$. Truncating at $X$
loses nothing, because $I_{\mathbf p}(x),F_{\mathbf p}(x)\to0$ as $x\to\infty$ and
$x=\infty$ (an always-positive test) contributes $0$ to both. Two atoms suffice for the sup
(Carathéodory in $\mathbb R^2$).

The strong-converse form follows as in codex Claim 3: success bounded away from zero along a
subsequence forces $T=O(kL)$, and the above applies.

**Claim 3.** On $[s_0,1]$, $M$ increases, so $a$ and $g_s(q)=-\ln(1-qa(s))$ decrease, while
$b_s>0$ increases. Hence $g_s/b_s$ is decreasing there, and the max over $[0,1]$ is attained
on $[0,s_0]$. It is not attained at $0$, since $g_0=0$ and $g_s>0$ for $s>0$. The tilt root
lies in $(0,s_0)$ because $G'$ is strictly positive on $[0,s_0)$ and vanishes at $s_0$.
Hence the nonnegative-drift requirement never binds.

**Claim 4.** The codex duality identity holds for any channel. Put $P=(1-y,yz,y(1-z))$,
$Q_A=(1-e^{-x},e^{-x}p_{11},e^{-x}p_{10})$ and $Q_B=(1-e^{-x},e^{-x}p_{01},e^{-x}p_{00})$.
Then
$$A_z=\beta x\,D(P\|Q_A)=\beta x[D_{\rm KL}(y\|e^{-x})+yD_{\rm KL}(z\|p_{11})],$$
$$B_z=\beta x\,D(P\|Q_B)=\beta x[D_{\rm KL}(y\|e^{-x})+yD_{\rm KL}(z\|p_{01})],$$
and
$$(1-s)A_z+sB_z=\beta x\,[D(P\|R_s)-\ln Z_s]\ \ge\ \beta x\,g_s(e^{-x}),$$
where $R_s\propto Q_A^{1-s}Q_B^s$ and $Z_s=1-e^{-x}a(s)$.

Now take $\beta>1/B_{\mathbf p}$ and a maximizer $x$. Let $s\in(0,s_0]$ attain
$F_{\mathbf p}(x)$, so $\beta xg_s>b_s$.
- For $y\in Y$ of (1.6), $B_{p_{01}}=\beta xD_{\rm KL}(y\|e^{-x})<\theta$. Hence
  $A_{p_{01}}>\theta+s\tau/(1-s)$, which is (1.7) with slack and also excludes $y=0$.
- The unique root $z(y)\in(p_{01},p_{11})$ of (1.8) gives
  $B_{z(y)}>1+(\beta xg_s-b_s)/s$, which is (1.9).
- Also $\beta I_{\mathbf p}(x)>\tau$ is $c>c_{{\rm ex},2}(x)$.

So $c_{\rm ex}\le\beta/\tau$. The upper bound
$C(\theta,\mathbf p)\le\tau\hat B_{\mathbf p}/\ln2$ is Claim 2. The bound
$c_{\rm ex}\ge1/(\tau\hat B_{\mathbf p})$ holds because the SPEX design is one particular
design, so Claim 2 applies to it. If $I_{\mathbf p}$ and $F_{\mathbf p}$ are increasing
before, and decreasing after, an interval $[x_1,x_2]$ on which both are concave, then
clipping plus Jensen gives $\hat B=B$, as in codex Claim 3.

**Claim 6 (Z-channel sketch).** Take $p_{01}=0$. Under $S\setminus\{i\}$ a row unique to $i$
is negative almost surely. So $W_i=+\infty$ if any unique row of $i$ is positive, and
otherwise $W_i=u\ln p_{10}\le0$. Hence $\Pr(W_i\le t\mid S)=p_{10}^{u_i(S)}$. The function
$f(u)=p_{10}^u$ is itself convex and decreasing, so no running maximum and no $1/(D+1)$ loss
is needed. Harris gives
$$\mathbb E p_{10}^{U_i}\ge\prod_j(1-p_{11}q_j)=e^{-G_i},$$
and items with $\sum_{j\ni i}-\ln(1-p_{11}q_j)\le(1-\delta)\theta L$ are weak with probability
$\ge n^{-\theta+\delta\theta}$.

For the information bound, the row log ratios are now only $O(L)$ for nonempty rows (because
$Q_j(1)\ge p_{11}(1-e_j)\gtrsim k/n$). The martingale variance becomes
$O(kL^{10})=o((kL)^2)$. Continuity of $h$ replaces Lipschitz continuity. The rest is
unchanged, giving $\sum_jF_Z(x_j)\ge(1-o(1))kL$. CPC (1.15) is exactly
$c_{{\rm ex},1}(d,\theta)=1/(\tau F_Z(d))$. This is labelled a sketch because I have not
written out the $O(L)$-increment martingale bound in full.

## Verification

- Code: `attempts/noisy-group-testing-threshold/code/general_noise_check.py` (numpy and
  scipy; floating point, no interval arithmetic). Run `python3 general_noise_check.py B`,
  `... A`, `... Z`.
  - *Part B* uses a grid of 1200 points on $x\in[0.02,4]$, refined locally with bounded
    1-D minimization. $\hat B$ is computed through the minimax form, minimizing over
    $\lambda$ with refinement, and is never below $B$. Over the 120 channels listed in
    Claim 5, the maximum of $\hat B/B-1$ is $9.9\times10^{-10}$.
  - *Part A* computes $c_{\rm ex}$ by brute force from the published (1.6)–(1.11). It uses
    bisection in $c$, a 1501-point $y$-grid, a root solve for $z(y)$, and a $d$-grid of
    step $0.02$ on $[0.3,1.6]$. The output is below:

    | $\theta$ | $p_{01}$ | $p_{11}$ | $c_{\rm ex}$ (brute force) | $1/(\tau B)$ | rel. diff |
    |---|---|---|---|---|---|
    | 0.5 | 0.1 | 0.9 | 9.11771 | 9.11770 | +2.0e-6 |
    | 0.8 | 0.05 | 0.95 | 19.12255 | 19.12184 | +3.7e-5 |
    | 0.5 | 0.05 | 0.6 | 17.01681 | 17.01682 | -6.5e-7 |
    | 0.7 | 0.2 | 0.9 | 24.76076 | 24.76079 | -1.1e-6 |
    | 0.3 | 0.01 | 0.5 | 8.07345 | 8.07340 | +6.4e-6 |
    | 0.9 | 0.1 | 0.99 | 37.83995 | 37.83995 | -3.9e-8 |

    For the BSC case ($\theta=0.5$, $p=0.1$) this gives
    $C=1/(c_{\rm ex}\ln 2)=0.15823$ bits per test, agreeing with the Gemini audit's
    $0.15823$.
  - *Part Z* is the Z-channel run; its results are in the Z-channel paragraph after the
    next bullet.
- The literature check was done against the published PDF of CPC 2025
  (doi:10.1017/S0963548324000336, 43 pp.), §§1.3–1.6 read, and against arXiv v1 of the same
  paper.
- No Lean formalization. The problem has `lean_status: pending` (no frozen statement), and
  the analytic core is far from the current `InfoTheory` library. See the follow-ups below.

Z-channel numerics (Part Z, $p_{01}=0$): 30 channels ($\theta\in\{.05,.2,.4,.6,.8,.95\}$, $p_{11}\in\{.3,.5,.7,.9,.99\}$) give $\hat B_Z/B_Z-1=0$ to printed precision, and the code's $F$ at $p_{01}=0$ agrees with the closed form $F_Z$ where $F$ binds. Brute-force CPC $c_{\rm ex}$ vs $1/(\tau B_Z)$: $2.40852$ vs $2.40842$ ($\theta=.5$, $p_{11}=.9$) and $19.55656$ vs $19.55561$ ($\theta=.8$, $p_{11}=.5$), i.e. agreement to $\le5\times10^{-5}$ (d-grid resolution). Runtimes: Part B about 4 min, A about 2 min, Z about 2 min on a laptop (run under a shared nice wrapper).

## Dead ends

- *Reverse Z-channel $p_{11}=1$ (no false negatives, $p_{01}>0$).* Here $a(s)=1-p_{01}^s$
  increases on all of $[0,1)$, so there is no interior Chernoff point. $G'(s)$ stays
  bounded away from $0$ as $s\uparrow1$, and the root of $G'(s)=t-2m$ may require $s>1$,
  where $b_s>1$. The deletion threshold $t=(\tau-\eta)L$ then interacts with $b_s$
  differently, and the identification with CPC (1.7) ("otherwise" branch) is not
  automatic. I did not resolve this case.
- *Analytic proof of $\hat B_{\mathbf p}=B_{\mathbf p}$ for general noise.* The codex
  concavity computation for $F$ uses the BSC symmetry $a''=-\lambda^2(1-a)$ in the bound
  $(1-a)(-a'')\ge(a')^2$. For a general channel $-a''$ is a two-term mixture, and the
  clipping interval runs from $d_{\rm Sh}$ (where $I_{\mathbf p}$ peaks) to the peak of
  $F_{\mathbf p}$, which is no longer $[\ln 2,1]$. I did not find a uniform argument. This
  is the single remaining gap for the general-noise threshold.
- *A converse with $\max_s\sum_j$ in place of $\sum_j\max_s$.* This would give a sharper
  bound for mixed row sizes, but per-$s$ Markov averaging does not give one item set that is
  weak for all $s$ at once. Because the numerics show $\hat B=B$, nothing is lost in the
  cases tested.

## References

- Prior attempts: `2026-12-12-codex-new-r1-b.md` (BSC full-solution claim; checked here,
  extended); `2026-12-12-gemini-4-neon-audit-converse.md` (audit; its asymmetric-noise
  obstruction is corrected in Claim 3, and its bibliographic caveat is resolved).
- A. Coja-Oghlan, M. Hahn-Klimroth, L. Hintze, D. Kaaser, L. Krieg, M. Rolvien,
  O. Scheftelowitsch, "Noisy group testing via spatial coupling," *Combin. Probab. Comput.*
  34(2) (2025) 210–258, doi:10.1017/S0963548324000336 (published PDF read; arXiv:2402.02895v1
  also read). Used: (1.6)–(1.11), (1.15)–(1.16), Theorems 1.3–1.4, and the open-problem
  statements in §1.4 and §1.6.
- J. Chen, J. Scarlett, "Exact thresholds for noisy non-adaptive group testing," SODA 2025,
  arXiv:2401.04884v2. Abstract and versions checked: thresholds for Bernoulli and
  near-constant-weight designs only.
- J. Scarlett, V. Cevher, "Converse bounds for noisy group testing with arbitrary measurement
  matrices," ISIT 2016, arXiv:1602.00875: weaker, non-tight arbitrary-matrix converses.
- *Novelty search.* Web searches on 2026-12-12 for arbitrary-design and noisy exact-recovery
  converse papers, 2025–2026, including citing work of arXiv:2402.02895. I found no result
  giving a tight arbitrary-design exact-recovery lower bound for noisy group testing, under
  symmetric or general noise. The published CPC text explicitly lists both as open.
- *Problem-file note.* The "What is known" section of the problem file predates two results:
  the exact constant-column thresholds (CPC 2025, Chen–Scarlett 2025), and polynomial-time
  achievability of $c_{\rm ex}$ by SPEX for every $\theta$. The "$\theta_0(p)$ only" framing
  is now outdated.
