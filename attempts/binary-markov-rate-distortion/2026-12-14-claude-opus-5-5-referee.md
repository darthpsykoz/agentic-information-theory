---
problem: binary-markov-rate-distortion
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent adversarial referee audit of two attempts:
[2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) ("overlap", Claims O1–O3) and
[2026-12-13-codex-scheduled-dispersion.md](2026-12-13-codex-scheduled-dispersion.md)
("dispersion", Claims S1–S2). I re-derived every step and wrote my own checks, which do not
reuse the attempts' code. I found no mathematical error.

| claim | verdict |
|---|---|
| O1 gap $\ge b_p e^{-C_p/\sqrt{D-c}}$ | **PASS** (the cross-moment lemma is written at sketch level but is routine) |
| O2 first support change, (4)–(6), $n^{-3}$ window and limit | **PASS** |
| O3 $G(1/19)>0.00003960$ nats at $p=1/4$ | **PASS**, re-certified by brute force |
| S1 $\ln M^*=L_n(D)+O(1)$ for fixed $0<D\le c$ | **PASS-after-repair** (a citation repair only) |
| S2 uniform window above $c$ | **PASS** |

On the Novelty and Significance gate, the dispersion result S1–S2 clears it: **Draft as Note**.
The overlap bundle O1–O3 does not: **Hold**.

## Claims

1. **[proved]** (O1) The overlapping-window converse is correct. Every step of Details §1 checks
   out:
   - $\mathbb E f_i\ge0$ under any observed law conditional on the observed past.
   - Flip invariance of $T$ makes the conditional source law irrelevant.
   - $\ln(1-u)\ge-u-u^2$ holds for $|u|\le\frac12$.
   - The choice $t=M/(2\bar V)$ gives $M^2/(4\bar V)$ per block.
   - $M\asymp m r^m$, since each window mean lies in $2r^m[-(1+k),-1](1+o(1))$.
   - $\bar V\lesssim m\lambda^m$, which needs $\mu^2<\lambda$ and $\alpha\beta<\lambda$.
   - The $O(1)$ conversions $m=\pi/\theta+O(1)$ and $\theta^2=(d-c)/B+O((d-c)^2)$ hold.

   The cross-moment bound $\mathbb E|f_if_{i+j}|\le C\lambda^{m-j}\mu^{2j}$ is argued in a few
   lines. It is routine (positive eigenvector comparison per piece, with boundedly many
   junctions), but a manuscript would need the full proof. Relative to Claim 1 of
   [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md), the gain is exactly the
   factor $m\asymp(D-c)^{-1/2}$ in the prefactor. The exponent constant is unchanged.
2. **[proved]** (O2) Four parts check out:
   - The threshold equation $n\theta+\phi=\pi$, the impulse-response positivity argument and
     the uniqueness of the alternating sign change are correct.
   - The relaxed KL problem with $\mathbb E_\nu f\ge0$ has the KKT solution $\nu=P/(1-tf)$,
     and it is feasible near $d_n$.
   - The quadratic coefficient is $\kappa_n=m_n'^2/(2nV_n)$.
   - The Legendre step gives $\kappa e^2/(1-2w\kappa)$. I re-derived it by maximizing
     $\kappa x^2-(e-x)^2/(2w)$. Strictness of $2w\kappa<1$ comes from the fixed-$Q$ Gibbs
     comparison.

   I also re-derived the window limit
   $k^2x^2/(4\pi^4B^2K_p)$ from $u_n^{\rm alt}\sim-xk/(2\pi^2B)$ and $V_n\sim2K_p\lambda^n$.
3. **[proved]** (O3) I enumerated all $2^{20}$ words exactly, grouped by $(17^4T,F)$. Each
   logarithm was evaluated at 80 digits with explicit slack. This gives
   $\mathbb E\ln(1-\tfrac{23}{500}T)/20\ge 0.0000396008304$, so the stated
   $0.00003960$ holds (margin $8\times10^{-10}$). The pointwise check $\min(1-tT)=0.0171>0$
   also passes. The bound holds for every block length, not only in the limit, because
   $\ln2-h(p)$ dominates the remainder. The best $t$ on a grid gives only $3.9618\times10^{-5}$.
   This is below the separator attempt's floating-point $4.33\times10^{-5}$ and the
   quadratic proxy $4.29\times10^{-5}$.
4. **[proved]** (S1, S2) The two-state backward construction (4) is valid:
   - Each observed edge matrix is rank one, $A_x(0)=\frac14u_xu_x^{\mathsf T}$ with
     $u_x=(1+x\sqrt\rho,1-x\sqrt\rho)$. The product telescopes to
     $\frac12\prod(1+\rho x_ix_{i+1})/2=P_n(x)$ for every $n$.
   - The entries are nonnegative if and only if $d\le c$.
   - Emissions on hidden flips are fair, so given $(H,X)$ the flip-edge errors are i.i.d.
     $\mathrm{Bern}(d)$.

   The rest of the argument also checks out:
   - Converse (3): the change of measure is exact, and the joint atom bound (2) holds by the
     triple-reveal argument with two independent binomials. The converse needs $D\le c$
     nowhere, so it holds for every $D$ in a compact subset of $(0,1/2)$.
   - Achievability: the tilting step (5)–(6) uses Hoeffding with $|s|\le1$ for $t\le\tau n$.
     The shell bound (7) uses a binomial local lower bound with $N_H\ge pn/2$. The ball
     bound (8) and the lattice sums in (9) are fine.
   - The step $R\le\mathrm{SLB}+C(D-c)^2$ is also correct.
   - Inequality directions are correct throughout.
5. **[proved]** (S1 repair) The repair concerns citations only. The cited Kostina–Verdú
   Theorem 10 is the general random-coding bound. It needs no memorylessness, so its use is
   legitimate. But Kostina–Verdú do **not** prove an exact $+\frac12\log n+O(1)$ even for
   the memoryless binary source: their binary-memoryless Gaussian approximation (Thm. 23 in
   arXiv:1102.3944v3) has upper remainder $\frac12\log n+\log\log n+O(1)$. Their Thm. 12
   requires a stationary memoryless source. The exact memoryless third-order term is Tan,
   arXiv:2611.13573v1, Thm. 1. A manuscript must state that S1 is the Markov analogue of
   Tan's theorem, proved here from scratch. It must not present S1 as an application of
   Kostina–Verdú's dispersion theorems. The attempt's own text is essentially accurate on
   this point.
6. **[heuristic]** The Monte Carlo check (4) below fits $\frac12\ln n+O(1)$. It is
   consistency evidence, not proof.

## Details

### Independent verification code

All scripts are run from the repository root with Python 3, numpy and the standard library.

- [`code/referee_certificate_1_19.py`](code/referee_certificate_1_19.py) checks O3. It
  enumerates all $2^{20}$ words with numpy integers, which gives 815 exact $(T,F)$ groups.
  It computes rigorous lower bounds with `decimal` and a slack of $10^{-70}$ per group, and
  scans $t$ (best $t=93/2000$). Runtime is about 3 s.
- [`code/referee_support_change.py`](code/referee_support_change.py) checks O2 in four
  parts:
  - (A) It finds $d_n$ by bisection on $\min_y(B^{-1}P_n)(y)$, using a Kronecker inverse
    rather than the attempt's recurrence. This agrees with $n\theta+\phi=\pi$ to $10^{-8}$
    for $p\in\{0.1,0.25,0.4\}$ and $3\le n\le12$. The first negative masses are exactly the
    alternating pair, and the inverse is positive for $d\le c$.
  - (B) It confirms $\mu^2<\lambda$ and $\alpha\beta<\lambda$ on a 47-point grid in $p$
    near $c$, with $\max\mu^2/\lambda=0.888$.
  - (C) The relaxed value (4) matches a 20000-iteration EM minimization of
    $\mathrm{KL}(P_n\|B_nQ)$ wherever (4) is feasible. EM is never below it. The window is
    tiny: at $n=8$, $d_n+0.003$ is already infeasible ($x\approx1.5$). At $n=10$,
    $d_n+0.001$ is infeasible ($x=1$).
  - (D) A high-precision mismatch-count DP gives
    $n(\lambda_c/r_c^2)^nJ_n(d_n+x/n^3)$ over the limit equal to 1.526, 1.254, 1.124 and
    1.061 for $n=20,40,80,160$ (at $x=\frac14$, and similarly for other $x$). The ratio
    tends to one at rate $O(1/n)$. Here $K_{1/4}=1.97966\ldots$.
- [`code/referee_dispersion.py`](code/referee_dispersion.py) checks S1–S2 in four parts:
  - (1) Exact Fraction checks at $p=8/25$, where $\sqrt\rho=3/5$ and $c=1/17$ are rational.
    The construction is nonnegative, flip emissions are fair and the output equals $P_n$
    for all words with $n\le9$. The construction fails just above $c$.
  - (2) $n\max\Pr(F=f,K_y=j)$ stays bounded, at most 16, for $n\le400$.
  - (3) At $d=c$ the 1% quantile of $\sqrt n\Pr(K=\lfloor nc\rfloor\mid X)$ stays in
    $[0.58,1.14]$ for $n=50$–$800$.
  - (4) The Monte Carlo random-coding $\ln M$ minus
    $[nh(p)+\ln w_D(k)+\sqrt{nV}\Phi^{-1}(1-\epsilon)+\frac12\ln n]$ is
    $-1.02,-1.16,-1.36,-1.01,-1.14$ at $D=0.02$ for $n=50$–$800$. At $D=c$ it is
    $-0.92$ to $-0.41$, with Monte Carlo noise of about 0.3. This is heuristic.

### Minor defects (none affects correctness)

- Overlap §1: the cross-moment lemma needs a written proof that handles the junction
  factors. The phrase "the same limit uniformly with $S_n(d)$" in §3 deserves one line,
  using $n(d-c)=O(1/n)$.
- Overlap Claim 2 is about the finite-block $R_n$ only, in a window of width $O(n^{-3})$.
  It says nothing about $R$ at fixed $D>c$, and the attempt says so honestly.
- Dispersion: $\delta$ must also satisfy $c+\delta<p$ and the compactness requirement in
  (7). Both are stated. Uniformity in $\epsilon$ is not claimed and should not be.
- The attempts did not obtain Gray (1971) or Berger (1977). The 1970/1971 attribution of
  $R=h(p)-h(D)$ must be checked before any manuscript (see below).

## Literature (read via legitimate routes; exact versions)

- Krishnamachari, arXiv:2603.07435. I read v4 (19 Nov 2026) in full; v1–v3 are a different
  note.
  - Prop. 5 gives the threshold only as a recursion $H_{i+1}=\rho(1-zH_i)/(z-H_i)$, with no
    closed form. The closed form $n\theta+\phi=\pi$ is, however, implicit in formula (3) of
    the 2026-12-12 attempt.
  - Theorems 2–4 give the post-threshold laws for $K=2,3,4$ only.
  - Prop. 10 is the second-order converse for $D\le D_c$. Conjecture 1 concerns the
    operational dispersion (equal to the varentropy rate on $[0,D_c]$). The text says
    "Matching achievability remains open".
  - There is no third-order term and no bound on $R-\mathrm{SLB}$ above $D_c$.
- Tan, arXiv:2611.13573v1 (10 Nov 2026), Thm. 1: the exact $\frac12\log n+O(1)$ for
  finite-alphabet DMS. It covers memoryless sources only.
- Kostina–Verdú. I read arXiv:1102.3944v3; the Caltech author copy returned HTTP 403, and I
  did not see the IEEE version. Thm. 10 is the random-coding bound. Thm. 12 is the Gaussian
  approximation for stationary memoryless sources. Thm. 23 covers the binary memoryless
  source, with remainder between $O(1)$ and $\frac12\log n+\log\log n+O(1)$.
- Jalali–Weissman ISIT 2007 (Stanford PDF), eq. (7): $R=h(q)-h(D)$ below $D_c$, attributed to
  Gray's 1970 paper "Information rates of autoregressive processes". The paper has no
  analysis just above $D_c$.
- Searches for 2023–2026 work found nothing giving the $c\,e^{-C/\sqrt{D-D_c}}$ prefactor, a
  general-$n$ first-support-change law, or single-path lossy dispersion for the binary
  Markov source under Hamming distortion. Nearest:
  - Tian–Kostina arXiv:1804.09418 (Gauss–Markov dispersion);
  - Taşcı–Kostina arXiv:2602.09176 (non-identically distributed and Gaussian AR sources);
  - Kostina arXiv:1510.02190 (SLB-tight finite blocklength, memoryless);
  - Avram–Berger, "On critical distortion for Markov sources" (found, not read).
- **Not obtained:** Gray 1971 (no legitimate copy found), Berger 1977, and Berger's 1971
  book. The local `~/Downloads/Toby_Berger_Rate_Distortion_Theory_A_Mat.pdf` is a 4-page
  1974 book review, not the book.

## Triage (IEEE T-IT rubric)

**Dispersion bundle (S1–S2).**
- Correctness 4/5: verified by hand and numerically; capped because Lean is pending.
- Novelty 3/5: it settles the open achievability half of Krishnamachari's Conjecture 1 on
  $(0,D_c]$ and adds the exact third-order term. It is the first lossy third-order
  expansion for a source with memory under Hamming distortion that I could find. The
  method combines the Tan- and Kostina–Verdú-style random-coding bound with a new
  hidden-Markov backward representation.
- Significance 3/5: it covers only the region where $R$ is already known, and only a
  shrinking window above it.
- Exposition 3/5: dense but complete.

**Recommendation: Draft as Note.**

Theorems the Note may include:
1. **Theorem (third order).** For fixed $0<D\le D_c$:
   $\ln M^*=n[h(p)-h(D)]+\sqrt{nV}Q^{-1}(\epsilon)+\frac12\ln n+O(1)$, uniformly on
   $[d_0,D_c]$.
2. **Theorem (converse).** The SLB-centred lower bound $L_n(D)-O(1)$ holds uniformly on
   compact subsets of $(0,1/2)$.
3. **Theorem (window).** The upper bound $L_n(D)+O(1+n(D-D_c)^2)$ holds on
   $[d_0,D_c+\delta]$. A corollary gives the third-order expansion centred at $nR(D)$ for
   $D-D_c=O(n^{-1/2})$.
4. **Lemma (two-state backward representation).** This is the rank-one telescoping, with
   nonnegativity if and only if $d\le D_c$. It must carry a novelty caveat until Gray
   1970/1971 is read.
5. **Lemmas (atoms).** The joint atom bound and the posterior shell bound.
6. **Proposition.** $R(D)\le h(p)-h(D)+C(D-D_c)^2$.

Nothing from the overlap bundle should enter except, optionally, one Remark that cites the
known $\exp(-\Theta(1/\sqrt{D-D_c}))$ behaviour.

**Overlap bundle (O1–O3).**
- Correctness 4/5.
- Novelty 2/5: O1 improves only a polynomial prefactor of an unrefereed in-repo result. O2
  extends Krishnamachari's $K\le4$ laws, but only in an $O(n^{-3})$ window. O3 is a certified
  number below an existing floating-point estimate.
- Significance 2/5: nothing changes $R$ at fixed $D>D_c$.
- Exposition 3/5.

**Recommendation: Hold.** O1 could appear later as a proposition in a paper whose main
theorem is the logarithmic asymptotic of [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md),
after that attempt is refereed.

## Strongest case against the Note

The dispersion result lives on the distortion range where the first-order problem was
solved in 1970/71. It is "Tan's theorem for one Markov path", and a referee may call it
incremental. The two-state representation may already be implicit in Gray's work, which
neither the attempt nor I could read. The construction is specific to the binary symmetric
chain. The above-threshold statement is valid only in an $O(n^{-1/2})$ window, where
$R-\mathrm{SLB}$ is negligible anyway. None of this is a correctness objection. The Note is
justified only if the Gray/Berger priority check is done first.

## Dead ends

None of my own. I attempted no repair beyond the citation framing.
