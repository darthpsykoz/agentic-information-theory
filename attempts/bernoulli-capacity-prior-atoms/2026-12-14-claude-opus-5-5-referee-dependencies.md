---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a second, fresh-context referee report. The first referee
([2026-12-14-claude-opus-5-5-referee.md](2026-12-14-claude-opus-5-5-referee.md))
certified $\kappa$, $x_1$ and $\sigma_*(\{0\})$, and recommended HOLD until three
unrefereed dependencies were audited. I audited each of them line by line
and checked every finite identity with my own code.

**Verdict.** The whole dependency chain passes. Two steps need small repairs,
which are written out in full below. Neither changes any statement or number.

The coefficient $\kappa$ is the value of a well-posed variational problem. That
problem has a unique minimiser, and the first referee's enclosure certifies
exactly the quantity that appears in the theorem.

The asymptotic expansion
$$
C_n=\tfrac12\ln\frac{n\pi}{2e}+\frac{\kappa}{\sqrt n}+o(n^{-1/2})
\quad\text{(nats)}
$$
is proved in both directions. The bound $\limsup\le$ comes from an explicit
comparison measure, and $\liminf\ge$ comes from compactness and lower
semicontinuity. The error term carries no rate: all the convergence is
non-effective compactness.

Independent float64 numerics fully corroborate the chain:

- the exact identity $Z_n-e^{C_n}=\min F_n=F_n(\nu_n^*)$ holds to $10^{-11}$
  for $n\le300$;
- $(Z_n-e^{C_n})/2$ increases towards $B$;
- $np_{n,1}\to x_1$ and $e^{C_n}\pi_n^*(\{0\})\to w_0$;
- my own continuation reproduces every $k_n$ and $C_n$ of the 12-12 table
  for $n\le75$, to $1.5\cdot10^{-14}$.

**Recommendation.** Draft as a Note. Lean 4 formalisation is pending, and
the manuscript must say so.

## Dependency map

The finite-$n$ and Poisson-limit results certified by referee 1 use the
following, and nothing else that is unpublished:

| Used result | Where | Role |
|---|---|---|
| Divergence identity $D(W_p\Vert v_n/Z_n)=\ln Z_n-R_n(p)$, bound $0\le R_n\le p^n+(1-p)^n$ | [Dec 3 attack](2026-12-03-codex-attack-bernoulli-prior.md), Claim 1 | Defines $F_n$; gives $F_n(\nu_n)\le2$ |
| **Positivity** of the harmonic reference: $v_n=W_n\nu_n$ for a nonnegative measure $\nu_n=Z_n\pi_n^{\rm r}$ | Dec 3 Claim 1 (Lévy–Khintchine construction) | Essential for the upper bound $\limsup(Z_n-e^{C_n})\le2B$ |
| Claims 1–2: unique Poisson minimiser, vague limit, $Z_n-e^{C_n}\to2B$, the $\kappa$ formula | [Dec 5 scheduled](2026-12-05-codex-scheduled.md) | The expansion theorem |
| Claim 1: no atoms with $0<np<c_0$. Claim 2: bounds (1), complex-disk convergence of $H_n$, Poisson KKT ($G_*\ge0$, $=0$ on support, $a_0=1$) | [Dec 2 open-codes](2026-12-02-codex-open-codes.md) | Localisation of $x_1$, $w_0$; finite-$n$ transfer |
| Local mass bound $\mu_n([0,x])\le C(1+\sqrt x)$ and $e^{C_n}=O(\sqrt n)$ | Dec 2 open-codes cites the *arcsine-support* attempt, Part 2 | **Repaired below**: replaced by Dec 5 §1 and $C_n\le\ln Z_n$, so the arcsine-support attempt leaves the chain |
| $\{0,1\}\subseteq\operatorname{supp}\pi_n^*$ (so $a_{n,0}=1$); uniqueness and symmetry of $\pi_n^*$ | Zieder–Favano–Barletta–Dytso (ISIT 2024); Favano et al. arXiv:2607.02683v2, Prop. 10 | Published |

**Note on the brief.** The brief points to
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md) Claim 2 for the
complex-disk step. That claim is the equally weighted arcsine-grid
achievability result, and it is **not** used by the chain. The complex-disk
convergence is in [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md)
Claim 2, which is the file referee 1 cited, so I audited that one. I did not
audit 2026-12-02-codex-scheduled Claim 2. It is not needed.

Several other results are **not** used:

- Dec 3 Claims 2–3, apart from $C_n\le\ln Z_n$, which is immediate from Claim 1;
- the Dec 3 "wave" attempt;
- the Gemini $n^{2/3}$ lower bound;
- the Dec 6, Dec 8 and Dec 12 attempts.

## Per-claim verdicts

| # | Claim | Verdict |
|---|---|---|
| D3-1 | Dec 3 Claim 1: divergence identity, $R_n$ bound, positive reference prior | **PASS.** Identity rederived: size bias $\mathbb E h_S=np\,\mathbb E H_B$, plus $\mathbb E H_B=H_{n-1}+\ln p+\int_p^1(1-u)^{n-1}du/u$ via $u=p(1-t)$. Checked to $10^{-49}$ at irrational $p$. Lévy representation $xH_x=\int_0^\infty(e^{-xt}-1+xt)\,e^t(e^t-1)^{-2}dt$ rederived by parts (boundary terms vanish) and checked at non-integer $x$ to $10^{-50}$. A spectrally negative Lévy measure with $\int_1^\infty t\nu<\infty$ gives finite exponential moments of positive order. Hence $\mathbb EX^s=e^{K(s)-1}=e^{h_s}$, using $sH_s-1=sH_{s-1}$. The tilt by $(X_1+X_2)^n$ gives output $\propto\binom ns e^{h_s+h_{n-s}}$. The interior-density part of Claim 1 is not used. |
| D5-1 | Dec 5 Claim 1: $B$ attained by a unique $\sigma_*\in\mathcal M$, $0<B<1$, both endpoint images of $e^{C_n}\pi_n^*$ converge vaguely to $\sigma_*$ | **PASS** (minor omissions, see E1–E3). |
| D5-2 | Dec 5 Claim 2: $Z_n-e^{C_n}\to2B$ and the $\kappa$ formula | **PASS.** Both directions are present and correct (details below). The algebra for $Z_n=\sqrt{n\pi/(2e)}+2\sum_s e_s+O(n^{-1/2})$ was rechecked: $A_n=\sqrt{2\pi en}(1+O(1/n))$, $\sum u_su_{n-s}=1$, convolution estimates. Numerically, $\sqrt n\cdot$remainder $\to0.1268$ ($n\le10^5$). The coefficient algebra gives $\kappa=2(\sum e_s-B)/\sqrt{\pi/(2e)}$, matching referee 1. |
| D5-3 | Dec 5 Claim 3 (interior quadratic cost $\to0$) | **PASS as `[sketch]`.** It is not used by the chain. Its uniform ratio bound $a_{n,s}/v_{n,s}=O(1)$ is argued tersely. |
| O-1 | Open-codes Claim 1: $O(1+M)$ atoms in $[0,M/n]$; no atom with $0<np<c$ | **PASS-after-repair** (R1: dependency swap). Only the second statement is used. |
| O-2 | Open-codes Claim 2: bounds (1), locally uniform convergence of $H_n$ on complex disks, Poisson contact condition | **PASS-after-repair.** R1 is the dependency swap. R2 writes out the one-line convergence step in full: it is Tannery's theorem with the majorant already in the proof. The repair is presentational, not a gap. |
| T | Dec 13 / referee-1 finite-$n$ transfer ($np_{n,1}\to x_1$, scaled masses converge) | **PASS-after-repair** (R3 spells out the positivity margin and the portmanteau step). |
| K | "$\kappa$ is the value the enclosure certifies" | **PASS.** Weak duality (Dec 13 identity (1)) holds for *every* nonnegative measure, so the lower bound applies to $\inf_{\mathcal M}F$. The primal witness (14 atoms plus density $cx^{-1/2}$ on $[T,\infty)$) lies in $\mathcal M$: each unit $\sqrt x$-interval has density mass $2c$. Dec 5 and Dec 13 use the same $q_s=\beta u_s$, so the certified $B$ and $\sum(d_s-q_s)$ are those in the theorem. My float value $\sum e_s=0.5476103862$ lies inside referee 1's enclosure. |

### Audit of Dec 5, Claims 1–2 (the expansion theorem)

**1. Exact finite variational identity.** I rederived it. For $\nu=t\pi$,
$$
\sum_sH(tQ_\pi(s),v_s)+t\!\int\!R_n\,d\pi=Z_n+t(\ln t-1-I(\pi)),
$$
which uses
$\sum_sQ_\pi\ln(Q_\pi/v)=-\int R_nd\pi-I(\pi)$. Minimising over $t$ gives
$\min_{\nu\ge0}F_n=Z_n-e^{C_n}$, attained at $\nu_n^*=e^{C_n}\pi_n^*$. The
identity is checked to $10^{-49}$ in `referee2_identities.py` (C). At the
optimum, $F_n(\nu_n^*)-(Z_n-e^{C_n})$ is at most $10^{-11}$ in
`referee2_finite_n.py`. Since $W_n\nu_n=v_n$, the bound $R_n\le p^n+(1-p)^n$
gives $F_n(\nu_n)\le v_{n,0}+v_{n,n}=2$.

**2. Local mass bound.** The following steps check out:

- $\mathbb E(\sqrt S-\sqrt x)^2\le\operatorname{Var}S/x\le1$;
  numerically the maximum is $0.453$;
- the Fenchel inequality $a\le H(a,v)+(e-1)v$;
- the bound $v_{n,s}\le C(s+1)^{-1/2}$ for $s\le7n/8$.

Together they bound the mass of $\{j\le\sqrt{np}<j+1\}$ uniformly whenever
$np\le3n/4$, and the total mass $\le Z_n=O(\sqrt n)$ handles the rest.

**3. Kernel and penalty convergence.**

- $W_{n,x/n}(s)\to k_s(x)$ uniformly on compacts.
- The Chernoff tail is $\le e^{-x/8}$ for $x\ge2(s+1)$; checked on grids.
- $R_n^L(x/n)\to xE_1(x)$, with $R_n^L(x/n)\le e^{-x}$; checked.

**4. Injectivity of $K$.** The Laplace transform of $\eta$ is analytic on
$\Re z>0$, all its derivatives at $z=1$ vanish, so it is identically zero on
$\Re z>0$. Pushing forward under $e^{-x}$ gives a measure with vanishing
moments, so $\eta=0$. Correct.

**5. Cutoff lemma (§2).** I checked each ingredient:

- the kernel bound $k_s(x)\le C(s+1)^{-1/2}e^{-(\sqrt x-\sqrt s)^2}$, via
  $u^2-1-2\ln u\ge(u-1)^2$ (numerically $C=1$ suffices);
- $H(a,b)\le(a-b)^2/b$;
- the two-regime bound $\|\varepsilon_R\|_d^2=O(1/R)$, which splits at
  $s\lessgtr9R^2$ and uses $|\sqrt x-\sqrt s|\ge\sqrt s/3$ in the second
  regime;
- $\sigma_R=\chi_R\sigma+(1-\chi_R)\rho\ge0$.

Then $F(\sigma_R)\to F(\sigma)$, because the weighted $\ell^2$ norm
converges, which gives uniform tails, and the penalty converges dominatedly.
Correct.

**6. Upper bound $\limsup_n(Z_n-e^{C_n})\le2B$.** The comparison measure is
$$
\nu_{n,R}=\bigl(1-\chi_R(np)-\chi_R(n(1-p))\bigr)\nu_n+(\text{endpoint images of }\chi_R\sigma).
$$
It is nonnegative because the two cutoffs have disjoint supports once
$n>8R^2$. This step is exactly where **positivity of the reference** is
needed: without it, $\nu_{n,R}$ need not be admissible in
$\min_{\nu\ge0}F_n$.

The output error is bounded by $C\,g_R(s)=C(4R^2)^s/s!$ at each end, and
$1/v_{n,s}\le C\sqrt{\min(s,n-s)+1}$. These give a summable majorant
uniform in $n$, so $F_n(\nu_{n,R})\to2F(\sigma_R)$. Minimality, then
$R\to\infty$, then the infimum over $\sigma$ give the bound. Correct.

**7. Lower bound $\liminf\ge2B$.** Take a subsequence whose two endpoint
images converge. Drop all output terms except the first and last $S$
(they are nonnegative), pass to the limit, and let $S\to\infty$. This gives
$\ge F(\sigma_L)+F(\sigma_R^*)\ge2B$, with $\sigma_L,\sigma_R^*\in\mathcal M$.
Every subsequence has such a further subsequence, so the bound holds for the
full sequence. Correct.

This step settles the **interchange of limits**. Cost sitting at
intermediate scales $1\ll np\ll n$ is simply discarded in the lower bound,
and the upper bound shows it vanishes. That is a *consequence* of the
argument, not an assumption.

**8. Uniqueness and full convergence.** The limits satisfy
$F(\sigma_L)+F(\sigma_R^*)\le2B$ and each is $\ge B$, so both attain $B$.
$H(\cdot,d_s)$ is strictly convex and $K$ is injective, so the minimiser is
unique. Hence the whole sequence converges at both ends.

For $B<1$: $F(\rho)=\int r\,d\rho<\int e^{-x}d\rho=d_0=1$. For $B>0$: if
$B=0$ the minimiser would be $\rho$, but $\int r\,d\rho>0$. Correct.

**9. Coefficient.** $e^{C_n}=Z_n-2B+o(1)$, and taking logarithms gives
Claim 2. The error is
$o(1)/\sqrt n+O(n^{-1})$. The $o(1)$ comes from step 7 and has **no rate**.

Minor defects (none affects a statement):

- **E1.** Uniqueness needs $F<\infty$ at both minimisers and the midpoint to
  be in $\mathcal M$. Both are trivial, but neither is stated.
- **E2.** §1 asserts the cumulative bound "also beyond $x=n$". The endpoint
  image lives on $[0,n]$, so this is vacuous; harmless.
- **E3.** Claim 1 is stated as "both images converge to $\sigma_*$". The
  right image is the reflection; symmetry of $\pi_n^*$ (Zieder et al.) is not
  needed, but the text should say so.
- **E4.** All constants are non-effective. A manuscript must state the
  expansion as a limit theorem with no explicit $N$ or rate.

### Repairs

**R1. Removing the arcsine-support dependency from open-codes [proved].**
Open-codes takes $\mu_n([0,x])\le C(1+\sqrt x)$ and $e^{C_n}=O(\sqrt n)$ from
the unrefereed arcsine-support attempt. Both follow from audited material
instead:

- $C_n\le\ln Z_n$ follows from Dec 3 Claim 1, because
  $D(W_p\Vert v/Z)\le\ln Z_n$;
- $Z_n=O(\sqrt n)$ follows from the factorisation $v=A_nd_sd_{n-s}$;
- the cumulative bound is Dec 5 §1, step 2 above, applied to
  $\nu_n^*=e^{C_n}\pi_n^*$, since $F_n(\nu_n^*)\le2$.

The bounds (1) of open-codes then follow verbatim:

- $a_{n,s}\le C_1\sqrt{s+1}$, from the mass bound plus the Chernoff tail;
- $-\ln a_{n,s}\le C_2\sqrt{s+1}\ln(s+2)$, from KKT at $\theta=s/n$, using
  $\mathbb E[-\ln a_{n,Y}]\le H(Y)$, $H(Y)\le1+\ln(s+1)$, and a mode
  probability $\ge c/\sqrt{s+1}$ by Chebyshev.

**R2. Complex-disk convergence, written in full [proved].** Fix $R\ge1$ and
let $n\ge2R$. On $|z|\le R$, the $s$-th term of
$$
H_n(z)=(n-z)\log(1-z/n)+\sum_{s=0}^n\binom ns\Big(\frac zn\Big)^s\Big(1-\frac zn\Big)^{n-s}\Big[\log\frac{\binom ns}{n^s}-\log a_{n,s}\Big]
$$
is bounded by $M_s:=C_3(s+1)^2R^se^R/s!$, uniformly in $n$. This uses three
facts:

- $\binom ns/n^s\le1/s!$;
- $|1-z/n|^{n-s}\le e^R$;
- the bracket is $\le C_3(s+1)^2$, because
  $s^{-s}\le\binom ns/n^s\le1/s!$ together with R1.

The majorant is summable: $\sum_sM_s<\infty$.

For each fixed $s$:

- the coefficient converges to $e^{-z}z^s/s!$ uniformly on $|z|\le R$;
- $\log(\binom ns/n^s)\to-\log s!$;
- $\log a_{n,s}\to\log a_s$, by Dec 5 Claim 1 (full sequence). The limit
  $a_s>0$ by the uniform lower bound in R1.

The first term $(n-z)\log(1-z/n)\to-z$ uniformly. Tannery's theorem
(dominated convergence for series) therefore gives $H_n\to H$ uniformly on
$|z|\le R$. Cauchy's estimate on $|z|\le R-1$ then gives uniform convergence
of $H_n^{(j)}$ for every $j$.

Since $F_n(x)=x\ln x+H_n(x)$, it follows that $F_n\to F$ uniformly on
$[0,R-1]$ and in $C^2$ on $[\epsilon,R-1]$ for every $\epsilon>0$. I also
re-verified the identity
$$
-F(x)=G_*(x)=r(x)+\sum_sk_s(x)\ln(a_s/d_s)
$$
directly from $\mathbb E h_S=x(\ln x+\gamma+E_1(x))$ for Poisson $S$.

**R3. Finite-$n$ transfer [proved].** Let $I=(\alpha,\beta)$ be a certified
window. Two windows are available:

- Dec 13: $(2.35,2.57)$;
- referee 1: $(2.4285,2.4575)$, with the exclusion of positive support
  points up to $2.9$.

Let $c_0$ be the uniform constant of open-codes Claim 1, which excludes
atoms with $0<np<c_0$.

The certificates give three facts:

- $G_*>0$ on $[c_0,\alpha]$ by compactness. This combines positivity on
  $(0,1.9]$ with the facts that $G_*$ is decreasing and convex on
  $[1.9,\alpha]$ and $G_*(\alpha)>G_*(x_1)=0$.
- $G_*''>0$ on $\bar I$.
- $G_*>0$ on the certified exclusion range to the right of $I$.

By R2, $-F_n\to G_*$ in $C^2$ on $[c_0,2.9]$. So for all large $n$:

- $-F_n>0$ off $I$ in $(0,2.9]$, hence no atoms there;
- $-F_n$ is strictly convex on $I$ and $\ge0$ (KKT), hence has at most one
  zero there, which is also its only possible atom.

Existence follows from the portmanteau inequality for vague convergence on
an open set with compact closure:
$\liminf_n\mu_n(U)\ge\sigma_*(U)>0$ for every open $U\ni x_1$. The unique
zero converges to the unique zero $x_1$ of $G_*$ in $I$.

For the mass at zero, test against a continuous cutoff $\phi$ with $\phi=1$
on $[0,c_0/2]$ and $\phi=0$ beyond $c_0$. Then
$e^{C_n}\pi_n^*(\{0\})=\int\phi\,d\mu_n\to\int\phi\,d\sigma_*=\sigma_*(\{0\})$,
because $\sigma_*$ has no positive atoms below $\alpha$. The scaled mass of
$p_{n,1}$ converges in the same way.

Finally, $e^{C_n}\sim\sqrt{n\pi/(2e)}$ gives
$\sqrt n\,\pi_n^*(\{0\})\to w_0\sqrt{2e/\pi}$.

## Independent verification

Run all scripts with a Python that has `mpmath`, `numpy` and `scipy`. No
author script is reused.

- **`code/referee2_identities.py`** (mpmath, 50 digits, about 10 s) ends
  with `ALL CHECKS PASSED`. It checks:
  - (A) the Dec 3 divergence identity at irrational $p$, $n\le40$: error
    $1.6\cdot10^{-49}$, and $R_n\le p^n+(1-p)^n$;
  - (B) the Lévy integral equals $xH_x$ at non-integer $x$ ($10^{-50}$),
    $K(s)-1=h_s$, and the tilted output is proportional to $v_{n,s}$;
  - (C) the variational identity $F_n(t\pi)=Z_n+t(\ln t-1-I(\pi))$ for random
    priors ($4\cdot10^{-49}$);
  - (D) $\sum e_s\approx0.5476103862$, inside referee 1's enclosure, and
    $\sqrt n\,(Z_n-\sqrt{n\pi/2e}-2\sum e_s)=0.1337,\ 0.1288,\ 0.1273,\ 0.1269,\ 0.1268$
    at $n=10,10^2,\dots,10^5$, which is bounded;
  - (E) on grids: $\mathbb E(\sqrt S-\sqrt x)^2\le1$, the Chernoff tail
    $e^{-x/8}$, the Gaussian kernel bound (with $C=1$),
    $0<xE_1(x)<e^{-x}$, and $R_n^L(x/n)\le e^{-x}$.

  These are high-precision tests of identities proved above, not interval
  certificates.
- **`code/referee2_finite_n.py`** (float64, about 1 minute). This is my own
  KKT-Newton continuation solver; NOT a proof. Results:
  - For $n\le75$ it reproduces every $k_n$ of the 12-12 table, with zero
    mismatches, and every $C_n$ to $1.5\cdot10^{-14}$.
  - At $n=100,200,300$ the 12-12 prior files serve only as Newton starting
    points. Optimality is re-established by my own grid-and-root check of
    $\max_pD(W_p\Vert Q)$; the bracket is $\le9\cdot10^{-14}$.

  | $n$ | $k_n$ | $(Z_n-e^{C_n})/2$ | $F_n(\nu^*)-(Z_n-e^{C_n})$ | $np_{n,1}$ | $e^{C_n}\pi^*(\{0\})$ | $a_{n,0}$ | $a_{n,1}$ | $a_{n,2}$ |
  |---|---|---|---|---|---|---|---|---|
  | 20 | 7 | 0.05647050 | $6\cdot10^{-15}$ | 2.35701 | 0.950506 | 1 | 0.133710 | 0.176255 |
  | 50 | 11 | 0.05715131 | $3\cdot10^{-13}$ | 2.41158 | 0.948935 | 1 | 0.130945 | 0.168775 |
  | 100 | 17 | 0.05739776 | $8\cdot10^{-13}$ | 2.42697 | 0.948378 | 1 | 0.130042 | 0.166351 |
  | 200 | 27 | 0.05751742 | $2\cdot10^{-12}$ | 2.43472 | 0.948101 | 1 | 0.129597 | 0.165164 |
  | 300 | 34 | 0.05755684 | $1\cdot10^{-11}$ | 2.43730 | 0.948009 | 1 | 0.129450 | 0.164772 |
  | Poisson limit (referee-1 witness) | – | $B\in[0.0576350,0.0576351]$ | – | $x_1\approx2.44245$ | $w_0\approx0.947825$ | 1 | 0.129156 | 0.163993 |

  Every column moves monotonically towards its Poisson-limit value.
  Extrapolating $(Z_n-e^{C_n})/2$ over the table ($n\le341$) gives
  $0.05763$–$0.05765$, depending on the ansatz ($n^{-1/2}$ or $n^{-1/3}$
  powers). That agrees with the certified $B$ to about $2\cdot10^{-5}$. The
  scaled zero mass extrapolates to $0.94782$–$0.94783$, inside referee 1's
  $w_0$ enclosure.

  The numerics confirm the *structure* of Dec 5: the exact identity, the
  monotone approach to $2B$, and the endpoint profile. They cannot test the
  7th digit of $\kappa$, nor decide whether the next correction is
  $n^{-1}$ or $n^{-5/6}$.

## Primary-source log

- Favano, Baniasadi, Zieder, Barletta, Dytso, *The Binomial Channel: On
  Capacity, Optimal Inputs, and Beta-Binomial Approximation*,
  arXiv:2607.02683, **v2** (30 Jul 2026). I read the abstract page this
  session. It states only $C(n)=\frac12\log\frac{n\pi}{2e}+o(1)$, with no
  second-order term. Referee 1 read Thm 2–3 and Prop. 10–11 of the same
  version.
- Xie and Barron, "Minimax redundancy for the class of memoryless sources,"
  *IEEE Trans. Inf. Theory* 43(2), Mar. 1997, first page 646, from Barron's
  publications page. **Not read this session**: the author-site TLS
  certificate has expired and I did not bypass it. A secondary source
  restates its result as
  $\frac{k-1}2\log\frac n{2\pi e}+\log\frac{\Gamma(1/2)^k}{\Gamma(k/2)}+o(1)$
  for the expected minimax redundancy: Yagli, Altuğ, Verdú, *Minimax Rényi
  redundancy*, arXiv:1701.01103. For $k=2$ this is
  $\frac12\ln\frac{n\pi}{2e}+o(1)$ nats, matching the leading terms here.
- Web searches, three queries:
  - binomial-channel capacity second-order $n^{-1/2}$ / minimax expected
    redundancy Bernoulli;
  - Xie–Barron remainder;
  - expected redundancy $1/\sqrt n$ boundary Poisson.

  They returned:
  - Favano et al.;
  - Baniasadi et al. arXiv:2605.12472;
  - Zieder et al. arXiv:2401.12818;
  - Yagli–Altuğ–Verdú;
  - two-stage-code redundancy for finite lengths, arXiv:1110.5710 (a
    constant offset, not an $n^{-1/2}$ term);
  - Szpankowski's Purdue papers on minimax **regret**.

  None gives an $n^{-1/2}$ term for the **expected** minimax redundancy
  (capacity). Precise $\sqrt n$-order expansions are classical for the
  minimax **regret** (Shtarkov sum; Szpankowski, Drmota–Szpankowski), but
  regret is a different functional, and I did not re-read those papers.
  Abbott–Machta (J. Stat. Phys. 2019) discuss the Poisson scale
  heuristically but give no coefficient; I did not re-read them.
- Conclusion. To the best of these searches, the second-order coefficient
  $\kappa$ and its Poisson boundary-layer characterisation are **not in the
  literature**. Confidence is moderate, because Xie–Barron 1997/2000 were
  not re-read in this session. A drafter must read the published
  Xie–Barron 1997 (version of record) before claiming novelty.

## Sharpening

1. **[proved]** The arcsine-support attempt is no longer a dependency (R1).
   The full chain now rests on four pieces:
   - Dec 3 Claim 1;
   - Dec 5 Claims 1–2;
   - Dec 2 open-codes Claims 1–2, as repaired;
   - the published support and uniqueness facts of Zieder et al.
2. **[proved]** The finite-$n$ transfer holds for referee 1's narrower window
   (R3). So $\lim np_{n,1}=x_1\in(2.4285,2.4575)$ and
   $\lim\sqrt n\,\pi_n^*(\{0\})\in[1.24638,1.24719]$ unconditionally, modulo
   the audited chain.
3. **[heuristic]** $Z_n-\sqrt{n\pi/(2e)}-2\sum e_s=0.1268\,n^{-1/2}+o(n^{-1/2})$
   numerically. The deficit $2B-(Z_n-e^{C_n})$ is about $1.6\cdot10^{-4}$ at
   $n=300$ and decreasing. A rate for $F_n(\nu_n^*)\to2B$ would upgrade the
   expansion to $\kappa n^{-1/2}+O(n^{-1/2-\epsilon})$. That needs a
   quantitative version of the compactness steps 6–7, which nobody has
   attempted.

## Scores (IEEE T-IT axes) for the package

The package is the expansion theorem, the certified $B$/$\kappa$/$x_1$/$w_0$
enclosures, and the finite-$n$ corollaries.

- **Correctness 4/5.** Every dependency was audited, and the repairs are
  written out. The cap is 4 because Lean is pending.
- **Novelty 4/5.** This is the first second-order term beyond Xie–Barron
  (1997) for the minimax expected redundancy of binary memoryless sources.
  It comes with a new mechanism: an exact finite variational identity
  against a positive digamma/harmonic reference, whose limit is a pair of
  Poisson boundary-layer problems. The digamma weights themselves are
  Cheraghchi's. The novelty check is moderate-confidence (see the log).
- **Significance 3/5.** The second-order term of a canonical quantity is
  identified and evaluated to nine digits, and the first atom and endpoint
  mass of the optimal prior are pinned down. Against that, $\kappa$ is only
  implicit, defined by an infinite-dimensional variational problem and
  evaluated numerically; there is no rate; the $k$-ary case is not done; and
  the headline open question $k_n\asymp n^{2/3}$ is untouched.
- **Exposition 3/5** (prospective). The attempt files are dense and
  interdependent. A manuscript must present one self-contained proof, with
  the routine estimates in appendices.

The Note bar (Novelty $\ge3$ and Significance $\ge3$) is **cleared**. The Full
Paper bar is not, since Significance is 3.

## Strongest case for rejection

The result is one more term in a 30-year-old expansion, with an error that
is only $o(n^{-1/2})$ and non-effective. Its coefficient has no closed form:
it is defined by an infinite-dimensional convex program and known only
numerically. Agreement with the finite-$n$ optimum has been checked to about
$10^{-5}$.

The proof is a compactness argument whose key ingredient, the positive
harmonic reference, adapts Cheraghchi's digamma construction from Poisson and
deletion channels. The structural results on the optimal prior ($x_1$, $w_0$)
are of niche interest.

Nothing is said about the support size $k_n$, which is the question that
makes this prior interesting. A referee could also object that the novelty
search did not include a fresh read of Xie–Barron 1997/2000 or the
regret-expansion literature.

## Recommendation

**Draft as Note** (target: a short *Trans. IT*-style correspondence), with
Lean 4 formalisation stated as pending. The manuscript may include exactly
the following:

1. **Lemma (positive harmonic reference)**, from Dec 3 Claim 1: the
   divergence identity, $0\le R_n\le p^n+(1-p)^n$, and the Lévy–Khintchine
   positivity. Omit the interior-density estimate.
2. **Proposition (exact variational identity)**: $\min_{\nu\ge0}F_n=Z_n-e^{C_n}$,
   attained at $e^{C_n}\pi_n^*$.
3. **Theorem (Poisson boundary layer)**, Dec 5 Claim 1: $B=\min_{\mathcal M}F$
   is attained uniquely, $0<B<1$, and the endpoint-scaled
   $e^{C_n}\pi_n^*$ converges vaguely to $\sigma_*$ at both ends.
4. **Theorem (second-order capacity / minimax redundancy)**, Dec 5 Claim 2:
   $C_n=\frac12\ln\frac{n\pi}{2e}+\kappa n^{-1/2}+o(n^{-1/2})$, with
   $\kappa=2(\sum_s(d_s-\beta u_s)-B)/\sqrt{\pi/(2e)}$.
5. **Proposition (Poisson KKT)**, open-codes Claim 2 with R1–R2:
   $G_*\ge0$, equality on the support, $a_0=1$, discrete unbounded support.
   Also the endpoint exclusion lemma (open-codes Claim 1, second part).
6. **Numerically proved enclosures**, from referee 1's interval script and
   witness:
   - $B\in[0.057634956762,0.057635058970]$;
   - $\kappa\in[1.289114545,1.289114818]$ nats;
   - $x_1\in(2.4285,2.4575)$ with no other positive support point in
     $(0,2.9]$;
   - $w_0\in[0.947470,0.948078]$.
7. **Corollaries (finite-$n$)**, via R3: $np_{n,1}\to x_1$,
   $\sqrt n\,\pi_n^*(\{0\})\to w_0\sqrt{2e/\pi}$, and the scaled first-atom
   mass converges.
8. Optional remark: the interior cost vanishes (Dec 5 Claim 3), labelled as
   a sketch.

Do **not** include any of the following:

- any $k_n$ growth claim (the Gemini $n^{2/3}$ lower bound is unrefereed and
  out of scope);
- the strong duality $B_m\uparrow B$;
- the Dec 13 looser brackets;
- any explicit rate or $N$.

The drafter must read the published Xie–Barron 1997 before submission.

## Dead ends

- **An independent continuation solver past $n=75$.** It works robustly to
  $n=75$. At larger $n$, the support changes (centre splitting
  simultaneously with interior rearrangement) defeated my add-or-delete
  candidate search within the time budget.

  I therefore verified $n=100,200,300$ by Newton from the 12-12 atoms plus
  my own KKT check. I used the table values for $n>75$ only after these
  spot checks, and only for extrapolation, which is not proof.
