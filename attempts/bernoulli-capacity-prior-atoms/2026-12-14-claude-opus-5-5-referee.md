---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This is an independent adversarial referee report on
[2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) (the
"Dec 13 attempt"). I wrote my own interval-arithmetic verifier and did not
reuse the authors' script. All three numerical claims hold with the authors'
own witnesses, and each enclosure step is a proof rather than a numerical
optimum. The proofs are conditional on two earlier unrefereed attempts.

I also built a new primal–dual witness pair and certified much narrower
enclosures:

- $B\in[0.057634956762,\,0.057635058970]$;
- $\kappa\in[1.289114545,\,1.289114818]$ nats, which is $[1.85979916,\,1.85979956]$ bits;
- $x_1\in(2.4285,\,2.4575)$;
- $\sigma_*(\{0\})\in[0.947470,\,0.948078]$.

Compared with the Dec 13 attempt, the $\kappa$ interval is 88 times narrower,
the $x_1$ interval 7.6 times narrower, and the zero-mass interval 11.5 times
narrower.

**What $\kappa$ is.** Let $C_n$ be the capacity in nats of the $n$-trial
binomial channel. Equivalently, $C_n$ is the minimax expected (KL)
redundancy for $n$ i.i.d. Bernoulli samples. In the large-sample limit
$n\to\infty$,
$$
C_n=\tfrac12\ln\frac{n\pi}{2e}+\frac{\kappa}{\sqrt n}+o(n^{-1/2}),\qquad
\kappa=\frac{2\bigl(\sum_{s\ge0}(d_s-q_s)-B\bigr)}{\sqrt{\pi/(2e)}} .
$$
This is the second-order term beyond the Xie–Barron constant. It comes
entirely from the two Poisson-scale boundary layers $x=n\theta$ and
$x=n(1-\theta)$; $B$ is the value of the Poisson endpoint variational problem.
The expansion is Claim 2 of [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md),
which is unrefereed. The Dec 13 attempt only evaluates the constant.

## Per-claim verdicts

| # | Claim (Dec 13) | Verdict |
|---|---|---|
| 1 | Finite-coordinate dual $B_m$ is attained and increases to $B$ | **PASS (as a sketch).** The enclosures need only weak duality, identity (1), which I checked line by line. The strong-duality/limit argument is correct in outline. The closed cone contains "mass at infinity" directions $e_m$, but these are approximated by measures with atoms at large $x$ and vanishing penalty, so the argument survives. It is terse and should be labelled `[sketch]`. |
| 2 | $0.0576328<B<0.0576367$ and $1.289103<\kappa<1.289127$ | **PASS.** My independent recomputation with the authors' witnesses gives $B\in[0.0576328322,\,0.0576365715]$ and $\kappa\in[1.289110566,\,1.289120407]$. Both lie inside the claimed brackets. My $\kappa$ interval is narrower only because I bound the tails of $\sum(d_s-q_s)$ and of the primal output to $s=8000$ instead of $256$. |
| 3 | $\sigma_*$ has exactly the atoms $0$ and $x_1\in(2.35,2.57)$ in $[0,2.57]$; $\sigma_*(\{0\})\in(0.944,0.951)$; finite-$n$ convergence of $np_{n,1}$ and of the scaled masses | **PASS for the Poisson-limit statements** with the authors' witness. My checks gave: positivity of $G_*$ on $(0,1.9]$ (760 cells); convexity on $[1.9,2.57]$ (670 cells); $G_*'(2.35)<0<G_*'(2.57)$; atom existence, with $k_1$-mass outside the interval at most $0.0342<a_1$; and $w_0\in[0.94461,0.95024]$. **PASS-conditional** for the finite-$n$ transfer, because it uses the complex-disk convergence of $H_n$ from [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md). That convergence is stated there with a one-line justification, and I did not re-audit it. |

Defects (none changes a number):

- **D1. Conditionality is not flagged.** Every claim is tagged `[proved]`, but
  each one rests on three unrefereed results:
  - the uniqueness and vague-limit theorem and the $\kappa$ formula from the
    Dec 5 attempt;
  - the Poisson KKT condition ($G_*\ge0$, equality on the support, $a_0=1$)
    from the Dec 2 open-codes attempt;
  - the harmonic reference from the Dec 3 attempt.

  The honest label is "proved conditional on Dec 2/Dec 5 Claims 1–2; numerics
  computer-assisted".
- **D2.** The derivative test in §3 is the real localisation mechanism. With
  a gap $\delta$, $x_1$ is pinned to width $\asymp\sqrt\delta/G_*''(x_1)$, and
  $G_*''(x_1)\approx0.0167$ is small. The sublevel set $\{G_f\le E\}$ is much
  wider than $(2.35,2.57)$. The text does not say this, so a reader may wrongly
  expect quadratic accuracy.
- **D3.** The two zero-mass bounds $1-a_1/x_{\min}$ and $1-a_1^2/(2a_2)$
  cannot be narrower than about $[0.9471,\,0.9491]$ even with exact outputs,
  because the second atom at $7.25$ is ignored. The Hermite certificate below
  removes this limit.
- **D4 (cosmetic).** The novelty section cites Favano et al. only as "author
  preprint v2". It should state what that paper does say: Prop. 11 (at most one
  atom in $(0,1/n]$) and $C(n)=\tfrac12\log\frac{n\pi}{2e}+o(1)$ with explicit
  $r_{LB},r_{UB}$. Neither the first-atom scale $x_1/n$ nor the endpoint-mass
  asymptotics appears there.

## Independent verification

**Code.** All of it lives in `code/`:

- `referee_poisson_certify.py` (mpmath `iv`, 60 digits, exact rational inputs);
- `referee_witness_search.py` (float64 search for the new witnesses, not a
  proof);
- `referee_witness_m68_K14.json` (the certified witness data);
- `referee_kappa_finite_n.py` (float64 cross-check).

Run `python3 referee_poisson_certify.py all`. It takes about 50 s and ends
with `ALL CHECKS PASSED`.

Method, independent of the authors' Laguerre/Bernstein scheme.

1. **[proved] Euler's constant** is enclosed from $H_{1000}$ and the
   enveloping digamma series (DLMF §5.11(ii)), then cross-checked against
   `iv.euler`. The values $d_s$ and $q_s$ for $s\le8000$ are computed by
   interval recurrences.
2. **[proved] $E_1$.** For $x\le30$ I use the convergent series with an
   alternating-tail bound. For $x>30$ I use
   $e^xE_1(x)=\int_0^\infty e^{-t}(x+t)^{-1}dt$, which lies between
   consecutive partial sums of $\sum(-1)^kk!/x^{k+1}$ (elementary remainder).
3. **[proved, computer-assisted] Dual feasibility** $G_f=r+\sum_{s\le m}f_sk_s\ge0$
   on $[0,\infty)$ is checked in three ranges:
   - On $(0,0.6]$, cells for $G_f/k_1$, using that $e^xE_1(x)$ is decreasing.
   - On $[0.6,X_{\rm big}]$, second-order Taylor cells with an interval bound
     on $G_f''$. Around each touching point there is an explicit convex cell:
     $G(c)-G'(c)^2/(2\min G'')>0$.
   - For $x\ge X_{\rm big}$, I use $e^xE_1(x)\ge1/(x+1)$ (Jensen) and
     nonnegative Taylor coefficients of $(x+1)P(x)+x$ at $X_{\rm big}$.

   Authors' $f$ ($m=36$, $X_{\rm big}=70$): 601 cells. My $f$ ($m=68$, nine
   touching points up to $x=77$, $X_{\rm big}=120$): 1927 cells.
4. **[proved] Primal tail.** For $s>S=8000$ I use $H(a,d)\le(a-d)^2/d$ and
   $|d_s-q_s|\le c_s\bigl(\tfrac1{24s}+\tfrac1{85s^3}\bigr)$. The latter comes
   from the Stirling and harmonic enveloping remainders quoted in the Dec 13
   attempt, which I re-derived. For $\sum_{s>S}(d_s-q_s)$ the leading
   $-\tfrac{c}{24}\sum s^{-3/2}$ is enclosed by the trapezoid and midpoint
   bounds for a convex summand, plus explicit $O(s^{-5/2})$ and $O(s^{-7/2})$
   errors. The constant $K=0.0063$ is checked in the code. Result:
   $\sum_{s\ge0}(d_s-q_s)\in[0.5476103848,\,0.5476103864]$.
5. **[proved, conditional as in D1] First atom.** $G_*-G_f=\sum_{s\le m}u_sk_s+\sum_{s>m}g_sk_s$.
   - Identity (1) gives $\sum H(a_s,b_s)\le\delta$, hence
     $\sum_{s\le m}b_su_s^2\le2e^{u_0}\delta$.
   - For $s>m$ I use $|g_s|\le2s^2$ (from $a_s\le B+(e-1)d_s$ and
     $a_s\ge\tfrac1{25}20^{1-s}/s!$) and $|k_s^{(j)}(x)|\le4X^s/(s-2)!$.
   - The KKT function then gets error bounds $E_j(x)$ for $j=0,1,2$.
   - I check: $G_f-E_0>0$ on $(0,1.9]$; $G_f''-E_2>0$ on the convex
     window; sign changes of $G_f'\pm E_1$ at the endpoints; and existence via
     $G_f\ge\varepsilon k_1$ off a small window, with $k_1\le(5!/X^4)k_5$
     beyond $X=5$.

**Finite-$n$ corroboration (float64, NOT a proof).** I took
$y_n=\sqrt n\,(C_n-\tfrac12\ln\frac{n\pi}{2e})$ from the unrefereed $n\le341$
table.

- The free fit in powers of $n^{-1/2}$ gives $\kappa\approx1.28909$, $1.28910$
  and $1.289106$ for fit windows starting at $n=50$, $100$ and $150$. The
  estimate drifts towards the certified value $1.2891147$.
- With $\kappa$ fixed at the certified value, the rms rises from $1.9\cdot10^{-9}$
  to $1.2\cdot10^{-8}$.
- The extrapolated $e^{C_n}w_{0,n}$ is $0.947825$.

So the finite-$n$ data confirm $\kappa$ to about $10^{-5}$, and $w_0$, but
cannot test the 7th digit. Correction terms such as $n^{-2/3}$ are not
excluded.

## Sharpening

The authors' gap $\delta\approx3.7\cdot10^{-6}$ came from two sources:

- **The dual.** Their $f$ is a rounded, suboptimal $m=36$ dual. The exact
  $m=36$ optimum is $B_{36}=0.05763404$, already $1.2\cdot10^{-6}$ above
  their value.
- **The primal.** Seven atoms and a tail at $T=36$.

I replaced both.

- **Dual.** The exact optimum of the $m=68$ truncated problem, found by
  active-set Newton with continuation $m=44\to68$. The truncated optimum has
  an "escaping" atom near $x=77$. The $s=1..68$ entries are shifted up by
  $\eta=10^{-11}$ to create strict slack.
- **Primal.** Fourteen atoms up to $141$ and the density $c\,x^{-1/2}$ beyond
  $T=144.96$, with $T$ optimised.

Certified results, all `[proved]` but computer-assisted and conditional as in D1:

1. **[proved]** $0.057634956762\le B\le0.057635058970$, a width of
   $1.0\cdot10^{-7}$. The $\delta$ used in the localisation steps (item 3) is
   $\le1.0221\cdot10^{-7}$.
2. **[proved]** $1.289114545\le\kappa\le1.289114818$.
3. **[proved]** $x_1\in(2.4285,\,2.4575)$, and $\sigma_*$ has no other
   positive support point in $(0,2.9]$. Hence $np_{n,1}\to x_1$ by the Dec 13
   transfer argument.
4. **[proved] Zero mass via Hermite certificates.** Take
   $p_{\rm lo}=1-\frac{(x-x_c)^2(x-x_{2c})^2}{(x_cx_{2c})^2}$. It satisfies
   $p_{\rm lo}\le1$ and $p_{\rm lo}(0)=0$, so $L=\int_{x>0}e^{-x}d\sigma_*\ge\int p_{\rm lo}e^{-x}d\sigma_*$
   with no localisation at all. Next take
   $p_{\rm up}=1+\frac{(x-x_c)^2(x-x_{2c})^2(x-\zeta)}{\zeta(x_cx_{2c})^2}$,
   which satisfies $p_{\rm up}\ge1$ on $[\zeta,\infty)$. The bound
   $L\le\int p_{\rm up}e^{-x}d\sigma_*+\varepsilon\,a_1/\alpha$ then follows
   from the support exclusion on $(0,\zeta)\setminus(\alpha,\beta)$ with
   $\zeta=5.6$, and $\varepsilon\le9.6\cdot10^{-6}$. The linear functionals
   $\sum\mu_sa_s$ are bounded by Cauchy–Schwarz against
   $\sum b_su_s^2\le2e^{u_0}\delta$. Result: $w_0=\sigma_*(\{0\})\in[0.947470,\,0.948078]$.

   Equivalently, $\sqrt n\,\pi_n^*(\{0\})\to w_0\sqrt{2e/\pi}\in[1.24638,\,1.24719]$.
5. **[heuristic] Limits of the method.** Localisation is limited by
   $\sqrt\delta$, through output errors $\approx\sqrt{2\delta b_s}$. Between
   the 2nd and 3rd atoms, $G_*$ rises only to about $2.8\cdot10^{-4}$, below
   the error $E_0\approx4.9\cdot10^{-4}$. The second atom therefore cannot be
   isolated at $\delta=10^{-7}$; my first attempt at a two-atom elimination
   failed for exactly this reason.

   Further gains need $\delta\lesssim10^{-9}$. Two obstacles stand in the way:
   - My primal plateaus near $0.05763505$. The junction cost of the density
     tail does not vanish as $T$ grows, so a smoothed tail would be needed.
   - Truncated duals with $m>68$ are numerically delicate. They have
     mass-at-infinity directions and need $f_m\ge0$; at $m=48$, $60$ and $64$
     the solver returned infeasible or unconverged points.

## Primal-source log

- Favano, Baniasadi, Zieder, Barletta, Dytso, *The Binomial Channel: On
  Capacity, Optimal Inputs, and Beta-Binomial Approximation*, arXiv:2607.02683
  v2 (30 Jul 2026), HTML. I read the abstract and the first 100k characters.
  - Prop. 10: $\{0,1\}\subseteq$ support.
  - Prop. 11: at most one atom in $(0,1/n]$.
  - Cor. 3: $P_{Y^\star}(0)=e^{-C(n)}$.
  - Thm 2 and 3: $C(n)=\tfrac12\log\frac{n\pi}{2e}+o(1)$ with $r_{LB}=O(n^{-1/2})$
    and $r_{UB}=O(n^{-1/4})+O(1/\log n)$.
  - No second-order constant, no $x_1/n$ law, no endpoint-mass asymptotics.
- Web search (one query on binomial-channel second-order terms and endpoint
  masses) found nothing beyond the above, Zieder et al. ISIT 2024, and
  Baniasadi et al. arXiv:2605.12472.
- Not re-read in this session, so no claims rest on them: Xie–Barron 1997/2000
  (the author copy's TLS certificate had expired), Wu–Verdú, Guo–Shamai–Verdú,
  Smith 1971, Shamai 1990, Lapidoth–Moser, Cao–Hranilovic–Chen, and Dytso et
  al. on mass-point counts. My understanding, unchecked here, is that none of
  them treats the Bernoulli $n^{-1/2}$ term.
- DLMF §5.11(ii) and §6.6, for the enveloping remainders and the $E_1$ series.

## Scores (IEEE T-IT axes, for the Dec 13 content together with this sharpening)

- **Correctness 4/5.** Every enclosure re-certified independently. Capped
  because of the D1 dependencies and because Lean is absent.
- **Novelty 3/5.** A certified value of the $n^{-1/2}$ capacity coefficient
  and of the first-atom location and endpoint mass seems new; I found it
  neither in Favano et al. nor in the attempt log. The structural theorem it
  evaluates belongs to the Dec 5 attempt, not this one.
- **Significance 2/5 standalone, 3/5 if packaged with the Dec 5 theorem.** A
  numerical constant on its own is a modest contribution. Combined with the
  Poisson boundary-layer theorem, it gives a concrete second-order minimax
  redundancy term for Bernoulli sources.
- **Exposition 3/5.** The text is dense, depends on the internal attempt
  chain, and leaves out the $\sqrt\delta$ limitation (D2).

## Strongest case for rejection

The attempt adds no theorem. It evaluates constants of a variational problem
whose existence, uniqueness and link to $C_n$ were established in an
unrefereed attempt.

The finite-$n$ statements rest on an analytic-convergence step that is
justified in one line. The $x_1$ and $w_0$ enclosures are of narrow interest.
The capacity coefficient is the only quantity with clear information-theoretic
meaning, and the finite-$n$ numerics confirm it to only about $10^{-5}$.

Finally, the problem this catalog entry asks about, $k_n\asymp n^{2/3}$, is
untouched.

## Recommendation

**Hold. Do not draft a paper from the Dec 13 attempt alone**, since its
Significance is 2.

A **Note** becomes reasonable after a fresh, independent audit of
Dec 5 Claims 1–2 (the Poisson limit, uniqueness and the $\kappa$ formula) and
Dec 2 Claim 2 (the Poisson KKT condition and $a_0=1$). If that audit passes,
the Note may include:

1. the Dec 5 theorem: the Poisson endpoint limit and
   $C_n=\tfrac12\ln\frac{n\pi}{2e}+\kappa n^{-1/2}+o(n^{-1/2})$;
2. the certified enclosures $B\in[0.057634956762,0.057635058970]$ and
   $\kappa\in[1.289114545,1.289114818]$, using the referee witness and script;
3. the Poisson-limit first atom $x_1\in(2.4285,2.4575)$ and
   $w_0\in[0.947470,0.948078]$;
4. the finite-$n$ corollaries $np_{n,1}\to x_1$ and
   $\sqrt n\,\pi_n^*(\{0\})\to w_0\sqrt{2e/\pi}$, only if the Dec 2
   complex-disk convergence is audited.

Leave out the strong-duality statement $B_m\uparrow B$ (only weak duality is
needed) and the authors' looser numerical brackets.

## Dead ends

- **Two-atom elimination for $w_0$.** This needed the second atom localised.
  It failed because $G_f-E_0<0$ throughout $[2.5,13]$ apart from small
  windows, so $G_*$ is too shallow between atoms 2 and 3 at
  $\delta=10^{-7}$. I replaced it with the one-sided Hermite certificates.
- **A mass-at-infinity variable in the truncated solver.** This variable
  enforces $f_m\ge0$ directly. Its Newton iterations diverged for $m\ge52$,
  so I used continuation instead and accepted the dual only when $g_m>0$ and
  the solution had converged.
