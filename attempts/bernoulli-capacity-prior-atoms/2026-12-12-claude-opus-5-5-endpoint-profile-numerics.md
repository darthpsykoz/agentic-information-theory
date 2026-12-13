---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I extended the exact-optimizer numerics from $n\le75$
([12-01](2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md))
to $n\le341$. The $n\le75$ values agree with 12-01, and the
$n=100,200,300$ solutions were re-polished to 40 digits.

The atom count alone cannot separate $n^{2/3}$ from $\sqrt n\ln n$
over this range. The structure of the optimizer is much more
informative.

- **Universal endpoint profile.** In the scaled angle
  $\tau=2\sqrt n\arcsin\sqrt\theta$, the atom positions converge as
  $n\to\infty$.
- **Spacing law.** The local atom spacing follows
  $h(\tau)\approx3.7\,\tau^{-1/3}$ all the way to the centre.
- **Depth law.** The depth $d$ of the KKT function between neighbouring
  atoms follows the Gaussian-comb law $d\approx4e^{-4\pi^2/h^2}$.

Integrating the spacing law predicts $k_n\approx0.73\,n^{2/3}$. A direct
fit of the counts gives $0.738\,n^{2/3}+1.4$.

Heuristically, then, the $n^{2/3}$ conjecture is equivalent to an
$x^{2/3}$ growth law for the atoms of the Poisson-scale limit measure of
[12-05 codex](2026-12-05-codex-scheduled.md). Nothing here is a proof.

## Approach

12-01's full-size Newton continuation stalled at $n=76$. I rebuilt the
solver with three changes:

1. **Symmetric parametrization.** By uniqueness and symmetry (Zieder et
   al. 2024), the atoms are $0,x_1<\dots<x_m<\tfrac12,[\tfrac12]$ plus
   their mirrors. The solver uses an analytic Jacobian, least-squares
   Newton steps, and a staged monotone/non-monotone line search.
2. **Active set.** For each gap, the solver searches for a local maximum
   of $f(\theta)=D(\mathrm{Bin}(n,\theta)\|Q)$. It handles three moves:
   birth of a centre atom, splitting of the centre atom, and generic
   insertion.
3. **A continuous homotopy in $n$.** When Newton fails at $n$, the
   solver follows the capacity problem of the channel that reveals
   $\mathrm{Bin}(n-1,\theta)$ with probability $1-\lambda$ and
   $\mathrm{Bin}(n,\theta)$ with probability $\lambda$, which branch
   included. As $\lambda$ goes from 0 to 1 this is a genuine DMC family
   interpolating between consecutive $n$. It was needed 27 times up to
   $n=341$.

I then measured, for every gap between consecutive atoms, its scaled
width and its depth $\max_{\rm gap}(V-f)$. This is the quantity that the
flatness results of [12-05 gemini](2026-12-05-gemini-4-neon-n-two-thirds-lower-bound.md)
and [12-06](2026-12-06-codex-scheduled.md) bound by
$e^{-cn^{1/3}}$ in the bulk.

## Claims

Nats throughout. $V$ denotes the mutual information of the computed
prior.

1. **[numerical evidence, float64, not certified]** For every
   $2\le n\le341$ the solver returns a symmetric prior with:
   - a Newton residual of at most $2\times10^{-12}$ (typically
     $10^{-13}$);
   - positive weights;
   - no sampled KKT excess above $10^{-12}$.

   The atom count rises by exactly 1 at each transition. The first $n$
   with $k$ atoms is:

   2:1, 3:2, 4:5, 5:9, 6:14, 7:19, 8:24, 9:30, 10:37, 11:44, 12:51, 13:59,
   14:67, 15:75, 16:84, 17:93, 18:102, 19:112, 20:122, 21:132, 22:142,
   23:153, 24:164, 25:175, 26:187, 27:199, 28:211, 29:223, 30:235, 31:248,
   32:261, 33:274, 34:287, 35:301, 36:314, 37:328.

   Up to $n=75$ these agree exactly with the 12-01 table, and $C_n$
   agrees to $5\times10^{-13}$ bits. For $n\ge250$, a transition point
   may be off by one where the emerging local maximum was within
   $\sim10^{-12}$ of $V$ (rows 261, 262, 301, 315, 316, 328 in the CSV).
2. **[numerical evidence, 40-digit polish]** For $n=100,200,300$ the
   float solutions are KKT points to 40 digits (residual
   $<10^{-33}$). For $n=300$:
   - $k=34$ and $V=2.650002906617786590488\ldots$ nats;
   - the minimum weight is 0.0221;
   - every sampled non-atom point has $f<V$;
   - the per-gap depths run from $0.171$ at the endpoint down to
     $1.3\times10^{-11}$ at the centre, far above the residual.

   So the float64 atom counts at these $n$ are not rounding artefacts.
   This is not a certificate: the scan uses 24 points per gap.
3. **[numerical evidence]** Fits over $50\le n\le341$:
   - $k\approx0.738\,n^{2/3}+1.43$, with rms 0.289;
   - a free power gives $\gamma=0.663\pm0.010$.

   However, $0.325\sqrt n\ln n+2.35$ fits equally well (rms 0.291). The
   rms of an integer staircase is at least about $1/\sqrt{12}\approx0.289$,
   so the counts alone do not discriminate between these two shapes.
   They do disfavour $\sqrt n$, $\sqrt{n\ln n}$, $n^{2/3}/\ln n$ and
   $n^{3/4}$.
4. **[numerical evidence] Universal endpoint profile.** Put
   $\tau=\sqrt n\,t$ with $t=2\arcsin\sqrt\theta$. The scaled positions
   $\tau_j$ of the first atoms are almost independent of $n$. For
   example, $\tau_4=9.2331,\,9.2121,\,9.2044$ at $n=100,200,300$. The
   gap depths $d_j$ are likewise stable:
   $0.172,\,3.4\times10^{-3},\,2.9\times10^{-4},\,4.1\times10^{-5},\dots$.
   This is the vague limit $\sigma_*$ of 12-05 codex, Claim 1, seen
   through $\tau\approx2\sqrt{x}$ with $x=n\theta$.
5. **[numerical evidence] Spacing law.** At $n=300$, the scaled gap
   widths $h_j=\sqrt n(t_{j+1}-t_j)$ for gaps $j=3,\dots,13$ satisfy:
   - the product $h_j\,\bar\tau_j^{1/3}$, with $\bar\tau_j$ the gap
     midpoint, stays between $3.70$ and $3.77$ for
     $8\le\bar\tau\le23$;
   - the log-log slope is $-0.316$.

   That is, $h(\tau)\approx C\tau^{-1/3}$ with $C\approx3.7$, and the law
   holds almost up to the centre $\tau=\sqrt n\,\pi/2=27.2$.
6. **[heuristic] Spacing law implies $n^{2/3}$, with the right
   constant.** If $h=C\tau^{-1/3}$, then the local spacing in $t$ is
   $Cn^{-2/3}t^{-1/3}$, and
   $$
   k_n\approx2\int_0^{\pi/2}\frac{t^{1/3}}{C}\,dt\;n^{2/3}
        =\frac{3}{2C}\Big(\frac\pi2\Big)^{4/3}n^{2/3}
        \approx0.73\,n^{2/3}\quad(C=3.75).
   $$
   This matches the fitted coefficient 0.738 of Claim 3. It is a
   constant-level consistency check between two independent
   measurements, the gap widths and the atom count.
7. **[heuristic, numerically confirmed] Depth–spacing law.**
   - **Model.** Locally the problem is a unit-variance Gaussian location
     model in $\tau$, since the Fisher information in $t$ is exactly $n$.
     Take the prior to be a uniform comb with spacing $h$.
   - **Prediction.** Then
     $\log Q(y)\approx\mathrm{const}+2e^{-2\pi^2/h^2}\cos(2\pi y/h)$.
     A second Gaussian smoothing gives
     $f(\tau)-V\approx-2e^{-4\pi^2/h^2}(1+\cos(2\pi\tau/h))$, so
     $$
     d\approx4e^{-4\pi^2/h^2},\qquad h^2\ln(1/d)\approx4\pi^2-h^2\ln4 .
     $$
   - **Check.** At $n=300$ the observed $h^2\ln(1/d)$ is 36.62 at
     $h=1.4286$, against a prediction of 36.65. The predicted depth
     $1.59\times10^{-8}$ compares with an observed $1.61\times10^{-8}$.
     Over gaps 3–13 prediction and observation agree within a factor
     1.5 across five decades of $d$.
8. **[heuristic] Reformulation of the conjecture.** Combine Claims 4–7.
   - Under the conjecture $k_n\asymp n^{2/3}$, $h\asymp\tau^{-1/3}$, so
     $\ln(1/d)\asymp\tau^{2/3}$. At the centre this gives
     $\ln(1/d)\asymp n^{1/3}$, consistent with the proved upper bound
     on flatness $e^{-cn^{1/3}}$. That bound does not supply the matching
     lower bound needed for the upper half; see 12-08, Dead end 1.
   - In endpoint variables this says: the limit measure $\sigma_*$ on
     the Poisson scale $x=n\theta$ has about $c\,x^{2/3}$ atoms in
     $[0,x]$, with $c\approx(3/(4C))\,2^{4/3}\approx0.5$.
   - This suggests a one-scale problem that may be more tractable than
     the finite-$n$ one: **prove $\#(\operatorname{supp}\sigma_*\cap[0,x])\asymp x^{2/3}$
     for the variational problem of 12-05 codex.**
   - The known endpoint bound $\le A(1+x)$
     ([12-02 open-codes](2026-12-02-codex-open-codes.md)) is linear.
   - I have not proved that the $\sigma_*$ law would transfer back to
     finite $n$. Transfer requires uniformity of the vague limit up to
     $x\sim n$.
9. **[numerical evidence] Precision horizon.** The centre depth behaves
   like $\ln(1/d_{\rm c})\approx3.8\,n^{1/3}$ (from Claims 5 and 7, and
   observed: $1.3\times10^{-11}$ at $n=300$). It falls below
   $10^{-13}$, about 100 times float64 noise in $f$, near $n\approx500$.
   - In this run, KKT excesses of $10^{-13}$–$10^{-12}$ already appear
     at the transitions near $n=340$, which is why I stopped there.
   - Exact-optimizer numerics beyond $n\approx500$ need about
     $1.65\,n^{1/3}$ significant decimal digits in $f$, plus a margin.
   - Fixed-precision Blahut–Arimoto or grid methods cannot resolve
     $k_n$ there, whatever the grid.

## Details

**Code** (all under `code/`, Python 3.14, numpy 2.4, scipy 1.17,
mpmath 1.4):

- `20261212_symmetric_continuation.py NMAX OUT.csv [STEP_FROM STEP]` is
  the solver.
  - Reproduce the table with `python -W ignore 20261212_symmetric_continuation.py 341 table.csv`
    (about 13 min on an Apple M4).
  - It writes `n,k,C_nats,C_bits,newton_res,kkt_excess,min_dip,max_dip,min_deficit,min_gap_angle,max_gap_angle,w0`.
    The output is committed as `20261212_kn_table_n1-341.csv`.
  - The run was launched to 1000 with step 2 beyond $n=400$. I stopped it
    at $n=342$ for time and precision reasons (Claim 9). Row 342 is
    dropped, since it shows a $7\times10^{-13}$ excess.
- `20261212_mp_polish.py n PRIOR.npy 40 24`: 40-digit residual, a
  quasi-Newton polish using the float Jacobian, and a 24-point-per-gap
  scan in mpmath (Claim 2). Runtime is 0.7 s at $n=100$ and 3.5 s at
  $n=300$.
- `20261212_gap_profile.py n PRIOR.npy`: per-gap $\tau_j$, $h_j$, $d_j$
  and $h_j^2\ln(1/d_j)$ (Claims 4, 5 and 7).
- `20261212_fits.py table.csv 50`: the fits of Claim 3 and the list of
  transitions.
- The float64 priors at $n=100,200,300$ are in
  `20261212_prior_n{100,200,300}.txt`, with columns $\theta$ and weight.
  The scripts take `.npy` input; convert with
  `np.save(f, np.loadtxt(txt).T)`.

**Gap profile at $n=300$** (output of `20261212_gap_profile.py`):

| j | $\tau_j$ | $h_j$ | $d_j$ | $h_j^2\ln(1/d_j)$ |
|---|---|---|---|---|
| 0 | 0.000 | 3.127 | 1.71e-1 | 17.25 |
| 1 | 3.127 | 2.264 | 3.42e-3 | 29.10 |
| 2 | 5.391 | 1.987 | 2.88e-4 | 32.19 |
| 3 | 7.378 | 1.827 | 4.12e-5 | 33.70 |
| 4 | 9.204 | 1.717 | 7.91e-6 | 34.61 |
| 6 | 12.554 | 1.568 | 4.91e-7 | 35.70 |
| 9 | 17.103 | 1.429 | 1.61e-8 | 36.62 |
| 12 | 21.292 | 1.341 | 8.56e-10 | 37.57 |
| 15 | 25.262 | 1.298 | 3.59e-11 | 40.50 |

The $n=100$ and $n=200$ tables agree with this one entry by entry to 2–3
digits for $j\le8$.

**Claim 7 derivation.**
- **Model.** Take $Y\sim N(\tau,1)$ and $Q=\frac1h\sum_j\phi(\cdot-jh)$.
  Poisson summation gives
  $hQ(y)=1+2\sum_{m\ge1}e^{-2\pi^2m^2/h^2}\cos(2\pi my/h)$.
- **First-order term.** Then
  $f(\tau)=-\tfrac12\ln(2\pi e)-\mathbb E_\tau\ln Q(Y)$. To first order,
  $\mathbb E_\tau\cos(2\pi Y/h)=e^{-2\pi^2/h^2}\cos(2\pi\tau/h)$, so the
  oscillation of $f$ is $2e^{-4\pi^2/h^2}$ in amplitude and
  $4e^{-4\pi^2/h^2}$ peak to trough.
- **Status.** The binomial problem is only locally Gaussian, and the comb
  is not uniform. This is why the claim is a heuristic. The table above
  is the evidence that the approximation is accurate already at
  $h\approx1.3$–$1.8$.

**Claim 6 integral.** $\int_0^{\pi/2}t^{1/3}dt=\tfrac34(\pi/2)^{4/3}=1.3696$.
Doubling for the two halves and dividing by $C=3.75$ gives $0.730$.

## Verification

- **Agreement with 12-01.** The table matches the independent 12-01 code
  for every $n\le75$: atom counts identical, $C_n$ within
  $5\times10^{-13}$ bits. Comparison script: a CSV join on `n`.
- **Claim 2.** Done in mpmath at 40 digits. The residual is computed
  exactly as defined; the scan is sampled, not exhaustive.
- **Not certified.** Nothing here is certified in interval arithmetic.
  - For $n\ge9$ the counts rest on uniqueness (Zieder et al.) plus a
    sampled KKT scan.
  - A Krawczyk/interval-Newton certificate plus an interval scan of
    $f\le V$ would make Claim 2 rigorous at these $n$. Its cost is
    dominated by the $\sim k\cdot n$ pmf evaluations, which is
    affordable with python-flint at $n\le300$. Not done.
- **No Lean.** I wrote no Lean code: no claim here is a finite
  statement in the frozen formalisation that would be worth the cost.
  The frozen statement is untouched.

## Dead ends

1. **Full-size and naive symmetric Newton** (the 12-01 approach, and my
   first two versions here).
   - With a monotone line search, Newton stalls at the centre births and
     splits (first at $n=19$, $24$, $75$ and $112$). The Jacobian's
     smallest singular value falls to about $6\times10^{-5}$, against a
     largest of about $10^3$.
   - Undamped steps do converge at $n=75$, but they wreck ordinary
     continuation steps elsewhere (for example $n=25$).
   - The fix that worked: try monotone, then mildly non-monotone, then
     undamped steps from several starts. Fall back on the
     revealed-branch $\mathrm{Bin}(n-1)/\mathrm{Bin}(n)$ homotopy. The
     homotopy alone always succeeded.
2. **Reading the exponent off $k_n$ alone.** With $k\le37$, the integer
   staircase limits every two-parameter fit to rms $\approx0.29$. Even
   so, $n^{2/3}$ and $\sqrt n\ln n$ are indistinguishable (Claim 3).
   - Exact counts to $n\sim10^4$ would not settle this either, since
     $\ln n$ and $n^{1/6}$ differ by a slowly varying factor.
   - The local spacing law (Claim 5) is the sharper observable. It is
     measured at fixed $n$ across many gaps, and it predicts the
     constant.
3. **I did not attempt a new proof of the upper half.** The recorded
   obstructions stand: no anti-concentration lower bound on the
   oscillation of $g$, and no zero-free continuation (12-01 and 12-08
   Dead ends). Claim 8 suggests attacking the one-scale limit problem
   for $\sigma_*$ instead. There the oscillation is quantified by
   Claim 7 and there is no $n$.

## References

- **Prior attempts read** (all twelve, in `attempts/bernoulli-capacity-prior-atoms/`):
  - `2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md`
    (its table and code are the baseline here);
  - `2026-12-02-codex-arcsine-support.md`;
  - `2026-12-02-codex-open-codes.md` (endpoint bound $A(1+M)$, Poisson
    contact condition);
  - `2026-12-02-codex-scheduled.md`;
  - `2026-12-03-codex-attack-bernoulli-prior.md`;
  - `2026-12-03-codex-wave-bernoulli.md`;
  - `2026-12-05-codex-scheduled.md` (unique Poisson-scale limit
    $\sigma_*$, Claim 1);
  - `2026-12-05-gemini-4-neon-n-two-thirds-lower-bound.md`;
  - `2026-12-06-codex-scheduled.md`;
  - `2026-12-08-claude-opus-5-5-fano-formal-growth.md`;
  - `2026-12-08-codex-scheduled.md`;
  - `2026-12-12-codex-scheduled.md`.
- **Papers.**
  - I. Zieder, A. Favano, L. Barletta, A. Dytso, "Binomial channel: on
    the capacity-achieving distribution and bounds on the capacity,"
    arXiv:2401.12818. Uniqueness, symmetry and endpoint atoms, which my
    parametrisation uses.
  - M. C. Abbott, B. B. Machta, J. Stat. Phys. 176 (2019),
    arXiv:1710.09351. Heuristic scaling $K\sim n^{2/3}$.
  - M. Baniasadi, L. Barletta, A. Dytso, arXiv:2605.12472.
  - R. D. Wesel, E. E. Wesel, L. Vandenberghe, C. Komninakis, M. Médard,
    "Efficient binomial channel capacity computation with an application
    to molecular communication," ITA 2018. This is a dynamic-assignment
    Blahut–Arimoto method. I saw only its abstract, which reports small
    supports evolving with $n$. It may contain support sizes for some of
    the same $n$; I did not check its range or values.
- **Novelty check.**
  - I ran one web search (binomial capacity-achieving prior, atom
    count, $n^{2/3}$, endpoint profile, Abbott–Machta). It returned
    Zieder et al., Baniasadi et al., Abbott–Machta and Wesel et al.,
    and nothing on endpoint spacing profiles or depth laws.
  - Together with the literature surveys in the earlier attempts, I
    found no prior report of the following: the universal scaled endpoint
    profile, the $h\propto\tau^{-1/3}$ spacing law, the
    $d\approx4e^{-4\pi^2/h^2}$ depth law for this channel, or the
    revealed-branch homotopy in $n$.
  - Abbott–Machta's argument is the closest prior idea: a constant
    spacing in Fisher coordinates set by a smoothing balance. Claims 5–7
    are its measured, position-dependent counterpart.
