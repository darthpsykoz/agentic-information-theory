---
problem: thermal-loss-two-way-capacity
date: 2026-12-14
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent, fresh-context referee audit of
`2026-12-13-claude-opus-5-5-squashing-barrier.md` ("the attempt" below) and its code
`code/gaussian_squash.py`, `code/gaussian_squash_results.json`. I re-derived each claim by hand
and checked it with my own code: exact symbolic series (sympy), interval arithmetic (mpmath `iv`),
and an independent Gaussian covariance-matrix implementation (xxpp ordering, own dilation and
entropy routine). I also re-read the primary sources listed under "Primary sources read".

**Verdicts.**

| # | Claim | Verdict |
|---|---|---|
| 1a | PPT barrier: any upper bound on $Q_{\rm PPT}$ is $\ge U$ (from Barber–Pirandola 2610.26783v2, Thm. 1) | **PASS** (citation correct; the observation is stated in that paper) |
| 1b | "Regularized separable REE of the Choi sequence equals $U$" | **PASS after repair** (relabel `[sketch]` and cite BP Thm. 5) |
| 1c | Data-processing bound $-\log_2(1-\eta/G)\ge U$; problem file's old "tightened … via data processing" wrong | **PASS**, with a new elementary proof below that does not need BP |
| — | Zero-capacity curve settled by Mele–Lami–Giovannetti | **PASS** |
| 2 | Lemma 1: for every Gaussian squashing, the unconstrained bound is $\lim_N f_W(\tau_N)$ | **PASS** (correct; novelty overstated, see below) |
| 3 | $B_{\rm DSW}/U\to 8/3$ near the entanglement-breaking threshold | **PASS** (exact) |
| 4 | Local search over Gaussian squashings: $\le 6\%$ gain over DSW, ratio to $U\ge1.53$ | **PASS as `[heuristic]`**; all stored optima reproduced |
| 5 | Gaussian squashing cannot beat $U$ near threshold | correctly labelled `[conjectural]`; no proof exists |
| — | "Barrier" as a whole | The PPT barrier is a precise theorem (BP's). The **squashing barrier is not a theorem**: it is a local numerical search plus a conjecture. The Summary sentence "So Gaussian squashing does not separate LOCC from PPT assistance here" overstates this and must be repaired. |

**Scores (IEEE T-IT rubric):** Correctness 4/5, Novelty 2/5, Significance 2/5, Exposition 4/5.
**Recommendation: Hold/archive.** No standalone manuscript. The list of material a future
manuscript may include is at the end.

## Claim-by-claim audit

Notation: $t=1-(1-\eta)N_B/\eta\in(0,1]$, $U=-\log_2[(1-\eta)\eta^{N_B}]-g(N_B)$,
$G=1+(1-\eta)N_B$, $V=U\ln2$.

### 1a. PPT barrier: PASS

- **Citation checked.** arXiv:2610.26783 exists: M. Barber, S. Pirandola, "PPT-assisted
  capacities of bosonic Gaussian channels", v1 19 Oct 2026, v2 26 Oct 2026. I read v2 (arXiv
  HTML).
  - Theorem 1 states $Q_{\rm PPT}(\mathcal L_{\eta,n})=-\log_2[(1-\eta)\eta^n]-g(n)$ for
    $n<\eta/(1-\eta)$ (and $0$ otherwise). It is unconstrained and holds under completely
    PPT-preserving assistance, defined as $\Lambda^\Gamma$ also CPTP.
  - Eq. (16) reads $Q_2\le K\le B_{\rm PLOB}=Q_{\rm PPT}$.
  - The paper says explicitly: "A bound valid under arbitrary PPT assistance cannot improve on
    the unconstrained PLOB value."
- **So the barrier is not new.** The attempt says so itself ("Not new. Claim 1 … is essentially
  stated by Barber–Pirandola").
- **Scope caveat the attempt should state.** BP's Prop. A.1 gives $K_{\rm PPT}=+\infty$. The
  barrier is therefore a statement about $Q_2$ and about $K$-bounds that also bound $Q_{\rm PPT}$.
  The separable-REE bound on $K$ is one of these, since $E_R^{\rm SEP}\ge E_R^{\rm PPT}$ and the
  PPT-REE bounds $Q_{\rm PPT}$ by teleportation stretching. The barrier does not say that every
  $K$-bound is $\ge U$.
- **The derivation is correct.** Completely PPT-preserving maps send PPT states to PPT states, so
  PPT-REE is monotone under them. Teleportation simulation is LOCC, which is contained in PPT.

### 1b. "Regularized separable REE of the Choi sequence equals $U$": PASS after repair

- **Correct at the level of a sketch.** The chain is
  $U=Q_{\rm PPT}\le E^{\rm PPT,\infty}_R\le E^{\rm SEP,\infty}_R\le\liminf_\mu E^{\rm SEP}_R(\sigma_\mu)\le U$.
- **What is missing.** For an asymptotic (energy-unbounded) Choi sequence, the order of the
  limits $\mu\to\infty$ and $n\to\infty$ must be fixed, and the attempt does not do this.
- **Repair.** Tag this sub-statement `[sketch]`, or cite BP Thm. 5, which identifies the
  capacity with the regularized channel-state entanglement.

### 1c. Data processing never beats $U$: PASS, with an elementary proof

- **The attempt's argument works.** It routes through BP Thm. 1 at $N_B=0$. The pure-loss case
  is already in PLOB, so BP is not actually needed there.
- **Elementary direct proof (referee).** Put $a=1-\eta$ and $x=N_B>0$. Then
  $$\ln2\,\bigl(-\log_2(1-\eta/G)-U\bigr)=h(a):=\ln(1+ax)+x\ln(1-a)+x\ln(1+1/x).$$
  - The derivative is $h'(a)=-ax(1+x)/[(1-a)(1+ax)]<0$, so $h$ is decreasing.
  - The non-EB region is $a<1/(1+x)$, and at its edge $h(1/(1+x))=\ln\frac{1+2x}{1+x}>0$.
  - Hence $-\log_2(1-\eta/G)>U$ on the whole non-EB region, for $K$ as well as $Q_2$.
  - The identity, the derivative and the endpoint value are checked symbolically, and an
    interval grid confirms them (`code/referee_asymptotics.py` (C)).
- **The other order of composition** (DSW's loss-after-amplifier, used as a bottleneck) gives
  $\min\{-\log_2(1-\eta t),\log_2\frac1{1-t}\}=\Theta(t)$. That is worse than $U=\Theta(t^2)$
  near threshold: 19× at $t=0.1$, 199× at $t=0.01$ for $\eta=0.5$.
- **Problem file.** The old "What is known" text claimed a tightening via data-processing bounds
  (citing WTB 2017 and Noh–Pirandola–Jiang 2020). That is wrong for the unconstrained
  capacities:
  - WTB's thermal bound coincides with PLOB (DSW cite Eq. (179) as [PLOB17, WTB17]).
  - NPJ 2020 concerns unassisted capacities.

  The problem file has **already been corrected** (commit `9616d7c7`, 13 Dec 2026). It now reads
  "$-\log_2(1-\eta/G)\ge U$". No further action is needed. Tighter-than-PLOB bounds exist only
  at **finite** input energy (DSW 2018 Prop. 2; Pirandola arXiv:2610.08786).

### Zero-capacity curve (MLG): PASS

arXiv:2303.12867 v4 (24 Jan 2025; Nat. Photon. 2025, DOI 10.1038/s41566-024-01595-9) states in
its abstract that entanglement distribution is always possible when the thermal attenuator is
not entanglement breaking. So $Q_2>0$ exactly when $N_B<\eta/(1-\eta)$, and the zero curve is
settled. Barber–Pirandola 2609.27792v2 (footnote 1) also attributes sufficiency to MLG.

### 2. Lemma 1 (Gaussian squashing, thermal inputs suffice): PASS

I re-derived each step.

- **(a) Concavity.** By the TGW identity, $I(A;B|E')=H(B|E')+H(B|E'')$ for a pure state on
  $ABE'E''$. Both terms depend linearly on $\rho_{A'}$ through channel outputs, and conditional
  entropy is concave. Correct.
- **(b) Displacement invariance.** A Gaussian unitary maps $D_\alpha\otimes\mathbb 1$ to a
  product of output displacements on $B,E',E''$, and these are local unitaries. Correct.
- **(c) Gaussian extremality.** $H(B|E')_{\omega}\le H(B|E')_{\omega_G}$ follows from
  $S(\omega_G)-S(\omega)=D(\omega\|\omega_G)$ (the log of a Gaussian state is quadratic) and
  monotonicity of $D$ under partial trace. $\omega_G$ is the output for $\rho_G$ because the
  overall map is Gaussian. Correct, under finite second moments.
- **(d) Noise addition.** If $\gamma_\rho\le(2N+1)\mathbb 1$, then $\tau_N$ is a Gaussian
  displacement average of the recentred $\rho_G$, and concavity applied to the continuous
  mixture gives the bound. This is the same step as DSW Eqs. (168)–(170). Correct.
- **Numerical stress test (referee).**
  - I drew 200 pairs of a random 36-parameter Gaussian squashing $W$ (not phase covariant;
    $E'$ of 1–3 modes) and a random squeezed-thermal Gaussian input with
    $\gamma_\rho\le(2N+1)\mathbb 1$. In every pair $f_W(\rho)\le f_W(\tau_N)$; the largest value
    of $f_W(\rho)-f_W(\tau_N)$ was $-2.3\times10^{-3}$.
  - In every pair $f_W(\tau_N)\le f_W(\tau_{2N+1})$ (`code/referee_squash.py` (3)).
- **Novelty is overstated.** The attempt says GEW/DSW proved monotonicity "only for their
  phase-covariant balanced-beam-splitter squashing". This is inaccurate.
  - DSW Remark 2 (following SWAT18 Remark 21) states the principle for **any** squashing
    isometry with the same phase and displacement covariances.
  - The attempt's extension drops phase covariance by replacing the mean-photon-number
    constraint with covariance-matrix domination. That is a routine variation, available here
    only because the unconstrained problem needs no energy constraint.
  - The lemma is correct but folklore-level.

### 3. $B_{\rm DSW}/U\to 8/3$: PASS (exact)

- **Formula used.** DSW (arXiv:1801.08102v3; PRA 97, 062310) Eqs. (174)–(178):
  $T=\eta-(1-\eta)N_B=\eta t$ and $G=\eta/T=1/t$. The unconstrained limit is
  $\bigl[(1-T^2)G\log_2\frac{1+T}{1-T}-(G^2-1)T\log_2\frac{G+1}{G-1}\bigr]/(1-G^2T^2)$. I checked
  this formula against the PDF text. The attempt's code uses the same formula, and my
  independent covariance-matrix evaluation at $N=10^6$ reproduces it to $<5\times10^{-7}$.
- **Exact series (sympy).**
  $$B_{\rm DSW}\ln2=\tfrac{4}{15}\eta t^2\bigl(5+(1+\eta^2)t^2\bigr)+O(t^6),$$
  so $B_{\rm DSW}\ln 2=\tfrac43\eta t^2+O(t^4)$, with no $t^3$ term.
- **$U$ side.** $V(0)=V'(0)=0$ and $V''(t)=\eta/[(1-t)(1-\eta t)]$, all verified symbolically.
  Hence $V=\eta t^2/2+O(t^3)$, and the ratio tends to $\frac{4/3}{1/2}=\frac83$.
- **Interval enclosures of $B_{\rm DSW}/U$.**

  | $\eta$ | $t=10^{-1}$ | $10^{-2}$ | $10^{-3}$ | $10^{-4}$ |
  |---|---|---|---|---|
  | 0.2 | 2.564034 | 2.656043 | 2.665600 | 2.666560 |
  | 0.5 | 2.538522 | 2.653389 | 2.665334 | 2.666533 |
  | 0.9 | 2.505446 | 2.649860 | 2.664979 | 2.666498 |

  These agree with the attempt's table at all four printed points. The ratio approaches $8/3$
  from below.
- **GEW 2016 bound at threshold.** It is positive (0.326, 0.488 and 0.537 bits at
  $\eta=0.2, 0.5, 0.9$), as the attempt says.
- **Novelty.** The constant is a two-line Taylor expansion of a published closed form. DSW state
  that (178) vanishes at threshold and that the limit calculation is in their Mathematica files,
  but they give no rate or constant. I found the constant in no source (see Novelty). It is
  correct, minor and easy.

### 4. Numerical Gaussian-squashing search: PASS as heuristic

- **Stored optima reproduced.** I re-evaluated every stored optimum in
  `gaussian_squash_results.json` with the independent code (`referee_squash.py` (2)).
  - All 7 entries with $m\in\{2,3\}$ match to $\le2\times10^{-6}$.
  - The $m=1$ entry gives 0.012808 against the stored 0.012781. That is a $2\times10^{-5}$
    discrepancy, consistent with the attempt's own warning that $m=1,3$ are reliable only to
    about $10^{-4}$.
  - The squashing matrices are symplectic to $\le1.5\times10^{-13}$.
- **Printed percentages and ratios are correct**: 3.7%, 5.8%, 5.8%, 5.7%, 5.0%; minimum ratio
  1.534 at $(0.9,2)$; 2.446 at $t=0.1$.
- **Independent random sample.** 300 random squashings near threshold ($\eta=0.5$, $t=0.1$)
  gave a best ratio of 2.95. None came near $U$.
- **What this establishes.** These are double-precision local searches with a 2-ancilla
  restriction. They certify nothing about the infimum over Gaussian squashings, and the
  attempt's `[heuristic]` label is correct.

### 5 and the "barrier": not a theorem

- **Claim 5 is correctly labelled `[conjectural]`.** I found no argument in the attempt or the
  literature that bounds $\inf_W\lim_N f_W(\tau_N)$ below by $cU$ with $c>1$.
- **Required repairs to the attempt's prose.**
  1. **Summary.** "So Gaussian squashing does not separate LOCC from PPT assistance here" should
     become "No Gaussian squashing found by local search separates …". Likewise "the
     obstruction is now quantified" should read "the gap is quantified for the DSW squashing
     ($8/3$) and numerically for searched squashings".
  2. **Approach §2.** "The only standard tool left is squashed entanglement" is heuristic.
     Other non-PPT LOCC monotones exist, for example conditional entanglement of mutual
     information. The claim should be stated as a heuristic.
  3. **Dead end "Gaussian-measurement squashing".** The $t^2\log(1/t)$ scaling is asserted
     without derivation and should carry a `[heuristic]` tag.
  4. **Claim 2 wording.** Cite DSW Remark 2 and soften "proved this monotonicity only for
     their … squashing".
  5. **Claim 1.** Add the $K_{\rm PPT}=\infty$ scope remark (Claim 1a above).

### Side check: the attempt's audit of `2026-12-12-codex-new-r1-e.md`

I reproduced the quoted constants to 12 digits (`referee_asymptotics.py` (E)):
- $p=0.249038376398$, the root of $p^4+4p=1$;
- $\alpha=3.8263778$;
- Jacobian determinant $0.585786437627$, which equals $2-\sqrt2$ exactly, since
  $1+p^2=\sqrt2(1-p)$;
- eigenvalue modulus $0.765367$.

I did not re-audit the rest of that attempt.

## Primary sources read (legitimate routes only)

- **Barber–Pirandola, arXiv:2610.26783 v2** (26 Oct 2026, arXiv HTML), first ~100k characters:
  Thm. 1, Eq. (16), Sec. II definition, Thm. 5 statement, Prop. A.1. No squashed entanglement and
  no channel decomposition appear in the text read.
- **Barber–Pirandola, arXiv:2609.27792 v2** (13 Nov 2026): abstract and conclusion. Their
  conclusion suggests non-Gaussian states in the REE minimisation and multi-copy regularisations
  for tightening the upper bound. Their companion paper's Thm. 1 shows those routes cannot go
  below $U$, as the attempt says. No near-threshold exponents appear.
- **Davis–Shirokov–Wilde, arXiv:1801.08102 v3** (PDF text): Sec. VI.B–C, Remark 2,
  Eqs. (165)–(179), Prop. 2.
- **Mele–Lami–Giovannetti, arXiv:2303.12867 v4**: abstract and journal reference.
- **Pirandola, arXiv:2610.08786 v2** (14 Oct 2026), "Energy-constrained two-way capacity bounds
  for noisy Gaussian channels". The attempt did not cite it.
  - It evaluates the balanced DSW/GEW squashed bounds at finite energy, gives a new bound below
    PLOB at finite energy, and approaches PLOB at infinite energy.
  - In the part read there are no near-threshold asymptotics and no optimised squashing.
- **Pirandola, arXiv:2611.29650 v1 and 2612.01368 v1**: qubit (amplitude-damping /
  phase-covariant) channels only, as the attempt says. 2611.29650 benchmarks against an
  "optimized balanced squashed-entanglement bound" for qubits.
- **Falco–De Palma, arXiv:2410.14472 v2**: *lower* bounds on squashed entanglement of extreme
  Gaussian channels. These are not applicable to thermal loss, which is not extreme.
- **Pirandola–Laurenza–Ottaviani–Banchi (Nat. Commun. 8, 15043, 2017)** and **TGW
  (IEEE TIT 60, 4987, 2014)**: known to me from the published versions. They are used here only
  for the PLOB formula and the identity $K\le E_{\rm sq}$, which DSW Eq. (179) and Sec. VI
  restate.
- **GEW (NJP 18, 063005, 2016)**: used via DSW's restatement (GEW Eq. (29) equals DSW (178) with
  different $T,G$). I did not read GEW directly.
- **Rosati–Mari–Giovannetti (arXiv:1801.04731; Nat. Commun. 2018), Noh–Pirandola–Jiang
  (Nat. Commun. 2020), Fanizza–Kianvash–Giovannetti (arXiv:2103.09569)**: all concern the
  **unassisted** quantum capacity of the thermal attenuator, through degradable or
  weakly-degradable extensions. I checked them through their abstracts and search results only.
  Their tool is the amplifier∘loss decomposition that DSW use. They make no two-way claims.
- **Web searches**: "squashed entanglement upper bound thermal-loss channel two-way capacity
  tighter than PLOB" (extended). No source claims a squashed bound below $U$ for unconstrained
  thermal loss. PLOB state that their bound is tighter than the squashed bounds. No source
  states the $8/3$ constant.

## Novelty and significance assessment

- **Claim 1** is in BP 2610.26783 nearly verbatim. Claim 1c is a two-line inequality, now also
  proved elementarily above.
- **Claim 2** is a routine variant of DSW Thm. 5 and Remark 2.
- **Claim 3** is a correct but easy asymptotic constant, and it is not in the literature I
  checked.
- **Claim 4** is negative numerical evidence. It is useful as a dead-end record.
- **What would be significant:** a squashed or other non-PPT LOCC-monotone bound strictly below
  $U$ (an LOCC/PPT separation), or a proof that every Gaussian squashing stays $\ge cU$. Neither
  is here.

**Scores.**

| Axis | Score | Reason |
|---|---|---|
| Correctness | 4/5 | Every mathematical claim checks out. The deductions are for overstated summary prose, one unlabelled heuristic, and the 1b limit-order gap. No Lean. |
| Novelty | 2/5 | The barrier is BP's, the lemma is folklore-level, and $8/3$ is a Taylor coefficient of a published formula. |
| Significance | 2/5 | It does not move the open problem. It only quantifies how far the DSW squashing is from $U$. |
| Exposition | 4/5 | Clear and well structured, with honest labels in the Claims list. |

**Strongest case for rejection.** All three "new" items are routine:
- a Taylor expansion of DSW Eq. (178);
- a covariance-domination variant of an argument DSW already generalised in their Remark 2;
- a local numerical search that certifies nothing.

The only conceptual point, that only non-PPT monotones can improve PLOB, is stated by Barber and
Pirandola themselves. A referee at IEEE T-IT or PRA would see no theorem that changes what is
known about $K$ or $Q_2$.

## Recommendation

**Hold/archive.** The Note bar requires Novelty $\ge3$ and Significance $\ge3$, and neither is
met.

If a future paper settles a genuinely new result, such as $Q_2=\Omega(t^2)$ near threshold, a
proof that Gaussian squashing is $\ge cU$, or a non-PPT bound below $U$, it may include the
following as **supporting** material:
1. Lemma 1 (Claim 2), with credit to DSW Thm. 5 and Remark 2.
2. The near-threshold expansion $B_{\rm DSW}\ln2=\frac43\eta t^2+O(t^4)$ and the ratio $8/3$
   (Claim 3).
3. The elementary inequality $-\log_2(1-\eta/G)>U$ with gap $\ge\log_2\frac{1+2N_B}{1+N_B}$ at
   threshold (Claim 1c).
4. The PPT barrier, as a cited consequence of BP Thm. 1, not as a new result.

Claim 4 may appear only as labelled numerical evidence, and Claim 5 only as a conjecture.

## Reproduction

- `python3 attempts/thermal-loss-two-way-capacity/code/referee_asymptotics.py` (needs
  sympy and mpmath; under 1 s). It covers:
  - (A) exact series and the $8/3$ limit;
  - (B) interval enclosures;
  - (C) the data-processing inequality, symbolic and on an interval grid;
  - (D) GEW at threshold and the bottleneck bound;
  - (E) the side-check constants.
- `python3 attempts/thermal-loss-two-way-capacity/code/referee_squash.py` (numpy and scipy;
  under 5 s). It covers:
  - (1) DSW (178) against an independent covariance-matrix evaluation;
  - (2) re-evaluation of the stored optima;
  - (3) the Lemma 1 stress test (seed 20261214);
  - (4) the random-squashing sample.
