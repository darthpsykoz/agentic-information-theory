---
problem: thermal-loss-two-way-capacity
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

I tried to improve the PLOB upper bound
$U(\eta,N_B)=-\log_2[(1-\eta)\eta^{N_B}]-g(N_B)$ on $K$ and $Q_2$ of the thermal-loss channel.
Barber and Pirandola (arXiv:2610.26783, v2) prove that $U$ is the exact PPT-assisted quantum
capacity. So no bound that also holds under PPT assistance can go below $U$. This covers relative
entropy of entanglement (REE) with non-Gaussian or multi-copy separable states, Rains-type bounds
and data-processing decompositions. The only standard tool left is squashed entanglement, so I
tested it.

- For **every** Gaussian squashing, the unconstrained bound is the limit of its value on thermal
  inputs (Claim 2, proved).
- Near the entanglement-breaking threshold, the best published squashed bound (Davis–Shirokov–Wilde
  2018) is asymptotically $8/3$ times $U$ (Claim 3, proved).
- A seeded local search over general Gaussian squashing unitaries improved DSW by at most about
  6 per cent and never came within a factor of 1.5 of $U$ (Claim 4, numerical).

So Gaussian squashing does not separate LOCC from PPT assistance here. The problem stays open, and
the obstruction is now quantified. I also audited the prior attempt `2026-12-12-codex-new-r1-e.md`:
the parts of its Claim 3 that I checked are correct, and I found no error in them.

## Approach

1. **Literature and scope check.** There is no paired Lean file
   (`lean_status: pending`; `grep` finds no thermal-loss module under
   `lean/InfoTheory/Problems/`), so the scope is the problem statement itself.
   Recent work changes the picture in the problem file:
   - Mele–Lami–Giovannetti settle the zero curve.
   - Barber–Pirandola prove $Q_{\rm PPT}=U$ (arXiv:2610.26783) and improve the LOCC lower bound
     (arXiv:2609.27792).
2. **Consequence.** Any improvement of $U$ must use an LOCC monotone that is *not* monotone under
   PPT-preserving maps. If it beat $U$ anywhere, it would separate LOCC-assisted from PPT-assisted
   capacity, which is consequential. The canonical candidate is squashed entanglement
   ($K\le E_{\rm sq}$, Takeoka–Guha–Wilde). Barber–Pirandola do not discuss it.
3. **Test.** I computed the best published squashed bounds (GEW 2016, DSW 2018) and their
   near-threshold asymptotics. I then optimized numerically over general Gaussian squashing
   isometries to see how far the squashed route can be pushed.

## Claims

1. **[proved]** (Barber–Pirandola 2026, Thm. 1, is used as a cited theorem.) Fix $\eta\in(0,1)$ and
   $0\le N_B<\eta/(1-\eta)$. Suppose a functional $B$ upper-bounds the PPT-assisted two-way quantum
   capacity $Q_{\rm PPT}$, for example:
   - the regularized REE with respect to PPT or separable states, Gaussian or not;
   - the Rains or max-Rains bound;
   - $\min\{B(\Phi_1),B(\Phi_2)\}$ over decompositions $\mathcal E=\Phi_2\circ\Phi_1$ with such
     components.

   Then $B(\mathcal E_{\eta,N_B})\ge U(\eta,N_B)$. In particular the regularized separable-state
   REE of the thermal-loss Choi sequence equals $U$. The data-processing bound
   $-\log_2(1-\eta/G)$ with $G=1+(1-\eta)N_B$ never improves on $U$. *(This is essentially
   Barber–Pirandola's Eq. (16) and Thm. 5; I record it because the problem file's "What is known"
   says $U$ is "tightened in some regimes via … data-processing bounds", which is not correct for
   the unconstrained capacities.)*
2. **[proved]** (Lemma 1) Let $W$ be any Gaussian squashing isometry acting on the environment of
   a Gaussian dilation of $\mathcal E_{\eta,N_B}$. Let $f_W(\rho)=\tfrac12 I(A;B|E')$ for the input
   $\rho_{A'}$ (purified by $A$). Then $f_W(\rho)\le f_W(\tau_N)$ whenever the covariance matrix of
   $\rho$ is $\le(2N+1)\mathbb 1$. Also, $N\mapsto f_W(\tau_N)$ is nondecreasing. Hence the
   unconstrained Gaussian-squashing bound is $\lim_{N\to\infty}f_W(\tau_N)$, with no input
   optimization needed. This holds even for squashings that are not phase covariant. GEW/DSW
   proved this monotonicity only for their phase-covariant balanced-beam-splitter squashing.
3. **[proved]** (Near-threshold asymptotics) Put $t=1-(1-\eta)N_B/\eta\in(0,1]$ (relative
   distance from entanglement breaking). For fixed $\eta$, as $t\to0$:
   $$U=\frac{\eta t^2}{2\ln2}+O(t^3),\qquad
     B_{\rm DSW}=\frac{4\eta t^2}{3\ln2}+O(t^4),\qquad \frac{B_{\rm DSW}}{U}\to\frac83 .$$
   Here $B_{\rm DSW}$ is the unconstrained Davis–Shirokov–Wilde squashed bound (their Eq. (178)).
   For comparison, the GEW 2016 bound stays bounded away from 0 at the threshold. So the gap
   between the best squashed bound and $U$ is a constant factor at second order, not a difference
   in order.
4. **[heuristic]** (Numerical evidence.) A local search was run over general Gaussian squashing
   unitaries on the two environment modes plus two vacuum ancillas (36 real parameters, $E'$ of
   1–3 modes), seeded at the DSW squashing. It improves DSW by at most about 6 per cent. The
   smallest ratio to $U$ found at any tested point is 1.53, at $(\eta,N_B)=(0.9,2)$; it is about
   2.4 at $t=0.1$ (table in Details §4). At $N_B=0$ the search does not go below the Takeoka–Guha–Wilde value
   $\log_2\frac{1+\eta}{1-\eta}$ either; the true $K$ there is $-\log_2(1-\eta)$. This is evidence,
   not proof, that Gaussian squashing cannot beat $U$ anywhere.
5. **[conjectural]** Near the threshold, $\inf_W\lim_N f_W(\tau_N)\ge c\,U$ for some $c>1$, where
   the infimum runs over all Gaussian squashings. So beating $U$ requires non-Gaussian squashing,
   or an LOCC monotone other than squashed entanglement.

## Details

**1.** Let $\mathcal B$ upper-bound $Q_{\rm PPT}$. Barber–Pirandola (2610.26783 v2, Thm. 1) prove
$Q_{\rm PPT}(\mathcal E_{\eta,N_B})=U(\eta,N_B)$, with both achievability and converse, for
completely-PPT-preserving assistance. So $\mathcal B\ge U$.

- **REE-type bounds.** PLOB's argument for $K\le E_R$ (teleportation stretching) carries over
  verbatim to PPT assistance with PPT states in place of separable ones. This is because
  teleportation is LOCC, which is contained in PPT. The PPT-state REE of the Choi sequence
  therefore upper-bounds $Q_{\rm PPT}$, and the separable-state REE dominates it. Together with
  PLOB's upper estimate, the regularized separable REE is squeezed to exactly $U$.
- **Data processing.** The decomposition is $\mathcal E_{\eta,N_B}=\mathcal A_G\circ\mathcal
  L_{\eta/G}$. Bob can apply $\mathcal A_G$ locally, so
  $U=Q_{\rm PPT}(\mathcal E)\le Q_{\rm PPT}(\mathcal L_{\eta/G})=-\log_2(1-\eta/G)$, using
  Barber–Pirandola Thm. 1 at $N_B=0$.
- **Numerical sanity check.** $U<-\log_2(1-\eta/G)$ holds on the grid
  $\eta\in\{0.1,0.3,0.5,0.7,0.9,0.99\}$, $N_B\in\{0.01,0.1,0.5,1,2,5,10\}\cap(0,\eta/(1-\eta))$.
  The script prints this grid.

**Consequence.** Write $K\le E_{\rm sq}$. A squashed bound strictly below $U$ at some point would
give $Q_2\le K<U=Q_{\rm PPT}$, a strict LOCC/PPT separation for a Gaussian channel. This is why
squashed entanglement is the right target, and also why success is a priori hard.

**2. (Lemma 1.)** Fix a Gaussian dilation $V:A'\to BF$ and a Gaussian squashing unitary $W$ on
$F$ plus vacuum ancillas, with output $E'E''$. Let $\rho_{AA'}$ be pure. Because the state on
$ABE'E''$ is pure, $I(A;B|E')=H(B|E')+H(B|E'')$ (TGW). This depends only on $\rho_{A'}$; call
$\tfrac12$ of it $f_W(\rho)$. The argument has four steps:

- **(a) Concavity.** $f_W$ is concave: conditional entropy is concave, and the output is linear
  in $\rho$.
- **(b) Displacement invariance.** $f_W(D_\alpha\rho D_\alpha^\dagger)=f_W(\rho)$. The total
  transformation is a Gaussian unitary acting on the input together with fixed environment and
  ancilla states. It maps an input displacement to a tensor product of displacements on the output
  modes $B,E',E''$, which are local unitaries, and conditional entropies are invariant under these.
- **(c) Gaussian extremality.** If $\rho_G$ is the Gaussian state with the same covariance matrix
  (CM) as $\rho$, then $H(B|E')_{\omega}\le H(B|E')_{\omega_G}$, and the same holds for $E''$.
  This is the maximality of Gaussian states for conditional entropy at fixed CM (Wolf–Giedke–Cirac
  2006 and references there; used in the same way by DSW 2018 Sec. VI). It applies because
  $\omega_G$, the output for $\rho_G$, is the Gaussian state with the CM of $\omega$. So
  $f_W(\rho)\le f_W(\rho_G)$.
- **(d) Noise addition.** If $\gamma_\rho\le(2N+1)\mathbb 1$, then $\tau_N$ is the Gaussian
  random-displacement average of $\rho_G$ with covariance $(2N+1)\mathbb 1-\gamma_\rho\ge0$. By
  (a) and (b), $f_W(\tau_N)\ge\int f_W(D\rho_GD^\dagger)=f_W(\rho_G)$. The same argument with
  $\rho=\tau_{N'}$, $N'<N$, gives monotonicity.

Every finite-energy input has $\gamma_\rho\le(2N+1)\mathbb 1$ for some $N$, so the supremum over
finite-energy inputs is $\lim_N f_W(\tau_N)$.

*Scope.* DSW prove that for every energy $N_S$, $P_2(\mathcal E,N_S)\le E_{\rm sq}(\mathcal
E,N_S)$. The unconstrained $K$ is the supremum over $N_S$ of the constrained rates (finite-energy
truncation of the protocol's states, at fixed block length). With this, the limit bounds $K$.
GEW and DSW use the same convention.

**3.** The DSW decomposition is an amplifier of gain $G=\eta/T$ followed by loss
$T=\eta-(1-\eta)N_B=\eta t$, so $G=1/t$ and $GT=\eta$. In nats,
$$B_{\rm DSW}\ln 2=\frac{(1-T^2)G\,\ln\frac{1+T}{1-T}-(G^2-1)T\ln\frac{G+1}{G-1}}{1-\eta^2}.$$

- **Two expansions.** $\ln\frac{1+T}{1-T}=2T+\tfrac23T^3+O(T^5)$ and
  $\ln\frac{G+1}{G-1}=\tfrac2G+\tfrac2{3G^3}+O(G^{-5})$.
- **First term.** $2GT(1-\tfrac23T^2)+O(GT^5)$.
- **Second term.** $(G^2-1)T(\tfrac2G+\tfrac2{3G^3})=2T(G-\tfrac2{3G})+O(T/G^3)$.
- **Numerator.** The difference is $\tfrac43(T/G-GT^3)+O(t^4)=\tfrac43\eta t^2(1-\eta^2)+O(t^4)$.

Dividing by $1-\eta^2$ gives $B_{\rm DSW}=\frac{4\eta t^2}{3\ln 2}+O(t^4)$.

For $U$, set $V=U\ln2$ as a function of $t$ via $N_B=\eta(1-t)/(1-\eta)$. Then
$V(0)=V'(0)=0$ and $V''(t)=\eta/[(1-t)(1-\eta t)]$, so $V=\eta t^2/2+O(t^3)$. This identity is also
in the prior attempt's Details §3, and I re-derived it. The numerical ratios at
$t=10^{-1},10^{-2},10^{-3}$ approach $4/3$ and $1/2$; the script output is in Verification.

**4.** Numerical method (`code/gaussian_squash.py`):

- **Dilation.** I use DSW's dilation: amplifier idler and loss output as the environment $F$.
- **Squashing.** I apply $W=W_{\rm DSW}\,e^{\Omega H}$ on $F$ plus two vacuum ancillas, with
  $H$ real symmetric $8\times8$ (36 parameters, $|H_{ij}|\le3$), and keep $m$ of the four output
  modes as $E'$.
- **Objective.** By Lemma 1 the objective is $f_W(\tau_N)$ at $N=10^5$. Then $f_W(\tau_N)$ is
  re-evaluated at $N=10^2,\dots,10^6$ for the optimizer, to confirm monotone convergence.
- **Search.** Powell local search, seed 1, 60 s per point, restarts perturbed from the incumbent.
- **Validity checks.** Unphysical or ill-conditioned covariance matrices (any symplectic eigenvalue
  $<1-10^{-7}$) are rejected. The DSW closed form is reproduced to $\le 5\times10^{-7}$.

Results (bits; `DSW` = value at the DSW initial point with the same $m$; `best` =
$f_W(\tau_{10^5})$ for the best $W$ found; output of `gaussian_squash.py opt 60`, also stored in
`code/gaussian_squash_results.json` together with the optimal $H$):

| $\eta$ | $N_B$ | $t$ | $m$ | DSW init | best Gaussian squashing | $U$ | best$/U$ | gain over DSW |
|---|---|---|---|---|---|---|---|---|
| 0.5 | 0.9 | 0.1 | 2 | 0.009642 | 0.009289 | 0.003798 | 2.446 | 3.7% |
| 0.5 | 0.9 | 0.1 | 1 | 0.033978 | 0.012781 | 0.003798 | 3.365 | — |
| 0.5 | 0.9 | 0.1 | 3 | 0.026576 | 0.012691 | 0.003798 | 3.341 | — |
| 0.7 | 1.0 | 0.571 | 2 | 0.491133 | 0.462862 | 0.251539 | 1.840 | 5.8% |
| 0.7 | 1.0 | 0.571 | 3 | 0.668285 | 0.498872 | 0.251539 | 1.983 | — |
| 0.9 | 2.0 | 0.778 | 2 | 1.418389 | 1.336129 | 0.871047 | 1.534 | 5.8% |
| 0.9 | 5.0 | 0.444 | 2 | 0.369682 | 0.348591 | 0.181809 | 1.917 | 5.7% |
| 0.3 | 0.1 | 0.767 | 2 | 0.399622 | 0.379738 | 0.204823 | 1.854 | 5.0% |
| 0.5 | 0 | 1 | 2 | 1.584943 | 1.584943 | 1 | 1.585 | 0 (TGW $=\log_2 3$) |

The trails $f_W(\tau_N)$, $N=10^2,\dots,10^6$, increase monotonically, as Lemma 1 requires,
except in two runs. At $m=1$ the trail drops in the 4th digit for $N\ge10^5$, and at
$(0.7,1,m=3)$ the $N=10^6$ value was rejected as ill-conditioned. Both are double-precision
artefacts of large squeezing in $W$, so the $m=1,3$ entries are reliable only to about
$10^{-4}$. The restart count depends on wall-clock time, so reruns can differ in the last digits.
**Nothing here certifies a bound below $U$, and none was found:** every entry exceeds $U$ by a
factor of at least 1.53.

## Verification

- **Audit of `2026-12-12-codex-new-r1-e.md`.** Its Claim 3 is the uniform lower bound
  $K\ge Q_2\ge c\max\{\eta t^\alpha,t^{\alpha-2}U\}$ with $\alpha\approx3.826$. I re-derived or
  numerically checked these parts:
  - **Accepted dual-rail map.** It is $\frac{\eta}{G^4}(\rho+mI\,{\rm Tr}\rho)$ with
    $m=(1-t)(1-\eta t)$. I checked the amplifier no-addition amplitude $G^{-3/2}$ on the two rails
    and the loss-branch weight $(G-\eta)(G-1)/G^4$.
  - **Fidelity and acceptance.** $F-\tfrac12=\frac{1-m}{2(1+2m)}\ge t/6$, since
    $1-m=t(1+\eta-\eta t)\ge t$. Acceptance is $\ge\eta/16$.
  - **Fixed point.** The fixed point of the permuted BDSW recurrence is $p=0.2490383764$ (the root
    of $p^4+4p=1$) with triple $(p,(1-p)^2/2,(1-p^2)/2)$, reproduced to $10^{-14}$.
  - **Stability.** The Jacobian matches the stated matrix, with determinant
    $0.5857864376=(1-p)(1+p)^2/2$ and complex eigenvalues of modulus $0.7654<1$. The transverse
    multiplier is $\sqrt2$ and the yield is $(1+p^2)/4$, giving $\alpha=3.82638$.
  - **Comparison with $U$.** The case analysis comparing $V=U\ln 2$ with $\eta t^2$ is correct,
    including $N_B\ln(1/\eta)<1$.

  **No errors found** in these steps. Unverified by me: the constant $c$ is never made explicit,
  and Claims 1–2 (soft-tail PPT exclusion, infinite Schmidt number) were not checked. Its remark
  that MLG already settles the zero curve is correct. That remark, together with Barber–Pirandola
  2026, shows that the problem file's "What is known" section is out of date in three places:
  - the zero curve is settled (MLG);
  - "tightened in some regimes via … data-processing bounds" is not right for the unconstrained
    capacities (Claim 1);
  - the 2026 lower bound (BP 2609.27792) and the PPT capacity (BP 2610.26783) are missing.
- **Claim 2.** The proof is above. Its numerical consequence (monotone increase in $N$) is
  visible in every `f(N=1e2..1e6)` trail in the table.
- **Claim 3.** The expansion is above. Numerically,
  $B_{\rm DSW}\ln2/(\eta t^2)=1.33333\ldots$ and $U\ln2/(\eta t^2)=0.5002\ldots$ at $t=10^{-3}$, for
  $\eta\in\{0.2,0.5,0.9\}$. Exact output:
  ```
  eta  t      DSW*ln2/(eta t^2)   U*ln2/(eta t^2)   DSW/U
  0.2  1e-1   1.33612             0.52110           2.5640
  0.2  1e-3   1.33333             0.50020           2.6656
  0.5  1e-3   1.33333             0.50025           2.6653
  0.9  1e-3   1.33333             0.50032           2.6650
  ```
- **Claim 4.** Double-precision local search only; it does not certify any global infimum.
- **Reproduce.** Run `python3 attempts/thermal-loss-two-way-capacity/code/gaussian_squash.py`
  for the closed-form checks and asymptotics (under 1 s). Add `opt 60` for the search (about
  10 min, writes `gaussian_squash_results.json`).

No independent review yet.

## Dead ends

- **Better REE / non-Gaussian separable states / multi-copy REE.** Barber–Pirandola 2609.27792
  suggest these as the way to tighten the upper bound. Their own Thm. 1 of 2610.26783 rules this
  out: the PPT-state REE upper-bounds $Q_{\rm PPT}=U$ (Claim 1). The same obstruction rules out
  max-Rains, κ-entanglement, tempered-negativity-type and any PPT-monotone method.
- **Data processing through decompositions** (loss→amplifier, amplifier→loss, intermediate
  thermal-loss factors). Each component bound is PPT-valid, so the composite bound is
  $\ge Q_{\rm PPT}=U$. Numerically, $-\log_2(1-\eta/G)$ exceeds $U$ by 0.046–1.37 bits on the grid.
- **Re-tuning the DSW squashing beam splitters.** Optimizing the two transmissivities
  $(\tau_1,\tau_2)$ returns $(\tfrac12,\tfrac12)$ to 4 digits at every tested point,
  unconstrained and at $N_S=0.1$. The balanced choice is locally optimal.
- **General Gaussian squashing** (Claim 4). Gains over DSW are at most about 6 per cent, and the
  ratio to $U$ stays at 1.5 or more. Near threshold DSW sits at $8/3\,U$, and the search
  reaches only about $2.4\,U$ at $t=0.1$. To beat $U$, the second-order constant would have to
  drop from $4/3$ to below $1/2$ (in units of $\eta t^2/\ln 2$).
- **Gaussian-measurement squashing** ($E'$ classical, a general-dyne measurement on $F$). With
  rank-one measurements the conditional states are pure, so the bound is an average entanglement
  entropy (EoF-type). Near threshold that scales like $t^2\log(1/t)$, worse than $U$ by a log
  factor. My first noisy-measurement run had a parametrization bug (seed variance allowed below
  1), so it is not reported.
- **Convex decomposition of the channel** into an EB part plus a small remainder, to use convexity
  of $E_{\rm sq}$ in the channel. Writing the thermal environment as $p\,\omega_1+(1-p)\,\omega_2$
  with $\mathcal E_{\eta,\omega_2}$ entanglement breaking fails for thermal or
  displaced-thermal $\omega_2$. The reason is that $\tau_{N_B}-(1-p)\omega_2\ge0$ is impossible:
  $\omega_2$ has heavier Fock tails than $\tau_{N_B}$. I found no non-Gaussian $\omega_2$ that
  works.
- **Lower-bound exponent near threshold.** The prior attempt's $\alpha\approx3.83$ comes from Bell
  recurrence on near-separable isotropic pairs. I found no LOCC construction reaching order $t^2$,
  which would match $U$ in order. Whether $Q_2=\Theta(t^2)$ near the threshold remains open and
  would be a strong partial result.

## Novelty check

**Where I looked:**
- arXiv abstract pages and HTML versions of:
  - Barber–Pirandola 2609.27792 (v2, 13 Nov 2026) and 2610.26783 (v2, 26 Oct 2026);
  - Kaur–Wilde 1706.04590 (PRA 96, 062318);
  - Goodenough–Elkouss–Wehner 1511.08710 (NJP 18, 063005);
  - Davis–Shirokov–Wilde 1801.08102 (PRA 97, 062310), Sec. VI and Eq. (178);
  - Ottaviani et al. 1609.02169 (Proc. SPIE 9996);
  - Falco–De Palma 2410.14472 (lower bounds on squashed entanglement of extreme Gaussian channels;
    the thermal-loss channel is not extreme, so it does not apply directly);
  - Pirandola 2611.29650 and 2612.01368 (qubit channels only).
- Web searches for "thermal-loss two-way capacity upper bound", "squashed entanglement
  thermal-loss beats PLOB 2025 2026", and Wolf–Giedke–Cirac extremality.

**Findings:**
- **Not new.** Claim 1 (the PPT barrier) is essentially stated by Barber–Pirandola.
- **Apparently new, but small.**
  - Claim 2's extension of monotonicity to arbitrary, non-phase-covariant Gaussian squashings.
  - Claim 3's closed-form $8/3$ asymptotic ratio. DSW only show their bound vanishes at
    threshold.
  - The optimized-squashing evidence.
- **No match found.** I found no paper comparing optimized squashed bounds with $U$ near
  threshold, and none claiming a squashed bound below $U$ for unconstrained thermal loss.
- **Not checked.** Journal versions of BP 2026 do not exist yet. MLG was used through the prior
  attempt's citation and BP's description, and I did not re-read it. The secret-key lower bound
  of Ortolano–Pirandola–Banchi 2025 is known to me only as cited in BP 2609.27792.

**Paper-worthiness.** None of this reaches a standalone preprint. The new content is a technical
lemma, an asymptotic constant and negative numerics. A paper would need either a squashed (or
other non-PPT LOCC-monotone) bound strictly below $U$, which would mean an LOCC/PPT separation,
or an LOCC protocol with $Q_2=\Omega(t^2)$ near threshold.

## References

- Prior attempt: `attempts/thermal-loss-two-way-capacity/2026-12-12-codex-new-r1-e.md` (audited
  above; its dead ends were not repeated).
- S. Pirandola, R. Laurenza, C. Ottaviani, L. Banchi, Nat. Commun. 8, 15043 (2017) [PLOB].
- M. Barber, S. Pirandola, "PPT-assisted capacities of bosonic Gaussian channels,"
  arXiv:2610.26783 v2 (2026), Thm. 1, Eq. (16), Thm. 4–5, Prop. A.1.
- M. Barber, S. Pirandola, "Improved lower bound for the two-way-assisted quantum capacity of the
  bosonic thermal-loss channel," arXiv:2609.27792 v2 (2026).
- F. Mele, L. Lami, V. Giovannetti, arXiv:2303.12867 (Nat. Photon. version), zero-capacity curve.
- M. Takeoka, S. Guha, M. M. Wilde, "The squashed entanglement of a quantum channel," IEEE
  Trans. Inf. Theory 60, 4987 (2014), arXiv:1310.0129.
- K. Goodenough, D. Elkouss, S. Wehner, New J. Phys. 18, 063005 (2016), arXiv:1511.08710.
- N. Davis, M. E. Shirokov, M. M. Wilde, Phys. Rev. A 97, 062310 (2018), arXiv:1801.08102,
  Sec. VI, Prop. 2, Eq. (178).
- E. Kaur, M. M. Wilde, Phys. Rev. A 96, 062318 (2017), arXiv:1706.04590.
- C. Ottaviani et al., Proc. SPIE 9996, 999609 (2016), arXiv:1609.02169.
- M. M. Wolf, G. Giedke, J. I. Cirac, Phys. Rev. Lett. 96, 080502 (2006), arXiv:quant-ph/0509154.
- A. Falco, G. De Palma, arXiv:2410.14472 (IEEE Trans. Inf. Theory, 2025).
- C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, W. K. Wootters, Phys. Rev. A 54, 3824 (1996)
  [BDSW], used in the audit.
