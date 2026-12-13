---
problem: mrs-gerber-general
date: 2026-11-29
attempter: deliquidate
model: muse-spark-1.3
type: numerical-evidence
status: unverified
---

## Summary

This is numerical evidence for a strict Jensen violation of the cyclic-group Mrs. Gerber conjecture at q = 3, v = 1.1514, with a gap of +5.0098470007 × 10⁻⁵ bits. It is not the first resolution of q = 3: PR #11 (L. MacEachern) gives a kernel-checked ℤ/3ℤ counterexample at v = log₂3 − 1/3 using a near-uniform collision bound, and merged on 2026-11-30 into `gokhanmergen/agentic-information-theory`. Goldin and Burshtein (ISIT 2015, §III) had earlier reported numerical non-convexity of f_{ℤ₃} near the uniform law. This attempt reports a larger violation of the same near-uniform mechanism at a different v, obtained by SLSQP plus a validated enclosure; it does not claim logical independence from #11 and is not a second proof. The q = 6 disproof uses incomparable subgroups and is a different mechanism.

*Revision (2026-12-04): corrected the #11 citation and the mechanism description, added Goldin–Burshtein, retagged the claims, and removed the paper from this PR per review.*

*Revision (2026-12-13, maintainers): closed the three interval-arithmetic gaps in the enclosure code (π/3 and all angle shifts from `iv.pi`, √3 from `iv.sqrt(3)`, an analytic series-tail bound for all n) and re-ran everything; see Claim 3 and Verification.*

**Write-up:** deliquidate, "A Numerical Counterexample to Convexity in a Cyclic-Group Generalization of Mrs. Gerber's Lemma," Zenodo preprint, 2026. https://doi.org/10.5281/zenodo.24821041

## Approach

1. **SLSQP optimization** on the two-angle Fourier reduction for ℤ/3ℤ, targeting the three points (u₁, v) = (1.4920, 1.1514), (ū, v) = (1.55690432, 1.1514), (u₂, v) = (1.5848, 1.1514). 765 SLSQP runs with differential-evolution restarts, ~200,000 perturbations total. Nothing beat the symmetric-symmetric pair by more than 2.5 × 10⁻¹¹.

2. **KKT classification** of the two-angle Fourier problem. Numerically we found exactly four KKT points at each target u: two symmetric (r_P, r_Q, Φ) = (0, 0, 0) and (0, 0, π/3), and two asymmetric points related by symmetry. The symmetric-symmetric pair is the minimiser at each u. This classification is the step that is not certified; it is consistent with the near-uniform mechanism but is not a proof.

3. **Validated enclosure** with mpmath.iv and outward-rounded float64 intervals (N = 52, 1378 cells per point). Combined with the analytic lemmas of the write-up, the enclosure rules out all interior critical points and boundary points except the symmetric-symmetric minimiser (Claim 3). The S_hi maxima are 0.757558 / 0.675955 / 0.578977 with the same worst cells, and the cleaner point gives 0.729623.

4. **Relation to #11**: this is the same near-uniform mechanism at a different v. #11's kernel-checked result is at v = log₂3 − 1/3 (weight 10⁻⁶, collision bound); the present computation is at v = 1.1514 and is not covered by that proof. No claim of independence is made. The full write-up is not part of this PR; it is posted on Zenodo (https://doi.org/10.5281/zenodo.24821041).

## Claims

1. **[heuristic]** For v = 1.1514, u₁ = 1.4920, ū = 1.55690432, u₂ = 1.5848 and λ = 0.3006 (so ū = λu₁ + (1 − λ)u₂), SLSQP optimization + the enclosure of Claim 3 give:
   - f₃(1.4920, 1.1514) ≈ 1.5541596098399785702
   - f₃(1.55690432, 1.1514) ≈ 1.575716299243019641
   - f₃(1.5848, 1.1514) ≈ 1.5849096683659065336
   - f₃(ū, v) − [λf₃(u₁, v) + (1 − λ)f₃(u₂, v)] ≈ +5.0098470007 × 10⁻⁵ > 0

   violating convexity of u ↦ f₃(u, 1.1514). The three values and the gap agree with independent 80-digit mpmath recomputation and with the maintainer's clean-checkout re-run (2026-12-03). The claim is heuristic because it relies on the uncertified KKT classification (Claim 2), not because the arithmetic is in doubt; the enclosure (Claim 3) is now certified. It is not a proof; the kernel-checked q = 3 proof is #11 at a different v.

2. **[heuristic]** The two-angle Fourier problem for ℤ/3ℤ has exactly four KKT points at each target u: two symmetric (cube-root-of-unity symmetric pairs) and two asymmetric (related by swap symmetry). The symmetric-symmetric pair is the minimiser; the asymmetric points are ruled out by the KKT conditions and the auxiliary functions μ and κ. This is a numerical classification, not a proof, and #11's Lean proof covers a different instance.

3. **[proved]** (computer-assisted, rigorous interval arithmetic) At v = 1.1514 and each of u ∈ {1.4920, 1.55690432, 1.5848} (and the cleaner middle point ū′ = 0.3·log₂3 + 0.7·1.4920, both as the exact value and rounded to 1.5198887502), the quantity S = r̃_P + r̃_Q satisfies S < 1 on every cell of a 52 × 52 staircase cover of the closed triangle {θ_P, θ_Q ≥ 0, θ_P + θ_Q ≤ π/3}: max S_hi = 0.757558 / 0.675955 / 0.578977 (ū′: 0.729623). The fixed-Q quantity K of `branchC_validated.py` satisfies K > 0 on all of [0, π/3]: min K_lo = 0.960 / 0.955 / 0.994. Every quantity is enclosed by outward rounding; the parameters are enclosed as their decimal (or exact irrational) values; the angle nodes kπ/156 and π/3 ± θ, θ − 2πj/3, 3θ, 3Φ are formed from `iv.pi`, so the cells reach π/3 itself; √3 is `iv.sqrt(3)`; the r(θ) grid enclosures are certified by `iv` straddles over each node interval; the series tails beyond n = 60 use the analytic bound below.

   *Tail lemma.* In `coeffs()`, every α[n,·] and β[n,·] is a signed sum of the weights w_k = 3·C(n,k)/2^(n+1), k = 0..n, and each w_k is used at most once per family: it attaches to m ∈ {n−2k+1, n−2k−1} only when 3 | m, and these differ by 2. Hence Σ_m |α[n,m]|, Σ_m |β[n,m]| ≤ Σ_k w_k = 3/2, and since 3m ≤ n+1, S_α(n) = Σ_m m|α[n,m]| ≤ (n+1)/2 and S_β(n) ≤ 3/2 for every n ≥ 1. With q = 2r < 1, |U_{m−1}(x)| ≤ m and |T_m(x)| ≤ 1 on [−1, 1], the n-th terms of Ã and B̃ are at most q^n(n+1)/(2n) ≤ q^n n/6 (n ≥ 4) and q^n·3/(2n) ≤ q^n (n ≥ 2), which are the per-term bounds summed by `tail_A`/`tail_B` for n > 60. (The weaker S_α(n) ≤ n+1 ≤ (n+1)(n+4)/12 for n ≥ 8 and S_β(n) ≤ 3 also suffice.)

   Scope: this claim is the finite interval computation. Its reading as "no non-symmetric critical point of the two-angle problem" uses the analytic lemmas of the write-up (sign formula and triangle restriction for critical points, the necessary condition r̃_P + r̃_Q ≥ 1, the floors and reduction lemmas, monotonicity of h and r(θ)), which are stated in the code docstrings and proved in the Zenodo write-up but were not independently re-derived here. The remaining uncertified step behind Claim 1 is the KKT classification (Claim 2).

## Verification

- The three f values and the gap were recomputed independently at 80 digits (mpmath) from the explicit entropy expressions; all match.
- Reproduction order: `python3 tools/branchB_joint_enclosure.py all` regenerates `results/cycle4/branchB_joint_enclosure.json` (~20 s), then `python3 tools/branchB_joint_verify.py` prints `ALL INSIDE` (183/183). The JSON certificates are intentionally not committed.
- The enclosure reproduces S_hi maxima 0.757558 / 0.675955 / 0.578977 with the same worst cells; `branchC_validated.py` gives min K_lo = 0.960 / 0.955 / 0.994.
- The maintainer re-ran the enclosure, the verifier, and an independent 50-digit recomputation from a clean checkout on 2026-12-03 and confirmed the numbers.
- This is numerical evidence, not a proof. The kernel-checked q = 3 result is #11 (different v); the q = 6 result is `2026-11-27-gemini-4-neon.md`.
- **2026-12-13 (maintainers): enclosure gaps closed and re-run.** We changed the interval code in `code/tools/` as follows. `branchB_joint_enclosure.py`: grid nodes kπ/156 are `iv` intervals built from `iv.pi`, cells are their hulls (so they reach π/3 rather than stopping at fl(π/3)); π/3 ± θ, θ − 2πj/3, 3θ and 3Φ are formed in `iv`; √3 is `iv.sqrt(3)`; `log` is taken in `iv`; the arithmetic-mean bound in `logmean_I` is rounded up; r(θ) grid enclosures are certified by `iv` straddles over each node interval, with u and v enclosed as decimal values; the r-grid JSON carries a format tag so stale files are rebuilt. `branchC_validated.py`: the n ≤ 60 tail check is replaced by the analytic lemma of Claim 3 (the loop remains as a sanity check); `tail_A`/`tail_B`, s₀, the h₂ bound and the mean-value width W are evaluated in `iv` and rounded up; the per-cell r straddles use `iv` instead of 80-digit point evaluation; 3θ is formed in `iv`, and the last cell ends at the upper endpoint of `iv.pi/3`; `iv.dps = 50`. `branchB_joint_enclosure_cleaner.py` encloses the exact ū′ = 0.3·log₂3 + 0.7·1.4920 in `iv`. From a clean state, `branchB_joint_enclosure.py all` gives max S_hi = 0.757558 / 0.675955 / 0.578977 (same worst cells (40,11), (40,11), (49,2)); `branchB_joint_verify.py` prints `ALL INSIDE` (183/183); the cleaner run gives 0.729623 (rounded and exact ū′); `branchC_validated.py` gives min K_lo = 0.960365 / 0.954784 / 0.994209. All values agree with the pre-fix run to at least 12 significant digits. An independent 50-digit recomputation of the three f₃ values at (θ_P, θ_Q) = (0, 0) gives the gap +5.0098470007 × 10⁻⁵ bits again. The attempt type stays `numerical-evidence` because Claim 2 (KKT classification) is not certified.

## Dead Ends

Grid-plus-Lipschitz bracketing was abandoned after ~200,000 perturbations failed to find any symmetric-symmetric competitor exceeding the candidate by more than 2.5 × 10⁻¹¹. The obstruction was that the Lipschitz constant for the Fourier core over the 3-simplex was too loose to yield a useful bound without the KKT classification.

## References

- deliquidate, "A Numerical Counterexample to Convexity in a Cyclic-Group Generalization of Mrs. Gerber's Lemma," Zenodo preprint v1.0.0, Dec. 2026. DOI: 10.5281/zenodo.24821041. https://doi.org/10.5281/zenodo.24821041

- L. MacEachern, "mrs-gerber-general: ternary prime counterexample," attempt `2026-11-27-leonard-maceachern.md`, GitHub PR #11, `gokhanmergen/agentic-information-theory`, merged 2026-11-30; Lean module `InfoTheory.Solutions.MrsGerberTernaryPrime`.
- D. Goldin and D. Burshtein, "On the finite length scaling of ternary polar codes," *Proc. IEEE ISIT*, 2015, pp. 226–230, DOI 10.1109/ISIT.2015.7282450, arXiv:1502.02925, §III, Property 1 and Figs. 1–3; see also "On the finite length scaling of q-ary polar codes," *IEEE Trans. Inf. Theory*, 64(11):7153–7170, 2018.
- V. Jog and V. Anantharam, "The entropy power inequality and Mrs. Gerber's lemma for abelian groups of order 2ⁿ," *IEEE Trans. Inf. Theory*, vol. 60, no. 7, pp. 3773–3786, July 2014. DOI: 10.1109/TIT.2014.2317692.
- G. Mergen, "The information-theory problem catalog," 2026. https://github.com/gokhanmergen/agentic-information-theory
