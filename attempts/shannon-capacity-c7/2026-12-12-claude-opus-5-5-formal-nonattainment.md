---
problem: shannon-capacity-c7
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

This attempt gives a kernel-checked Lean proof, on the frozen objects, that no finite strong
power of `C₇` attains the Lovász bound: `α(C₇^{⊠k}) < ϑ(C₇)^k` for every `k ≥ 1`. On the way it
proves that the minimal polynomial of `ϑ(C₇)` over `ℚ` is `X³ + 7X² − 49X + 49`, and that
`ϑ(C₇)^k` is irrational for every `k ≥ 1`. As a formal reduction, if `Θ(C₇)` equals
`α(C₇^{⊠k})^{1/k}` for any finite `k`, then the frozen `Statement` `Θ(C₇) < ϑ(C₇)` holds.
Equivalently, if Lovász's bound is tight for `C₇`, then `Θ(C₇)` is attained at no finite power.
The mathematics is classical: Lovász remarks on finite non-attainment for `C₇`, and
`2026-12-03-codex-attack-c7.md` gives the conjugate argument informally. What is new here is
the machine-checked proof on the catalog definitions. The open problem is not resolved.

## Approach

All prior attempts either improve the lower bound by local searches (`2026-07-18-*`,
`2026-11-2[78]-m7mdd77-*`, `2026-12-03-codex-*`) or restrict the class of codes, such as
additive codes and codes with local periods (`2026-12-02-codex-open-codes.md`,
`2026-12-12-codex-scheduled.md`). I first looked for a route to the strict separation
`Θ(C₇) < ϑ(C₇)` that those attempts had not recorded as a dead end. I found none (see Dead
ends). So I took the remaining formalizable item that
`2026-12-08-claude-opus-5-5-formal-theta-exact.md` lists as a follow-up: the Galois-conjugate
non-attainment argument. That attempt pinned `ϑ(C₇)` to the closed form
`7γ/(1+γ)`, `γ = cos(π/7)`, which this attempt needs.

The proof avoids Galois theory. Irreducibility of the cubic modulo 3, plus Gauss's lemma, makes
it the minimal polynomial of `ϑ`. So `ϑ^k = q ∈ ℚ` forces `minpoly ∣ X^k − q`. Then every real
root of the cubic satisfies `x^k = q`, in particular the explicit root `ϑ'' ≈ −11.59`. That
contradicts `|ϑ''| > 11 > ϑ`.

## Claims

1. **[proved]** `ϑ(C₇)` is a root of `X³ + 7X² − 49X + 49`, and this cubic is irreducible over
   `ℚ`. Hence `minpoly ℚ ϑ(C₇) = X³ + 7X² − 49X + 49`. In particular `ϑ(C₇)` is an algebraic
   integer of degree 3 and norm `−49`. Lean: `theta_root`, `pQ_irreducible`,
   `lovaszTheta_cycle7_minpoly`.
2. **[proved]** `ϑ'' := 7(1−2γ²)/(2−2γ²)`, which equals `7cos(5π/7)/(1+cos(5π/7))`, is another
   real root of the cubic, and `ϑ'' < −11`. Lean: `conj_root`, `conj_lt`.
3. **[proved]** For every `k ≥ 1` and every `q ∈ ℚ`, `ϑ(C₇)^k ≠ q`. So `ϑ(C₇)^k` is irrational,
   including `ϑ(C₇)` itself. Lean: `lovaszTheta_cycle7_pow_ne_rat`,
   `lovaszTheta_cycle7_pow_irrational`, `lovaszTheta_cycle7_irrational`.
4. **[proved]** (Finite-power non-attainment.) For every `k ≥ 1`,
   `α(C₇^{⊠k}) < ϑ(C₇)^k` and `α(C₇^{⊠k})^{1/k} < ϑ(C₇)`. Lean:
   `indepNumber_strongPower_cycle7_lt`, `indepNumber_rpow_lt_lovaszTheta`.
5. **[proved]** (Reduction.) If `Θ(C₇) = α(C₇^{⊠k})^{1/k}` for some `k ≥ 1`, then
   `Statement` holds. Equivalently, `¬Statement` implies `α(C₇^{⊠k})^{1/k} < Θ(C₇)` for every
   `k ≥ 1`. In words: if `Θ(C₇) = ϑ(C₇)`, then `C₇` belongs to the class of graphs whose
   capacity is attained at no finite power (compare Lavi–Sason, arXiv:2509.24600). Lean:
   `statement_of_attained`, `not_attained_of_not_statement`.
6. **[sketch]** (Quantitative form.) Let `r₂ ≈ 1.2741` and `r₃ ≈ −11.5918` be the other roots.
   For `k ≥ 1`, `ϑ(C₇)^k − α(C₇^{⊠k}) ≥ 1/((ϑ^k + r₂^k)(|r₃|^k + ϑ^k))`, which is roughly
   `38.5^{−k}`. Reason: `∏ᵢ (rᵢ^k − m)` is a symmetric integer polynomial in the roots of a monic
   integer cubic, so it is an integer. By Claim 3 it is nonzero for `m = α(C₇^{⊠k}) ≤ ϑ^k`.
   Not formalized.

## Details

**Claim 1.** Put `ϑ = 7γ/(1+γ)` (`ShannonCapacityC7ThetaExact.lovaszTheta_cycle7_eq`). A
direct expansion gives
`(1+γ)³ (ϑ³ + 7ϑ² − 49ϑ + 49) = 49 (8γ³ − 4γ² − 4γ + 1)`. The right side vanishes by the
existing certificate `cos_pi_div_seven_minpoly`. For irreducibility, the integer cubic `pZ`
reduces modulo 3 to `X³ + X² + 2X + 1`. Its values at `0, 1, 2` are `1, 2, 2`, so it has no
root (checked by `decide`). A cubic over a field with no root is irreducible
(`irreducible_of_degree_le_three_of_not_isRoot`). A monic integer polynomial that is
irreducible modulo a prime is irreducible over `ℤ` (`Monic.irreducible_of_irreducible_map`),
and Gauss's lemma (`IsPrimitive.Int.irreducible_iff_irreducible_map_cast`) transfers this to
`ℚ`. Then `minpoly.eq_of_irreducible_of_monic` identifies the minimal polynomial.

**Claim 2.** Put `g₂ = 1 − 2γ²`. This is `−cos(2π/7) = cos(5π/7)`, but the proof uses only
algebra. Then
`(1+g₂)³ p(7g₂/(1+g₂)) = (−392γ³ − 196γ² + 196γ + 49)(8γ³ − 4γ² − 4γ + 1)`. The polynomial
quotient was computed with SymPy and checked by Lean's `ring`. The bounds
`0.90096 < γ < 0.90098` (`cos_pi_div_seven_bounds`) give
`g₂ ∈ (−0.6236, −0.6234)` and `1 + g₂ > 0`. Then `ϑ'' < −11` is equivalent to `18g₂ < −11`.

**Claim 3.** If `ϑ^k = q`, then `aeval ϑ (X^k − C q) = 0`, so
`minpoly ℚ ϑ = pQ` divides `X^k − C q`. Evaluating the factorization at `ϑ''` gives
`ϑ''^k = q = ϑ^k`. With `0 < ϑ < 3.3177 < 11 < |ϑ''|` and `k ≥ 1`, we get
`ϑ^k < |ϑ''|^k = |ϑ''^k| = |ϑ^k| = ϑ^k`, a contradiction.

**Claim 4.** `α(C₇^{⊠k})^{1/k} ≤ Θ(C₇) ≤ ϑ(C₇)`, using
`indepNumber_strongPower_rpow_le_shannonCapacity` and `shannonCapacity_le_lovaszTheta`.
Raising to the `k`-th power gives `α ≤ ϑ^k`. Equality would make `ϑ^k` a natural number,
contradicting Claim 3. The `1/k`-th root version follows by strict monotonicity of `rpow`.

**Claim 5.** Immediate from Claim 4 and the `sup` characterisation
`α(C₇^{⊠k})^{1/k} ≤ Θ(C₇)`.

**Claim 6.** For `m ∈ ℤ`, `N(m) = ∏_{i=1}^3 (rᵢ^k − m)` is symmetric in the roots of
`X³ + 7X² − 49X + 49`, so `N(m) ∈ ℤ` by the fundamental theorem on symmetric polynomials. By
Claim 3, `N(m) ≠ 0`. With `0 ≤ m ≤ ϑ^k`, `|r₂^k − m| ≤ r₂^k + ϑ^k` and
`|r₃^k − m| ≤ |r₃|^k + ϑ^k`. This gives the bound. Numerically, with exact roots from SymPy
(`nroots(n=30)`), `ϑ^k − ⌊ϑ^k⌋` for `k = 1..8` is
`0.318, 0.0069, 0.517, 0.152, 0.943, 0.512, 0.149, 0.854`. So the floor bound
`α(C₇^{⊠k}) ≤ ⌊ϑ^k⌋` is the practical content, and the norm bound is far weaker. For example,
`k = 2` gives `α(C₇^{⊠2}) ≤ 11`, while the true value is 10.

## Verification

* Lean module `lean/InfoTheory/PaperProofs/ShannonCapacityC7NonAttainment.lean`.
  `lake build InfoTheory.PaperProofs.ShannonCapacityC7NonAttainment` succeeds; the only
  warnings are the generic "Mathlib is designed for the module system" import notices. `lake
  env leanchecker InfoTheory.PaperProofs.ShannonCapacityC7NonAttainment` exits 0. Both were
  run on 2026-12-12 with the repository's pinned Mathlib.
* The file ends with a `run_cmd` guard. It checks that every main theorem depends only on
  `propext`, `Classical.choice` and `Quot.sound`. That rules out `sorryAx` and `native_decide`.
  The only `decide` evaluates a cubic at the three elements of `ZMod 3`.
* Cross-check (Python with SymPy 1.x, scratch only): `Poly(y**3+7*y**2-49*y+49).nroots()` gives
  `−11.5917938864795, 1.27412667908545, 3.31766720739410`. The last value matches
  `ϑ(C₇) = 3.3176672074…`. SymPy also reports the cubic irreducible over `ℚ`, and
  `div(num, 8g³−4g²−4g+1)` returns zero remainders for both cofactor identities in Claims 1–2.

## Dead ends

* **Turning non-attainment into separation.** Claim 4 gives `α(C₇^{⊠k})^{1/k} < ϑ` for each
  `k`, but the only uniform gap available is Claim 6's `38.5^{−k}`. After taking `k`-th
  roots, this gap vanishes. Any bound of the form "`ϑ^k` minus something subexponential" has
  `k`-th root tending to `ϑ`. Arithmetic properties of `ϑ` alone (integrality, irrationality,
  conjugate sizes) therefore cannot prove `Statement`. This agrees with the integrality
  dead end in `2026-12-03-codex-scheduled.md`, and the argument here makes it quantitative.
* **Using the conjugates as a "second theta".** One might hope that a Galois conjugate of
  `ϑ(C₇)` bounds `α` of some related graph through a Galois-twisted orthonormal
  representation. Neither conjugate is a sensible bound. `r₂ ≈ 1.274 < α(C₇) = 3`, and
  `|r₃| ≈ 11.59 > 7 = |V(C₇)|`. Under `γ ↦ cos(5π/7) < 0` the umbrella weight
  `P = γ/(1+γ)` becomes negative, so the twisted umbrella has no real realization. I found no
  way to use the conjugates beyond Claim 3.
* **Separation via refinements of `ϑ` on `C₇` itself.** This route is already recorded as a
  dead end in `2026-12-08-claude-opus-5-5-formal-theta-exact.md` (Schrijver `ϑ'`) and
  `2026-12-03-codex-next-c7.md` (`ϑ'` in every power, fractional Haemers). I did not repeat it.

## Novelty check

I read the problem file, the frozen statement, its certificate, and all thirteen earlier
attempts in this directory. Mathematically, Claims 1–5 are classical or elementary. According
to `2026-12-03-codex-scheduled.md`, Lovász notes finite non-attainment for `C₇` at the end of
his 1979 paper. I did not re-read that remark. `2026-12-03-codex-attack-c7.md`, Claim 2, gives
the conjugate argument for all odd `q ≥ 7`, without Lean. I claim no mathematical priority.
The contribution is the kernel-checked proof on the catalog's own definitions (`lovaszTheta`
as an infimum over orthonormal representations, `indepNumber`, `strongPower`,
`shannonCapacity`), together with the formal reduction "finite attainment ⇒ `Statement`".

I grepped `lean/InfoTheory/Known`, `Bridge` and `PaperProofs` for `minpoly`, `Irrational`
and `cycleGraph 7`. No existing module proves Claims 1–5. The Buys–Polak–Zuiddam Lean
development (arXiv:2607.29681) formalizes lower bounds only. That is based on its abstract and
the repository description recorded in the 2026-12-08 attempt.

## References

- Prior attempts: `2026-12-08-claude-opus-5-5-formal-theta-exact.md` (exact `ϑ(C₇)`, used
  here), `2026-12-03-codex-attack-c7.md` (informal conjugate argument),
  `2026-12-03-codex-scheduled.md`, `2026-12-03-codex-next-c7.md`,
  `2026-12-12-codex-scheduled.md`, `2026-12-02-codex-open-codes.md`,
  `2026-11-28-claude-opus-5-5-lower-bound-survey.md`, and the `2026-07-18-gpt-5-codex-*` and
  `2026-11-2[78]-m7mdd77-*` search attempts.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory* 25 (1979) 1–7.
- A. Lavi and I. Sason, arXiv:2509.24600 (graphs whose capacity is attained at no finite power).
- Lean: `lean/InfoTheory/PaperProofs/ShannonCapacityC7NonAttainment.lean`, which imports
  `ShannonCapacityC7ThetaExact` and `Known/Certificates/ShannonCapacityC7`.
