import InfoTheory.PaperProofs.ShannonCapacityC7ThetaExact
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational

/-!
# `ϑ(C₇)` is never attained by a finite strong power of `C₇`

On the frozen objects `indepNumber`, `strongPower`, `shannonCapacity`, `lovaszTheta` and
`cycleGraph 7`:

* `lovaszTheta_cycle7_minpoly` — `ϑ(C₇)` is an algebraic integer of degree three with minimal
  polynomial `X³ + 7X² − 49X + 49` over `ℚ`. Irreducibility is checked modulo `3` and lifted by
  Gauss's lemma.
* `conj_root` — the real number `ϑ'' = 7(1 − 2γ²)/(2 − 2γ²) ≈ −11.59`, `γ = cos(π/7)`, is
  another root of that polynomial (it is `7 cos(5π/7)/(1 + cos(5π/7))`).
* `lovaszTheta_cycle7_pow_ne_rat`, `lovaszTheta_cycle7_pow_irrational` — for `k ≥ 1`,
  `ϑ(C₇)^k` is irrational. If `ϑ^k = q ∈ ℚ` then the minimal polynomial divides `X^k − q`, so
  also `ϑ''^k = q`; but `|ϑ''| > 11 > ϑ`.
* `indepNumber_strongPower_cycle7_lt` — `α(C₇^{⊠k}) < ϑ(C₇)^k` for every `k ≥ 1`
  (Lovász 1979 remarks this for `C₇`; this is a formal proof on the frozen definitions).
* `statement_of_attained` — if `Θ(C₇) = α(C₇^{⊠k})^{1/k}` for some `k ≥ 1`, the frozen
  `Statement` `Θ(C₇) < ϑ(C₇)` holds. Equivalently (`not_attained_of_not_statement`), if Lovász's
  bound is tight for `C₇` then `Θ(C₇)` is attained at no finite power.
-/

open Polynomial

namespace InfoTheory.PaperProofs.ShannonCapacityC7NonAttainment

open InfoTheory InfoTheory.Known

/-- The integer cubic `X³ + 7X² − 49X + 49`. -/
noncomputable def pZ : ℤ[X] := X ^ 3 + 7 * X ^ 2 - 49 * X + 49

/-- The same cubic over `ℚ`. -/
noncomputable def pQ : ℚ[X] := X ^ 3 + 7 * X ^ 2 - 49 * X + 49

theorem pZ_natDegree : pZ.natDegree = 3 := by
  unfold pZ; compute_degree!

theorem pZ_monic : pZ.Monic := by
  unfold pZ; monicity!

theorem pQ_monic : pQ.Monic := by
  unfold pQ; monicity!

theorem pZ_map_rat : pZ.map (Int.castRingHom ℚ) = pQ := by
  simp [pZ, pQ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Modulo `3` the cubic has no root, hence is irreducible. -/
theorem pZ_map_three_irreducible : Irreducible (pZ.map (Int.castRingHom (ZMod 3))) := by
  have hmap : pZ.map (Int.castRingHom (ZMod 3)) =
      (X ^ 3 + 7 * X ^ 2 - 49 * X + 49 : (ZMod 3)[X]) := by
    simp [pZ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]
  rw [hmap]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 3 + 7 * X ^ 2 - 49 * X + 49 : (ZMod 3)[X]).natDegree = 3 := by
      compute_degree!
    rw [this]; decide
  · intro x
    simp only [IsRoot.def, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    revert x
    decide

theorem pZ_irreducible : Irreducible pZ :=
  Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) pZ pZ_monic
    pZ_map_three_irreducible

theorem pQ_irreducible : Irreducible pQ := by
  rw [← pZ_map_rat]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast pZ_monic.isPrimitive).1
    pZ_irreducible

theorem aeval_pQ (x : ℝ) : aeval x pQ = x ^ 3 + 7 * x ^ 2 - 49 * x + 49 := by
  simp [pQ, map_ofNat]

/-- `γ = cos(π/7)`. -/
noncomputable abbrev γ : ℝ := Real.cos (Real.pi / 7)

theorem γ_cubic : 8 * γ ^ 3 - 4 * γ ^ 2 - 4 * γ + 1 = 0 :=
  Certificates.ShannonCapacityC7.cos_pi_div_seven_minpoly

theorem γ_bounds : (90096 / 100000 : ℝ) < γ ∧ γ < 90098 / 100000 :=
  ShannonCapacityC7ThetaExact.cos_pi_div_seven_bounds

/-- `ϑ(C₇)` is a root of `X³ + 7X² − 49X + 49`. -/
theorem theta_root : aeval (lovaszTheta (cycleGraph 7)) pQ = 0 := by
  rw [aeval_pQ, ShannonCapacityC7ThetaExact.lovaszTheta_cycle7_eq]
  have hpos : (0 : ℝ) < 1 + γ := by linarith [γ_bounds.1]
  have hne : (1 + γ) ≠ 0 := hpos.ne'
  have key : (1 + γ) ^ 3 * ((7 * γ / (1 + γ)) ^ 3 + 7 * (7 * γ / (1 + γ)) ^ 2
      - 49 * (7 * γ / (1 + γ)) + 49) = 49 * (8 * γ ^ 3 - 4 * γ ^ 2 - 4 * γ + 1) := by
    field_simp; ring
  rw [γ_cubic, mul_zero] at key
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (pow_ne_zero _ hne)
  · exact h

/-- **Minimal polynomial**: `minpoly ℚ ϑ(C₇) = X³ + 7X² − 49X + 49`. -/
theorem lovaszTheta_cycle7_minpoly :
    minpoly ℚ (lovaszTheta (cycleGraph 7)) = X ^ 3 + 7 * X ^ 2 - 49 * X + 49 :=
  (minpoly.eq_of_irreducible_of_monic pQ_irreducible theta_root pQ_monic).symm

/-- The conjugate `ϑ'' = 7(1 − 2γ²)/(2 − 2γ²) = 7 cos(5π/7)/(1 + cos(5π/7)) ≈ −11.59`. -/
noncomputable def thetaConj : ℝ := 7 * (1 - 2 * γ ^ 2) / (1 + (1 - 2 * γ ^ 2))

theorem conj_root : aeval thetaConj pQ = 0 := by
  rw [aeval_pQ, thetaConj]
  obtain ⟨h1, h2⟩ := γ_bounds
  have hpos : (0 : ℝ) < 1 + (1 - 2 * γ ^ 2) := by nlinarith
  have hne := hpos.ne'
  set g2 := 1 - 2 * γ ^ 2 with hg2
  have key : (1 + g2) ^ 3 * ((7 * g2 / (1 + g2)) ^ 3 + 7 * (7 * g2 / (1 + g2)) ^ 2
      - 49 * (7 * g2 / (1 + g2)) + 49) =
        (-392 * γ ^ 3 - 196 * γ ^ 2 + 196 * γ + 49) * (8 * γ ^ 3 - 4 * γ ^ 2 - 4 * γ + 1) := by
    field_simp; rw [hg2]; ring
  rw [γ_cubic, mul_zero] at key
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (pow_ne_zero _ hne)
  · exact h

theorem conj_lt : thetaConj < -11 := by
  obtain ⟨h1, h2⟩ := γ_bounds
  have hpos : (0 : ℝ) < 1 + (1 - 2 * γ ^ 2) := by nlinarith
  rw [thetaConj, div_lt_iff₀ hpos]
  nlinarith

/-- Any rational value of `ϑ(C₇)^k` would also be the value of `ϑ''^k`. -/
theorem conj_pow_eq_of_pow_eq {k : ℕ} {q : ℚ} (h : lovaszTheta (cycleGraph 7) ^ k = q) :
    thetaConj ^ k = q := by
  have hroot : aeval (lovaszTheta (cycleGraph 7)) (X ^ k - C q : ℚ[X]) = 0 := by
    simp [h]
  have hdvd := minpoly.dvd ℚ (lovaszTheta (cycleGraph 7)) hroot
  rw [lovaszTheta_cycle7_minpoly] at hdvd
  obtain ⟨r, hr⟩ := hdvd
  have h2 : aeval thetaConj (X ^ k - C q : ℚ[X]) = 0 := by
    rw [hr, map_mul]
    have := conj_root
    rw [pQ] at this
    rw [this, zero_mul]
  simpa [sub_eq_zero] using h2

/-- For `k ≥ 1`, `ϑ(C₇)^k` is not rational. -/
theorem lovaszTheta_cycle7_pow_ne_rat {k : ℕ} (hk : 0 < k) (q : ℚ) :
    lovaszTheta (cycleGraph 7) ^ k ≠ q := by
  intro h
  have hc := conj_pow_eq_of_pow_eq h
  obtain ⟨hl, hu⟩ := ShannonCapacityC7ThetaExact.lovaszTheta_cycle7_bounds
  set t := lovaszTheta (cycleGraph 7)
  have habs : t < |thetaConj| := by
    rw [abs_of_neg (by linarith [conj_lt])]; linarith [conj_lt]
  have hlt : t ^ k < |thetaConj| ^ k := pow_lt_pow_left₀ habs (by linarith) hk.ne'
  rw [← abs_pow, hc, ← h, abs_of_nonneg (pow_nonneg (by linarith) _)] at hlt
  exact lt_irrefl _ hlt

theorem lovaszTheta_cycle7_pow_irrational {k : ℕ} (hk : 0 < k) :
    Irrational (lovaszTheta (cycleGraph 7) ^ k) := by
  rintro ⟨q, hq⟩
  exact lovaszTheta_cycle7_pow_ne_rat hk q hq.symm

theorem lovaszTheta_cycle7_irrational : Irrational (lovaszTheta (cycleGraph 7)) := by
  simpa using lovaszTheta_cycle7_pow_irrational (k := 1) one_pos

/-- `α(C₇^{⊠k}) ≤ ϑ(C₇)^k`. -/
theorem indepNumber_strongPower_cycle7_le {k : ℕ} (hk : 0 < k) :
    (indepNumber (strongPower (cycleGraph 7) k) : ℝ) ≤ lovaszTheta (cycleGraph 7) ^ k := by
  have h1 := indepNumber_strongPower_rpow_le_shannonCapacity (cycleGraph 7) hk
  have h2 := (h1.trans (shannonCapacity_le_lovaszTheta (cycleGraph 7)))
  have h0 : (0 : ℝ) ≤ (indepNumber (strongPower (cycleGraph 7) k) : ℝ) := by positivity
  have h3 := pow_le_pow_left₀ (by positivity) h2 k
  rwa [one_div, Real.rpow_inv_natCast_pow h0 hk.ne'] at h3

/-- **Finite-power non-attainment**: `α(C₇^{⊠k}) < ϑ(C₇)^k` for every `k ≥ 1`. -/
theorem indepNumber_strongPower_cycle7_lt {k : ℕ} (hk : 0 < k) :
    (indepNumber (strongPower (cycleGraph 7) k) : ℝ) < lovaszTheta (cycleGraph 7) ^ k := by
  refine lt_of_le_of_ne (indepNumber_strongPower_cycle7_le hk) ?_
  intro h
  exact lovaszTheta_cycle7_pow_ne_rat hk (indepNumber (strongPower (cycleGraph 7) k))
    (by rw [← h]; norm_cast)

/-- `α(C₇^{⊠k})^{1/k} < ϑ(C₇)` for every `k ≥ 1`. -/
theorem indepNumber_rpow_lt_lovaszTheta {k : ℕ} (hk : 0 < k) :
    (indepNumber (strongPower (cycleGraph 7) k) : ℝ) ^ ((1 : ℝ) / k) <
      lovaszTheta (cycleGraph 7) := by
  have h0 : (0 : ℝ) ≤ (indepNumber (strongPower (cycleGraph 7) k) : ℝ) := by positivity
  have ht : (0 : ℝ) ≤ lovaszTheta (cycleGraph 7) := by
    linarith [ShannonCapacityC7ThetaExact.lovaszTheta_cycle7_bounds.1]
  have h := indepNumber_strongPower_cycle7_lt hk
  have hk' : (0 : ℝ) < (1 : ℝ) / k := by positivity
  have := Real.rpow_lt_rpow h0 h hk'
  rwa [← Real.rpow_natCast, ← Real.rpow_mul ht, mul_one_div_cancel (by positivity),
    Real.rpow_one] at this

/-- **Attainment forces separation**: if `Θ(C₇) = α(C₇^{⊠k})^{1/k}` for some `k ≥ 1`, then
the frozen `Statement` `Θ(C₇) < ϑ(C₇)` holds. -/
theorem statement_of_attained
    (h : ∃ k : ℕ, 0 < k ∧ shannonCapacity (cycleGraph 7) =
      (indepNumber (strongPower (cycleGraph 7) k) : ℝ) ^ ((1 : ℝ) / k)) :
    InfoTheory.Problems.ShannonCapacityC7.Statement := by
  obtain ⟨k, hk, hΘ⟩ := h
  unfold InfoTheory.Problems.ShannonCapacityC7.Statement
  rw [hΘ]
  exact indepNumber_rpow_lt_lovaszTheta hk

/-- If Lovász's bound is tight for `C₇` (the negation of the frozen `Statement`), then the
Shannon capacity of `C₇` is attained at no finite strong power. -/
theorem not_attained_of_not_statement
    (h : ¬ InfoTheory.Problems.ShannonCapacityC7.Statement) {k : ℕ} (hk : 0 < k) :
    (indepNumber (strongPower (cycleGraph 7) k) : ℝ) ^ ((1 : ℝ) / k) <
      shannonCapacity (cycleGraph 7) := by
  have hle := indepNumber_strongPower_rpow_le_shannonCapacity (cycleGraph 7) hk
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact h (statement_of_attained ⟨k, hk, heq.symm⟩)

run_cmd do
  for result in #[``lovaszTheta_cycle7_minpoly, ``conj_root, ``conj_lt,
      ``lovaszTheta_cycle7_pow_ne_rat, ``lovaszTheta_cycle7_pow_irrational,
      ``lovaszTheta_cycle7_irrational, ``indepNumber_strongPower_cycle7_lt,
      ``indepNumber_rpow_lt_lovaszTheta, ``statement_of_attained,
      ``not_attained_of_not_statement] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ShannonCapacityC7NonAttainment
