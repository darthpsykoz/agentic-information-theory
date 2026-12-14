import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.SchemeAlgebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Precision and covariance calculations for the asymmetric Gaussian hybrid scheme. -/

open Matrix
open scoped Matrix

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- The posterior precision matrix in equation (17), in sum and difference coordinates. -/
noncomputable def posteriorPrecision (ρ q₁ q₂ g₁ g₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let K := ((q₁+g₁^2)+(q₂+g₂^2))/2
  let L := (q₁+g₁^2-(q₂+g₂^2))/2
  !![1/a ρ+K+g₁*g₂, L; L, 1/b ρ+K-g₁*g₂]

/-- The orthogonal transformation between source and sum/difference coordinates. -/
noncomputable def modeRotation : Matrix (Fin 2) (Fin 2) ℝ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • !![1, 1; 1, -1]

private theorem mode_diag {x y : ℝ} (i : Fin 2) :
    (modeRotation * Matrix.diagonal ![x,y] * modeRotationᵀ) i i = (x+y)/2 := by
  let k := (Real.sqrt (2 : ℝ))⁻¹
  have hk : k^2 = 1/2 := by
    dsimp [k]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_two]
  fin_cases i <;>
    simp only [modeRotation, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    change _ = (x+y)/2 <;>
    calc
      _ = k^2*(x+y) := by dsimp [k]; ring
      _ = _ := by rw [hk]; ring

private theorem interior_from_tStar {ρ p : ℝ} (h : 1 < tStar ρ p) :
    tStar ρ p = C ρ p/(ρ+u ρ p) := by
  unfold tStar at h ⊢
  rcases lt_max_iff.mp h with h | h
  · exact (lt_irrefl _ h).elim
  · exact max_eq_right h.le

/-- The covariance and determinant identities in Lemma 2, starting from the
posterior precision matrix of the three equivalent Gaussian observations. -/
theorem posterior_matrix_identities {ρ p q₁ q₂ g₁ g₂ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ ≤ p) (hq₁ : q₁+g₁^2 = K₀ ρ p)
    (hq₂ : q₂+g₂^2 = K₀ ρ p) (hg : g₁*g₂ = γ ρ p) :
    (posteriorPrecision ρ q₁ q₂ g₁ g₂)⁻¹ = Matrix.diagonal ![a ρ/u ρ p, b ρ/tStar ρ p] ∧
      (∀ i : Fin 2, (modeRotation * (posteriorPrecision ρ q₁ q₂ g₁ g₂)⁻¹ * modeRotationᵀ) i i =
        F ρ p (tStar ρ p)) ∧
      a ρ*b ρ*(posteriorPrecision ρ q₁ q₂ g₁ g₂).det = u ρ p*tStar ρ p := by
  have ha : 0 < a ρ := by unfold a; positivity
  have hb : 0 < b ρ := by unfold b; linarith
  have hu : 0 < u ρ p := by
    unfold u C
    positivity
  have ht := (outer_value_high h₀ h₁ hp hh).1
  have hv : 1+2*v ρ p = tStar ρ p := by unfold v; ring
  have hAA : 1/a ρ + K₀ ρ p + γ ρ p = u ρ p/a ρ := by
    unfold K₀ γ
    ring
  have hBB : 1/b ρ + K₀ ρ p - γ ρ p = tStar ρ p/b ρ := by
    rw [← hv]
    unfold K₀ γ
    ring
  have hdiag : posteriorPrecision ρ q₁ q₂ g₁ g₂ = Matrix.diagonal ![u ρ p/a ρ,tStar ρ p/b ρ] := by
    unfold posteriorPrecision
    rw [hq₁, hq₂, hg]
    simp only [show (K₀ ρ p+K₀ ρ p)/2 = K₀ ρ p by ring, sub_self, zero_div, hAA, hBB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hinv : (posteriorPrecision ρ q₁ q₂ g₁ g₂)⁻¹ = Matrix.diagonal ![a ρ/u ρ p,b ρ/tStar ρ p] := by
    rw [hdiag]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp <;> field_simp [ha.ne', hb.ne', hu.ne', (by linarith : 0 < tStar ρ p).ne']
  refine ⟨hinv, ?_, ?_⟩
  · intro i
    rw [hinv, mode_diag, F]
    have hrel : C ρ p-ρ*tStar ρ p = u ρ p*tStar ρ p := by
      rw [interior_from_tStar ht]
      field_simp [(add_pos h₀ hu).ne']
      ring
    rw [hrel]
    have ht' : 0 < tStar ρ p := by linarith
    field_simp [hu.ne', ht'.ne']
  · rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [ha.ne', hb.ne']

/-- Received variance for the normalized model of `(Ū₁,Ū₂,Y)`. -/
noncomputable def receivedVariance (ρ c g₁ g₂ q₁ q₂ : ℝ) : ℝ :=
  1+2*a ρ*c^2+(c-g₁)^2/q₁+(c-g₂)^2/q₂

/-- The covariance of `(Ū₁,Ū₂,Y)` from the independent Gaussian noises of
variances `1/q₁`, `1/q₂`, and `1`. -/
noncomputable def normalizedObservationCov (ρ c g₁ g₂ q₁ q₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let w₁ := a ρ*c+(c-g₁)/q₁
  let w₂ := a ρ*c+(c-g₂)/q₂
  !![1+1/q₁, ρ, w₁; ρ, 1+1/q₂, w₂; w₁, w₂, receivedVariance ρ c g₁ g₂ q₁ q₂]

/-- Determinant form of the Gaussian sum-rate identity before specializing the
posterior precision. This uses the covariance entries directly. -/
theorem normalizedObservation_det {ρ c g₁ g₂ q₁ q₂ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    q₁*q₂*(normalizedObservationCov ρ c g₁ g₂ q₁ q₂).det =
      a ρ*b ρ*(posteriorPrecision ρ q₁ q₂ g₁ g₂).det := by
  have ha : a ρ ≠ 0 := by unfold a; positivity
  have hb : b ρ ≠ 0 := by unfold b; linarith
  simp [normalizedObservationCov, receivedVariance, posteriorPrecision, Matrix.det_fin_three,
    Matrix.det_fin_two]
  field_simp [ha, hb, hq₁, hq₂]
  unfold a b
  ring

/-- The received variance is exactly `u t⋆` for the scheme of Definition 1. -/
theorem scheme_received_variance {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ < p) :
    receivedVariance ρ (c ρ p) (g₁ ρ p) (g₂ ρ p) (q₁ ρ p) (q₂ ρ p) = u ρ p*tStar ρ p := by
  obtain ⟨hq₁,hq₂⟩ := quantizers_pos h₀ h₁ hp hh
  have hd := digital_power_balance h₀ h₁ hp hh
  unfold d₁ d₂ at hd
  rw [div_pow, div_pow, Real.sq_sqrt hq₁.le, Real.sq_sqrt hq₂.le] at hd
  have hu : 0 < u ρ p := by unfold u C a b; positivity
  have ht := (outer_value_high h₀ h₁ hp hh.le).1
  have hc := analog_sq h₀ h₁ hp hh.le
  have hrel : C ρ p-ρ*tStar ρ p = u ρ p*tStar ρ p := by
    rw [interior_from_tStar ht]
    field_simp [(add_pos h₀ hu).ne']
    ring
  have hstar : tStar ρ p = 1+2*v ρ p := by unfold v; ring
  unfold receivedVariance
  rw [← hrel, hstar, C_eq_T_add]
  unfold T
  rw [hc]
  unfold a
  nlinarith only [hd]

/-- Proposition 1(3) at the covariance level. The determinant of the conditional
auxiliary covariance equals its Gaussian noise determinant, normalized to one. -/
theorem scheme_sum_condition_det_one {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ < p) :
    q₁ ρ p*q₂ ρ p*(normalizedObservationCov ρ (c ρ p) (g₁ ρ p) (g₂ ρ p) (q₁ ρ p) (q₂ ρ p)).det /
      receivedVariance ρ (c ρ p) (g₁ ρ p) (g₂ ρ p) (q₁ ρ p) (q₂ ρ p) = 1 := by
  obtain ⟨hq₁,hq₂⟩ := quantizers_pos h₀ h₁ hp hh
  have hq₁' : q₁ ρ p+g₁ ρ p^2 = K₀ ρ p := by unfold q₁; ring
  have hq₂' : q₂ ρ p+g₂ ρ p^2 = K₀ ρ p := by unfold q₂; ring
  have hdet := (posterior_matrix_identities h₀ h₁ hp hh.le hq₁' hq₂'
    (gain_sum_product h₀ h₁ hp hh.le).2).2.2
  have hu : 0 < u ρ p := by
    have := (scheme_base_identities h₀ h₁ hp hh.le).1
    linarith
  have ht : 0 < tStar ρ p := by
    have := (outer_value_high h₀ h₁ hp hh.le).1
    linarith
  rw [normalizedObservation_det h₀ h₁ hq₁.ne' hq₂.ne', hdet, scheme_received_variance h₀ h₁ hp hh,
    div_self (mul_ne_zero hu.ne' ht.ne')]

/-- The principal determinant for auxiliary `j` together with the observation. -/
def auxiliaryOutputMinor (K : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 2) : ℝ :=
  K j.castSucc j.castSucc * K 2 2 - K j.castSucc 2 * K 2 j.castSucc

private noncomputable def schemeObservationCov (ρ p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  normalizedObservationCov ρ (c ρ p) (g₁ ρ p) (g₂ ρ p) (q₁ ρ p) (q₂ ρ p)

/-- The printed individual-1 numerator in Lemma 3(d). -/
noncomputable def n₁ (ρ p : ℝ) : ℝ :=
  q₁ ρ p^3*q₂ ρ p^4*(auxiliaryOutputMinor (schemeObservationCov ρ p) 1 -
    q₁ ρ p*(schemeObservationCov ρ p).det)

/-- The printed individual-2 numerator in Lemma 3(d). -/
noncomputable def n₂ (ρ p : ℝ) : ℝ :=
  q₂ ρ p^3*q₁ ρ p^4*(auxiliaryOutputMinor (schemeObservationCov ρ p) 0 -
    q₂ ρ p*(schemeObservationCov ρ p).det)

private theorem numerators_eq {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ < p) :
    let B₁ := individualNumerator ρ p (g₁ ρ p) (q₁ ρ p)
    let B₂ := individualNumerator ρ p (g₂ ρ p) (q₂ ρ p)
    n₁ ρ p = (q₁ ρ p*q₂ ρ p)^2*(q₁ ρ p*B₂) ∧
      n₂ ρ p = (q₁ ρ p*q₂ ρ p)^2*(q₂ ρ p*B₁) := by
  obtain ⟨hq₁,hq₂⟩ := quantizers_pos h₀ h₁ hp hh
  have hv := scheme_received_variance h₀ h₁ hp hh
  have hq₁' : q₁ ρ p+g₁ ρ p^2 = K₀ ρ p := by unfold q₁; ring
  have hq₂' : q₂ ρ p+g₂ ρ p^2 = K₀ ρ p := by unfold q₂; ring
  have he : q₁ ρ p*q₂ ρ p*(schemeObservationCov ρ p).det = u ρ p*tStar ρ p := by
    rw [schemeObservationCov, normalizedObservation_det h₀ h₁ hq₁.ne' hq₂.ne']
    exact (posterior_matrix_identities h₀ h₁ hp hh.le hq₁' hq₂'
      (gain_sum_product h₀ h₁ hp hh.le).2).2.2
  have he₁ : q₁ ρ p*(schemeObservationCov ρ p).det = u ρ p*tStar ρ p/q₂ ρ p := by
    apply (eq_div_iff hq₂.ne').mpr
    rw [show q₁ ρ p*(schemeObservationCov ρ p).det*q₂ ρ p =
      q₁ ρ p*q₂ ρ p*(schemeObservationCov ρ p).det by ring, he]
  have he₂ : q₂ ρ p*(schemeObservationCov ρ p).det = u ρ p*tStar ρ p/q₁ ρ p := by
    apply (eq_div_iff hq₁.ne').mpr
    rw [show q₂ ρ p*(schemeObservationCov ρ p).det*q₁ ρ p =
      q₁ ρ p*q₂ ρ p*(schemeObservationCov ρ p).det by ring, he]
  dsimp only
  constructor
  · unfold n₁
    rw [he₁]
    simp [auxiliaryOutputMinor, schemeObservationCov, normalizedObservationCov, hv, individualNumerator]
    field_simp [hq₂.ne']
    ring
  · unfold n₂
    rw [he₂]
    simp [auxiliaryOutputMinor, schemeObservationCov, normalizedObservationCov, hv, individualNumerator]
    field_simp [hq₁.ne']
    ring

/-- The exact symmetric identities of Lemma 3(d), for the determinants used in
the manuscript's individual-rate test. -/
theorem individual_slack_formulas {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ < p) :
    n₁ ρ p+n₂ ρ p = (u ρ p-1)^3*(b ρ*u ρ p-2)^4*Ω ρ p^4/
      (a ρ^8*b ρ^6*u ρ p^5*(ρ+u ρ p)) ∧
    n₁ ρ p*n₂ ρ p = (u ρ p-1)^5*(b ρ*u ρ p-2)^9*Ω ρ p^7/
      (4*a ρ^16*b ρ^12*u ρ p^8*(ρ+u ρ p)^2) := by
  have ha : 0 < a ρ := by unfold a; positivity
  have hb : 0 < b ρ := by unfold b; linarith
  have hu : 0 < u ρ p := by
    have := (scheme_base_identities h₀ h₁ hp hh.le).1
    linarith
  have hs := add_pos h₀ hu
  obtain ⟨he₁, he₂⟩ := numerators_eq h₀ h₁ hp hh
  obtain ⟨-,hBprod,hBweighted⟩ := individual_numerator_identities h₀ h₁ hp hh.le
  have hqprod := (quantizer_sum_product h₀ h₁ hp hh.le).2
  constructor
  · calc
      _ = (q₁ ρ p*q₂ ρ p)^2 *
          (q₁ ρ p*individualNumerator ρ p (g₂ ρ p) (q₂ ρ p)+
            q₂ ρ p*individualNumerator ρ p (g₁ ρ p) (q₁ ρ p)) := by rw [he₁,he₂]; ring
      _ = _ := by rw [hBweighted,hqprod]; field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
  · calc
      _ = (q₁ ρ p*q₂ ρ p)^5 *
          (individualNumerator ρ p (g₁ ρ p) (q₁ ρ p)*individualNumerator ρ p (g₂ ρ p) (q₂ ρ p)) := by
        rw [he₁,he₂]
        ring
      _ = _ := by rw [hBprod,hqprod]; field_simp [ha.ne', hb.ne', hu.ne', hs.ne']

/-- The strict signs of the scheme parameters and individual-rate numerators
appearing in Lemma 3. -/
theorem scheme_strict_feasibility_signs {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hp : 0 ≤ p) (hh : hybridThreshold ρ < p) :
    0 < v ρ p ∧ 0 < c ρ p^2 ∧ 0 < Δ ρ p ∧ 0 < q₁ ρ p ∧ 0 < q₂ ρ p ∧
      0 < n₁ ρ p ∧ 0 < n₂ ρ p := by
  obtain ⟨hq₁,hq₂⟩ := quantizers_pos h₀ h₁ hp hh
  obtain ⟨hN₁,hN₂⟩ := numerators_eq h₀ h₁ hp hh
  obtain ⟨hA₁,hA₂⟩ := individual_numerators_pos h₀ h₁ hp hh
  obtain ⟨hu,ho,hv,hc⟩ := scheme_base_identities h₀ h₁ hp hh.le
  have ha : 0 < a ρ := by unfold a; positivity
  have hb : 0 < b ρ := by unfold b; linarith
  have hu₀ : 0 < u ρ p := by linarith
  have hv₀ : 0 < v ρ p := by
    have hf : 0 < Ω ρ p/(a ρ*(ρ+u ρ p)) := by positivity
    linarith only [hv, hf]
  have hc₀ : 0 < c ρ p^2 := by
    rw [hc]
    exact div_pos (mul_pos (mul_pos hb (pow_pos hu₀ _)) (sub_pos.mpr hu)) (by positivity)
  have hΔ : 0 < Δ ρ p := by rw [discriminant_formula h₀ h₁ hp hh.le]; positivity
  refine ⟨hv₀,hc₀,hΔ,hq₁,hq₂,?_,?_⟩
  · rw [hN₁]; positivity
  · rw [hN₂]; positivity

/-- The individual covariance tests of Proposition 1(4) hold strictly. The
ratios use the original auxiliaries, rather than their rescaled versions. -/
theorem scheme_individual_conditions_strict {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ < p) :
    let K := schemeObservationCov ρ p
    q₁ ρ p*(K.det/auxiliaryOutputMinor K 1) < 1 ∧
      q₂ ρ p*(K.det/auxiliaryOutputMinor K 0) < 1 := by
  dsimp only
  obtain ⟨hq₁,hq₂⟩ := quantizers_pos h₀ h₁ hp hh
  obtain ⟨-,-,-,-,-,hn₁,hn₂⟩ := scheme_strict_feasibility_signs h₀ h₁ hp hh
  have hq₁' : q₁ ρ p+g₁ ρ p^2 = K₀ ρ p := by unfold q₁; ring
  have hq₂' : q₂ ρ p+g₂ ρ p^2 = K₀ ρ p := by unfold q₂; ring
  have he : q₁ ρ p*q₂ ρ p*(schemeObservationCov ρ p).det = u ρ p*tStar ρ p := by
    rw [schemeObservationCov, normalizedObservation_det h₀ h₁ hq₁.ne' hq₂.ne']
    exact (posterior_matrix_identities h₀ h₁ hp hh.le hq₁' hq₂'
      (gain_sum_product h₀ h₁ hp hh.le).2).2.2
  have hu : 0 < u ρ p := by
    have := (scheme_base_identities h₀ h₁ hp hh.le).1
    linarith
  have ht : 0 < tStar ρ p := by
    have := (outer_value_high h₀ h₁ hp hh.le).1
    linarith
  have hdet : 0 < (schemeObservationCov ρ p).det :=
    (mul_pos_iff_of_pos_left (mul_pos hq₁ hq₂)).mp (he.symm ▸ mul_pos hu ht)
  unfold n₁ at hn₁
  unfold n₂ at hn₂
  have hb₁ := sub_pos.mp ((mul_pos_iff_of_pos_left
    (show 0 < q₁ ρ p^3*q₂ ρ p^4 by positivity)).mp hn₁)
  have hb₂ := sub_pos.mp ((mul_pos_iff_of_pos_left
    (show 0 < q₂ ρ p^3*q₁ ρ p^4 by positivity)).mp hn₂)
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact ⟨(div_lt_one (lt_trans (mul_pos hq₁ hdet) hb₁)).mpr hb₁,
    (div_lt_one (lt_trans (mul_pos hq₂ hdet) hb₂)).mpr hb₂⟩

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
