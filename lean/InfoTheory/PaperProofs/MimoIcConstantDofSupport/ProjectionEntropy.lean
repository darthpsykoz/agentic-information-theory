import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ExactDimension
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Passing a finite-energy component through the actual floor entropy. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Filter Set MeasureTheory
open scoped ENNReal Topology

private theorem meshMass_mixture {n : ℕ} (μ ν ρ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (scale : ℝ) (z : Fin n → ℤ)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hμ : μ = ENNReal.ofReal t • ν + ENNReal.ofReal (1-t) • ρ) :
    meshMass μ scale z = t * meshMass ν scale z + (1-t) * meshMass ρ scale z := by
  have hf (η : Measure (Fin n → ℝ)) [IsProbabilityMeasure η] :
      η (latticeFloor scale ⁻¹' {z}) ≠ ∞ := (measure_lt_top η _).ne
  simp only [meshMass_eq_cell]
  rw [hμ,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf ν))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf ρ)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁)]

/-- The actual entropy of a mixture retains the full weighted entropy of
its checked component. -/
theorem floorQuantizedEntropy_mixture_lower {n : ℕ} (μ ν ρ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (scale : ℝ) (s : Finset (Fin n → ℤ))
    (hμs : ∀ᵐ x ∂μ, latticeFloor scale x ∈ s) (hνs : ∀ᵐ x ∂ν, latticeFloor scale x ∈ s)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hμ : μ = ENNReal.ofReal t • ν + ENNReal.ofReal (1-t) • ρ) :
    t * floorQuantizedEntropy scale ν ≤ floorQuantizedEntropy scale μ := by
  rw [floorQuantizedEntropy_eq_finite_sum μ scale s hμs,
    floorQuantizedEntropy_eq_finite_sum ν scale s hνs,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  rw [meshMass_mixture μ ν ρ scale z ht₀ ht₁ hμ]
  have h := Real.concaveOn_negMulLog.2
    (show meshMass ν scale z ∈ Ici 0 from meshMass_nonneg ν scale z)
    (show meshMass ρ scale z ∈ Ici 0 from meshMass_nonneg ρ scale z)
    ht₀ (sub_nonneg.mpr ht₁) (show t + (1-t) = 1 by ring)
  simp only [smul_eq_mul] at h
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht₁)
    (Real.negMulLog_nonneg (meshMass_nonneg ρ scale z) (meshMass_le_one ρ scale z)))).trans h

noncomputable def inverseDistancePower {n : ℕ} (q : ℝ) (x y : Fin n → ℝ) : ℝ≥0∞ :=
  ((ENNReal.ofReal (realCoordinateDistance x y))^q)⁻¹

/-- Inverse-power energy of a real-coordinate probability measure. -/
noncomputable def projectionEnergy {n : ℕ} (q : ℝ) (μ : Measure (Fin n → ℝ)) : ℝ≥0∞ :=
  ∫⁻ xy, inverseDistancePower q xy.1 xy.2 ∂(μ.prod μ)

theorem floorQuantizedEntropy_normalized_isBoundedUnder_le {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hbox : ∀ᵐ x ∂μ, ∀ i, |x i| ≤ R) :
    atTop.IsBoundedUnder (· ≤ ·) (fun scale : ℝ => floorQuantizedEntropy scale μ / Real.log scale) := by
  let A := 2*R+5
  refine ⟨Real.log 2 + n*(Real.log A+1), eventually_map.mpr ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℝ)] with scale hlog hscale
  have hs : 1 ≤ scale := by linarith
  obtain ⟨s,hs₀,hsμ,hcard⟩ := latticeEntropy_bounded_support_cells μ hR hs hbox
  have hw : (μ (latticeFloor scale ⁻¹' (s : Set (Fin n → ℤ)))).toReal = 1 := by
    rw [(mem_ae_iff_prob_eq_one ((latticeFloor_measurable_for_dimension scale)
      s.measurableSet)).mp hsμ, ENNReal.toReal_one]
  have h := floorQuantizedEntropy_partition_upper μ scale hsμ (by rfl) hs₀
  simp only [hw,sub_self,zero_mul,add_zero] at h
  have hlogS := Real.log_le_log (show 0 < (s.card : ℝ) by exact_mod_cast hs₀.card_pos) hcard
  have hA : 1 ≤ A := by dsimp [A]; linarith
  change Real.log s.card ≤ Real.log ((A*scale)^n) at hlogS
  rw [Real.log_pow,Real.log_mul (by linarith) (by linarith)] at hlogS
  have hD : 0 ≤ Real.log 2 + n*Real.log A := by
    have := Real.log_nonneg (show 1 ≤ (2 : ℝ) by norm_num)
    have := Real.log_nonneg hA
    positivity
  apply (div_le_iff₀ (by linarith : 0 < Real.log scale)).mpr
  nlinarith only [h,hlogS,mul_nonneg hD (sub_nonneg.mpr hlog)]

/-- Finite energy on a mixture component gives at least its weight times
its energy exponent in the lower information dimension of the full law. -/
theorem floorQuantizedEntropy_liminf_ge_mixture_energy {n : ℕ} (hn : 0 < n)
    (μ ν ρ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] {R t q : ℝ} (hR : 0 ≤ R) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hq : 0 < q) (hμ : μ = ENNReal.ofReal t • ν + ENNReal.ofReal (1-t) • ρ)
    (hμR : ∀ᵐ x ∂μ, ∀ i, |x i| ≤ R) (hνR : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R)
    (henergy : projectionEnergy q ν ≠ ∞) :
    t*q ≤ liminf (fun scale : ℝ => floorQuantizedEntropy scale μ / Real.log scale) atTop := by
  let C := q * Real.log (Real.sqrt n) + Real.log (projectionEnergy q ν).toReal
  have hT : Tendsto (fun scale : ℝ => t*q - (t*C) / Real.log scale) atTop (𝓝 (t*q)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t*q)).sub
      ((tendsto_const_nhds (x := t*C)).div_atTop Real.tendsto_log_atTop)
  have hev : ∀ᶠ scale : ℝ in atTop, t*q - (t*C) / Real.log scale ≤
      floorQuantizedEntropy scale μ / Real.log scale := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with scale hscale
    have hs : 1 ≤ scale := by linarith
    obtain ⟨s,_,hμs,_⟩ := latticeEntropy_bounded_support_cells μ hR hs hμR
    obtain ⟨v,_,hνs,_⟩ := latticeEntropy_bounded_support_cells ν hR hs hνR
    have hμsv : ∀ᵐ x ∂μ, latticeFloor scale x ∈ s ∪ v := by
      filter_upwards [hμs] with x hx using Finset.mem_union_left v hx
    have hνsv : ∀ᵐ x ∂ν, latticeFloor scale x ∈ s ∪ v := by
      filter_upwards [hνs] with x hx using Finset.mem_union_right s hx
    have h := floorQuantizedEntropy_ge_log_energy hn (by linarith : 0 < scale) hq ν v hνs henergy
    change q*Real.log scale-C ≤ _ at h
    have hc := (mul_le_mul_of_nonneg_left h ht₀).trans
      (floorQuantizedEntropy_mixture_lower μ ν ρ scale (s ∪ v) hμsv hνsv ht₀ ht₁ hμ)
    have hL := Real.log_pos (by linarith : 1 < scale)
    apply (le_div_iff₀ hL).mpr
    rw [sub_mul,div_mul_cancel₀ _ hL.ne']
    linarith only [hc]
  have hbound := floorQuantizedEntropy_normalized_isBoundedUnder_le μ hR hμR
  rw [← hT.liminf_eq]
  exact liminf_le_liminf hev hT.isBoundedUnder_ge hbound.isCoboundedUnder_ge

open Lean in
run_cmd do
  for decl in #[``floorQuantizedEntropy_mixture_lower, ``floorQuantizedEntropy_liminf_ge_mixture_energy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
