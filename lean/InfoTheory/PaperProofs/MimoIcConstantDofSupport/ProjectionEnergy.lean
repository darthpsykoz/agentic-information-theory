import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionEntropy
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The uniform local mass bound gives finite inverse-power energy on the
restriction, including the singularity on the diagonal. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Filter Set MeasureTheory
open scoped ENNReal Topology

private theorem inversePower_tail_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (d : α → ℝ) (hd : ∀ x, 0 ≤ d x) {R q b t : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hMass : ∀ r ∈ Ioo 0 R, μ {x | d x < r} ≤ ENNReal.ofReal (r^b))
    (ht : ((R/2)^q)⁻¹ < t) :
    μ {x | ENNReal.ofReal t ≤ ((ENNReal.ofReal (d x))^q)⁻¹} ≤ ENNReal.ofReal (2^b * t^(-b/q)) := by
  have hR₀ : 0 < R/2 := by positivity
  have hT₀ : 0 < ((R/2)^q)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hR₀ _)
  have ht₀ := hT₀.trans ht
  let r := (t⁻¹)^(q⁻¹)
  have hr₀ : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr ht₀) _
  have hrp : r^q = t⁻¹ := by
    dsimp [r]
    rw [← Real.rpow_mul (inv_nonneg.mpr ht₀.le),inv_mul_cancel₀ hq.ne',Real.rpow_one]
  have hinv := inv_lt_inv₀ ht₀ hT₀ |>.mpr ht
  rw [inv_inv] at hinv
  have hr : 2*r < R := by
    have hlt : r < R/2 := (Real.rpow_lt_rpow_iff hr₀.le hR₀.le hq).mp (by rw [hrp]; exact hinv)
    linarith
  have hsub : {x | ENNReal.ofReal t ≤ ((ENNReal.ofReal (d x))^q)⁻¹} ⊆ {x | d x < 2*r} := by
    intro x hx
    change ENNReal.ofReal t ≤ ((ENNReal.ofReal (d x))^q)⁻¹ at hx
    have hp := ENNReal.le_inv_iff_le_inv.mp hx
    rw [← ENNReal.ofReal_inv_of_pos ht₀,ENNReal.ofReal_rpow_of_nonneg (hd x) hq.le] at hp
    have hp' := (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr ht₀.le)).mp hp
    rw [← hrp] at hp'
    change d x < 2*r
    exact ((Real.rpow_le_rpow_iff (hd x) hr₀.le hq).mp hp').trans_lt (by linarith only [hr₀])
  refine (measure_mono hsub).trans ((hMass (2*r) ⟨by positivity,hr⟩).trans_eq ?_)
  congr 1
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hr₀.le]
  congr 1
  dsimp [r]
  rw [← Real.rpow_mul (inv_nonneg.mpr ht₀.le), ← Real.rpow_neg_eq_inv_rpow]
  congr 1
  ring

private theorem inversePower_potential_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : μ univ ≤ 1) (d : α → ℝ) (hdm : Measurable d) (hd : ∀ x, 0 ≤ d x)
    {R q b : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hMass : ∀ r ∈ Ioo 0 R, μ {x | d x < r} ≤ ENNReal.ofReal (r^b)) :
    let T := ((R/2)^q)⁻¹
    (∫⁻ x, ((ENNReal.ofReal (d x))^q)⁻¹ ∂μ) ≤
      ENNReal.ofReal T + ∫⁻ t in Ioi T, ENNReal.ofReal (2^b * t^(-b/q)) := by
  intro T
  have hT : 0 < T := inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  let f := fun x => ((ENNReal.ofReal (d x))^q)⁻¹
  have hf : Measurable f := (ENNReal.continuous_rpow_const.measurable.comp hdm.ennreal_ofReal).inv
  change ∫⁻ x, f x ∂μ ≤ _
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hf.aemeasurable]
  have hU : (Ioc 0 T) ∪ (Ioi T) = Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hT.trans h
    · intro h
      rcases le_or_gt t T with h' | h'
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr h'
  have hD : Disjoint (Ioc 0 T) (Ioi T) :=
    Set.disjoint_left.mpr (fun _ h h' => (not_lt_of_ge h.2) h')
  rw [← hU,lintegral_union measurableSet_Ioi hD]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _ in Ioc 0 T, (1 : ℝ≥0∞) := setLIntegral_mono measurable_const (fun _ _ =>
        (measure_mono (subset_univ _)).trans hμ)
      _ = _ := by rw [setLIntegral_one,Real.volume_Ioc,sub_zero]
  · apply setLIntegral_mono (by fun_prop)
    intro t ht
    exact inversePower_tail_le μ d hd hR hq hMass ht

/-- A restriction with a uniform ball-mass bound at an exponent strictly
larger than `q` has finite `q`-energy. -/
theorem projectionEnergy_restrict_ne_top {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) {R q b : ℝ} (hR : 0 < R)
    (hq : 0 < q) (hqb : q < b) (hM : ∀ x ∈ A, ∀ r ∈ Ioo 0 R,
      (μ (dimensionBall x r)).toReal ≤ r^b) : projectionEnergy q (μ.restrict A) ≠ ∞ := by
  let ν := μ.restrict A
  let T := ((R/2)^q)⁻¹
  let B := ENNReal.ofReal T + ∫⁻ t in Ioi T, ENNReal.ofReal (2^b * t^(-b/q))
  have hT : 0 < T := inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hν : ν univ ≤ 1 := (Measure.restrict_le_self (s := A) (μ := μ) univ).trans_eq measure_univ
  have hB : B ≠ ∞ := by
    have hm : IntegrableOn (fun t : ℝ => (2 : ℝ)^b * t^(-b/q)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt ((div_lt_iff₀ hq).mpr (by linarith)) hT).const_mul _
    have hfin : (∫⁻ t in Ioi T, ENNReal.ofReal (2^b * t^(-b/q))) ≠ ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with t ht
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hT.trans ht).le _))).mpr hm
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hfin⟩
  let d := fun xy : (Fin n → ℝ) × (Fin n → ℝ) => realCoordinateDistance xy.1 xy.2
  have hd : Measurable d := by dsimp [d,realCoordinateDistance]; fun_prop
  have hf : Measurable (fun xy => ((ENNReal.ofReal (d xy))^q)⁻¹) :=
    (ENNReal.continuous_rpow_const.measurable.comp hd.ennreal_ofReal).inv
  unfold projectionEnergy
  change (∫⁻ xy, ((ENNReal.ofReal (d xy))^q)⁻¹ ∂(ν.prod ν)) ≠ ∞
  rw [lintegral_prod _ hf.aemeasurable]
  have hP : ∀ᵐ x ∂ν, (∫⁻ y, ((ENNReal.ofReal (d (x,y)))^q)⁻¹ ∂ν) ≤ B := by
    filter_upwards [ae_restrict_mem (μ := μ) hA] with x hx
    apply inversePower_potential_le ν hν (fun y => d (x,y)) (hd.comp (by fun_prop))
      (fun y => Real.sqrt_nonneg _) hR hq
    intro r hr
    have he : {y | d (x,y) < r} = dimensionBall x r := by
      ext y
      change realCoordinateDistance x y < r ↔ realCoordinateDistance y x < r
      have hdxy : realCoordinateDistance x y = realCoordinateDistance y x := by
        unfold realCoordinateDistance
        congr 1
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hdxy]
    rw [he]
    apply (Measure.restrict_le_self (s := A) (μ := μ) (dimensionBall x r)).trans
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hM x hx r hr)
  apply ne_top_of_le_ne_top (b := B) hB
  calc
    _ ≤ ∫⁻ x, B ∂ν := lintegral_mono_ae hP
    _ = B * ν univ := lintegral_const B
    _ ≤ B * 1 := by gcongr
    _ = B := mul_one _

/-- A polynomial small-ball bound with a fixed exponent yields a uniform
inverse-power expectation at each smaller exponent. -/
theorem inversePower_bound_of_smallBall {α : Type*} [MeasurableSpace α]
    (κ : Measure α) [IsProbabilityMeasure κ] {q b A : ℝ} (hq : 0 < q)
    (hqb : q < b) (hA : 0 < A) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ (d : α → ℝ) (s : ℝ),
      Measurable d → (∀ a, 0 ≤ d a) → 0 < s →
      (∀ r > 0, κ {a | d a < r} ≤ ENNReal.ofReal ((A*r/s)^b)) →
      (∫⁻ a, ((ENNReal.ofReal (d a))^q)⁻¹ ∂κ) ≤ C * ((ENNReal.ofReal s)^q)⁻¹ := by
  let T := (((1 : ℝ)/2)^q)⁻¹
  let B := ENNReal.ofReal T + ∫⁻ t in Ioi T, ENNReal.ofReal (2^b * t^(-b/q))
  let aQ := (ENNReal.ofReal A)^q
  have hT : 0 < T := inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hB₀ : B ≠ 0 := by
    have h := (ENNReal.ofReal_pos.mpr hT).trans_le (show ENNReal.ofReal T ≤ B by unfold B; exact le_self_add)
    exact h.ne'
  have hB : B ≠ ∞ := by
    have hm : IntegrableOn (fun t : ℝ => (2 : ℝ)^b * t^(-b/q)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt ((div_lt_iff₀ hq).mpr (by linarith)) hT).const_mul _
    have hfin : (∫⁻ t in Ioi T, ENNReal.ofReal (2^b * t^(-b/q))) ≠ ∞ :=
      (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with t ht
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hT.trans ht).le _))).mpr hm
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hfin⟩
  have haQ₀ : aQ ≠ 0 := by
    exact fun h => (ENNReal.ofReal_pos.mpr hA).ne' ((ENNReal.rpow_eq_zero_iff_of_pos hq).mp h)
  have haQ : aQ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  refine ⟨aQ*B,mul_ne_zero haQ₀ hB₀,ENNReal.mul_ne_top haQ hB, ?_⟩
  intro d s hd hd₀ hs hMass
  let d' := fun a => A*d a/s
  have hd' : Measurable d' := (measurable_const.mul hd).div_const _
  have hd'₀ (a : α) : 0 ≤ d' a := div_nonneg (mul_nonneg hA.le (hd₀ a)) hs.le
  have hMass' : ∀ r ∈ Ioo (0 : ℝ) 1, κ {a | d' a < r} ≤ ENNReal.ofReal (r^b) := by
    intro r hr
    have he : {a | d' a < r} = {a | d a < r*s/A} := by
      ext a
      simp only [mem_setOf_eq,d',div_lt_iff₀ hs,lt_div_iff₀ hA,mul_comm A (d a)]
    rw [he]
    convert hMass (r*s/A) (div_pos (mul_pos hr.1 hs) hA) using 2
    field_simp
  have hp := inversePower_potential_le κ (by simp) d' hd' hd'₀ (show (0 : ℝ) < 1 by norm_num) hq hMass'
  let Z := (ENNReal.ofReal (A/s))^q
  have hZ₀ : Z ≠ 0 := by
    exact fun h => (ENNReal.ofReal_pos.mpr (div_pos hA hs)).ne' ((ENNReal.rpow_eq_zero_iff_of_pos hq).mp h)
  have hZ : Z ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  have he (u : α) : ((ENNReal.ofReal (d u))^q)⁻¹ = Z * ((ENNReal.ofReal (d' u))^q)⁻¹ := by
    have hdEq : d' u = (A/s)*d u := by dsimp [d']; ring
    rw [hdEq,ENNReal.ofReal_mul (div_nonneg hA.le hs.le),ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    change _ = Z * (Z * (ENNReal.ofReal (d u))^q)⁻¹
    rw [ENNReal.mul_inv (Or.inl hZ₀) (Or.inl hZ),← mul_assoc,ENNReal.mul_inv_cancel hZ₀ hZ,one_mul]
  have hZeq : Z = aQ * ((ENNReal.ofReal s)^q)⁻¹ := by
    change (ENNReal.ofReal (A/s))^q = _
    rw [ENNReal.ofReal_div_of_pos hs,ENNReal.div_rpow_of_nonneg _ _ hq.le,div_eq_mul_inv]
  simp_rw [he]
  have hmeas : Measurable (fun a => ((ENNReal.ofReal (d' a))^q)⁻¹) :=
    (ENNReal.continuous_rpow_const.measurable.comp hd'.ennreal_ofReal).inv
  rw [lintegral_const_mul Z hmeas]
  change (∫⁻ a, ((ENNReal.ofReal (d' a))^q)⁻¹ ∂κ) ≤ B at hp
  calc
    _ ≤ Z * B := by gcongr
    _ = _ := by rw [hZeq]; ac_rfl

open Lean in
run_cmd do
  for decl in #[``projectionEnergy_restrict_ne_top, ``inversePower_bound_of_smallBall] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
