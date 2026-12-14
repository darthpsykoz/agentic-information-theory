import InfoTheory.PaperProofs.MimoIcConstantDofSupport.Quantization
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod

/-! The quantized collision and inverse-power energy estimates in Appendix B. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- The same integer quantizer as in the manuscript, in real coordinates. -/
noncomputable def latticeFloor {n : ℕ} (scale : ℝ) (x : Fin n → ℝ) : Fin n → ℤ :=
  fun i => ⌊scale * x i⌋

private theorem latticeFloor_measurable {n : ℕ} (scale : ℝ) :
    Measurable (latticeFloor (n := n) scale) :=
  measurable_pi_iff.mpr fun i => Int.measurable_floor.comp
    (measurable_const.mul (measurable_pi_apply i))

/-- The Euclidean separation of two points in real coordinates. -/
noncomputable def realCoordinateDistance {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i - y i)^2)

/-- A collision in a mesh of side length 1/scale implies Euclidean separation
strictly below its diagonal length. -/
theorem realCoordinateDistance_lt_of_floor_eq {n : ℕ} (hn : 0 < n) {scale : ℝ}
    (hscale : 0 < scale) {x y : Fin n → ℝ} (he : latticeFloor scale x = latticeFloor scale y) :
    realCoordinateDistance x y < Real.sqrt n / scale := by
  have hcoord (i : Fin n) : |x i - y i| < 1 / scale := by
    have hh := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun he i)
    rw [lt_div_iff₀ hscale, mul_comm, ← abs_of_pos hscale, ← abs_mul, mul_sub]
    exact hh
  have hsquare (i : Fin n) : (x i - y i)^2 < (1 / scale)^2 := by
    have h := hcoord i
    have hab := abs_nonneg (x i - y i)
    nlinarith [sq_abs (x i - y i),
      mul_pos (sub_pos.mpr h) (show 0 < 1 / scale + |x i - y i| by positivity)]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum : (∑ i, (x i - y i)^2) < (n : ℝ) * (1 / scale)^2 := by
    simpa [nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => hsquare i)
  have h := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i - y i)) hsum
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h
  simpa only [realCoordinateDistance, mul_one_div] using h

/-- For independent draws, the probability of quantizing to the same cell is
the sum of the squares of the cell masses. -/
theorem latticeFloor_collision_probability {n : ℕ} (scale : ℝ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    (μ.prod μ) {xy | latticeFloor scale xy.1 = latticeFloor scale xy.2} =
      ∑' z : Fin n → ℤ, (μ.map (latticeFloor scale) {z})^2 := by
  let C (z : Fin n → ℤ) := (latticeFloor scale ⁻¹' {z}) ×ˢ (latticeFloor scale ⁻¹' {z})
  have hmeas (z) : MeasurableSet (latticeFloor scale ⁻¹' ({z} : Set (Fin n → ℤ))) :=
    latticeFloor_measurable scale (measurableSet_singleton z)
  have he : {xy | latticeFloor scale xy.1 = latticeFloor scale xy.2} = ⋃ z, C z := by
    ext ⟨x, y⟩
    simp only [C, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨latticeFloor scale y, h, rfl⟩, fun ⟨_, hx, hy⟩ => hx.trans hy.symm⟩
  have hdis : Pairwise fun x y => Disjoint (C x) (C y) := by
    intro x y hxy
    refine Set.disjoint_left.mpr fun p hp hq => hxy ?_
    exact (show latticeFloor scale p.1 = x from hp.1).symm.trans hq.1
  rw [he, measure_iUnion hdis (fun z => (hmeas z).prod (hmeas z))]
  congr with z
  dsimp only [C]
  rw [Measure.prod_prod, Measure.map_apply (latticeFloor_measurable scale)
    (measurableSet_singleton z), sq]

/-- The collision-energy comparison in the proof of Lemma 6, including
atoms through the extended-real inverse-distance kernel. -/
theorem latticeFloor_collision_le_energy {n : ℕ} (hn : 0 < n) {scale q : ℝ}
    (hscale : 0 < scale) (hq : 0 < q) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    (∑' z : Fin n → ℤ, (μ.map (latticeFloor scale) {z})^2) ≤
      (ENNReal.ofReal (Real.sqrt n / scale))^q *
        ∫⁻ xy, ((ENNReal.ofReal (realCoordinateDistance xy.1 xy.2))^q)⁻¹ ∂(μ.prod μ) := by
  let r := (ENNReal.ofReal (Real.sqrt n / scale))^q
  have hp : 0 < Real.sqrt n / scale := by positivity
  have hr₀ : r ≠ 0 := by
    simp [r, ENNReal.rpow_eq_zero_iff_of_pos hq, ENNReal.ofReal_pos.mpr hp |>.ne']
  have hrTop : r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  let energy (xy : (Fin n → ℝ) × (Fin n → ℝ)) :=
    ((ENNReal.ofReal (realCoordinateDistance xy.1 xy.2))^q)⁻¹
  have hmono : Monotone (fun x : ℝ≥0∞ => x^q) := fun _ _ h => ENNReal.rpow_le_rpow h hq.le
  have hdistMeas : Measurable
      (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => realCoordinateDistance xy.1 xy.2) := by
    unfold realCoordinateDistance
    fun_prop
  have hmeas : Measurable energy := (hmono.measurable.comp hdistMeas.ennreal_ofReal).inv
  have hsub : {xy | latticeFloor scale xy.1 = latticeFloor scale xy.2} ⊆ {xy | r⁻¹ ≤ energy xy} := by
    intro xy h
    have hdist := realCoordinateDistance_lt_of_floor_eq hn hscale h
    dsimp only [Set.mem_ofPred_eq, energy, r]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdist.le) hq.le)
  rw [← latticeFloor_collision_probability]
  calc
    _ ≤ (μ.prod μ) {xy | r⁻¹ ≤ energy xy} := measure_mono hsub
    _ ≤ (∫⁻ xy, energy xy ∂(μ.prod μ)) / r⁻¹ :=
      meas_ge_le_lintegral_div hmeas.aemeasurable (by simp [hrTop]) (by simp [hr₀])
    _ = _ := by simp [energy, r, div_eq_mul_inv, mul_comm]

/-- Shannon entropy in nats dominates collision entropy on a finite
alphabet, including distributions with zero-mass atoms. -/
theorem entropy_ge_collisionEntropy {A : Type*} [Fintype A] (P : InfoTheory.ProbDist A) :
    -Real.log (∑ x, (P.pmf x)^2) ≤ Real.log 2 * InfoTheory.shannonEntropy P := by
  classical
  let S := Finset.univ.filter fun x => 0 < P.pmf x
  have ht (f : ℝ → ℝ) : ∑ x ∈ S, P.pmf x * f (P.pmf x) = ∑ x, P.pmf x * f (P.pmf x) := by
    rw [show S = Finset.univ.filter (fun x => 0 < P.pmf x) by rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : 0 < P.pmf x
    · simp [hx]
    · have h0 : P.pmf x = 0 := le_antisymm (not_lt.mp hx) (P.nonneg x)
      simp [h0]
  have hone : ∑ x ∈ S, P.pmf x = 1 := by
    simpa only [mul_one, P.sum_one] using ht (fun _ => 1)
  have hpos (x : A) (hx : x ∈ S) : P.pmf x ∈ Set.Ioi (0 : ℝ) :=
    (Finset.mem_filter.mp hx).2
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun x _ => P.nonneg x) hone hpos
  simp only [smul_eq_mul] at hj
  have hsum := ht id
  change (∑ x ∈ S, P.pmf x * P.pmf x) = (∑ x, P.pmf x * P.pmf x) at hsum
  rw [ht Real.log, hsum] at hj
  simp only [← pow_two] at hj
  have he : Real.log 2 * InfoTheory.shannonEntropy P = -(∑ x, P.pmf x * Real.log (P.pmf x)) := by
    rw [InfoTheory.shannonEntropy, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases (P.nonneg x).eq_or_lt with hx | hx
    · simp [← hx, InfoTheory.negPLogP]
    · simp only [InfoTheory.negPLogP, not_le.mpr hx, ite_false, InfoTheory.log2]
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  rw [he]
  exact neg_le_neg hj

/-- The countable floor-quantized entropy dominates the log collision bound
whenever only finitely many mesh cells can have positive mass. -/
theorem floorQuantizedEntropy_ge_collisionEntropy {n : ℕ} (scale : ℝ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (S : Finset (Fin n → ℤ))
    (hS : ∀ᵐ x ∂μ, latticeFloor scale x ∈ S) :
    -Real.log (∑' z : Fin n → ℤ, (μ.map (latticeFloor scale) {z})^2).toReal ≤
      floorQuantizedEntropy scale μ := by
  classical
  let ρ := μ.map (latticeFloor scale)
  have hq := latticeFloor_measurable (n := n) scale
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  have hmeas : MeasurableSet (S : Set (Fin n → ℤ)) := S.finite_toSet.measurableSet
  have hρ : (S : Set (Fin n → ℤ)) ∈ ae ρ := (mem_ae_map_iff hq.aemeasurable hmeas).mpr hS
  have hzero : ρ (S : Set (Fin n → ℤ))ᶜ = 0 := mem_ae_iff.mp hρ
  have hone : ρ (S : Set (Fin n → ℤ)) = 1 := by
    have h := measure_add_measure_compl (μ := ρ) hmeas
    simpa [hzero] using h
  have hout (z : Fin n → ℤ) (hz : z ∉ S) : ρ {z} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hz) hzero
  let P : InfoTheory.ProbDist S :=
    { pmf := fun z => ρ.real {z.val}
      nonneg := fun _ => ENNReal.toReal_nonneg
      sum_one := by
        exact (Finset.sum_coe_sort S (fun z => ρ.real {z})).trans (by
          rw [sum_measureReal_singleton, measureReal_def, hone, ENNReal.toReal_one]) }
  have hcollision : (∑' z : Fin n → ℤ, (ρ {z})^2).toReal = ∑ z : S, (P.pmf z)^2 := by
    rw [tsum_eq_sum (s := S) (fun z hz => by simp [hout z hz]),
      ENNReal.toReal_sum (fun z _ => by simp)]
    simp_rw [ENNReal.toReal_pow]
    change (∑ z ∈ S, (ρ {z}).toReal ^ 2) = ∑ z : S, (ρ {z.val}).toReal ^ 2
    exact (Finset.sum_coe_sort S (fun z => (ρ {z}).toReal ^ 2)).symm
  have hentropy : floorQuantizedEntropy scale μ =
      Real.log 2 * InfoTheory.shannonEntropy P := by
    change (∑' z : Fin n → ℤ, -(ρ {z}).toReal * Real.log (ρ {z}).toReal) = _
    rw [tsum_eq_sum (s := S) (fun z hz => by simp [hout z hz]),
      InfoTheory.shannonEntropy, Finset.mul_sum]
    change _ = ∑ z : S, Real.log 2 * InfoTheory.negPLogP (ρ {z.val}).toReal
    rw [Finset.sum_coe_sort S (fun z => Real.log 2 * InfoTheory.negPLogP (ρ {z}).toReal)]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hsign : 0 ≤ (ρ {z}).toReal := ENNReal.toReal_nonneg
    rcases hsign.eq_or_lt with hh | hh
    · simp [← hh, InfoTheory.negPLogP]
    · simp only [InfoTheory.negPLogP, not_le.mpr hh, ite_false, InfoTheory.log2]
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  change -Real.log (∑' z : Fin n → ℤ, (ρ {z})^2).toReal ≤ _
  rw [hcollision, hentropy]
  exact entropy_ge_collisionEntropy P

/-- Finite inverse-power energy gives the entropy lower bound at each mesh
resolution used in the proof of Lemma 6. -/
theorem floorQuantizedEntropy_ge_log_energy {n : ℕ} (hn : 0 < n) {scale q : ℝ}
    (hscale : 0 < scale) (hq : 0 < q) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (S : Finset (Fin n → ℤ)) (hS : ∀ᵐ x ∂μ, latticeFloor scale x ∈ S) :
    let E := ∫⁻ xy, ((ENNReal.ofReal (realCoordinateDistance xy.1 xy.2))^q)⁻¹ ∂(μ.prod μ)
    E ≠ ⊤ →
      q * Real.log scale - (q * Real.log (Real.sqrt n) + Real.log E.toReal) ≤
        floorQuantizedEntropy scale μ := by
  dsimp only
  intro hEtop
  let E := ∫⁻ xy, ((ENNReal.ofReal (realCoordinateDistance xy.1 xy.2))^q)⁻¹ ∂(μ.prod μ)
  change E ≠ ⊤ at hEtop
  let ρ := μ.map (latticeFloor scale)
  let C := ∑' z : Fin n → ℤ, (ρ {z})^2
  have hC : C ≠ 0 := by
    intro hc
    have hz := tsum_eq_zero_iff.mp hc
    have hρ : ρ = 0 := Measure.ext_of_singleton (fun z => by simpa using hz z)
    haveI : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff (latticeFloor_measurable scale).aemeasurable).mpr inferInstance
    have hh : ρ Set.univ = 1 := measure_univ
    simp [hρ] at hh
  have hR := latticeFloor_collision_le_energy hn hscale hq μ
  change C ≤ (ENNReal.ofReal (Real.sqrt n / scale))^q * E at hR
  have hE : E ≠ 0 := by
    intro he
    exact hC (le_antisymm (by simpa [he] using hR) bot_le)
  have hRtop : (ENNReal.ofReal (Real.sqrt n / scale))^q * E ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top) hEtop.lt_top).ne
  have hCpos := ENNReal.toReal_pos hC (ne_top_of_le_ne_top hRtop hR)
  have hRreal := ENNReal.toReal_mono hRtop hR
  have hsqrt : 0 < Real.sqrt n := by positivity
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)] at hRreal
  have hL := Real.log_le_log hCpos hRreal
  rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
    (ENNReal.toReal_pos hE hEtop).ne', Real.log_rpow (by positivity),
    Real.log_div hsqrt.ne' hscale.ne'] at hL
  have hb := floorQuantizedEntropy_ge_collisionEntropy scale μ S hS
  change -Real.log C.toReal ≤ _ at hb
  change q * Real.log scale - (q * Real.log (Real.sqrt n) + Real.log E.toReal) ≤ _
  linarith

end InfoTheory.PaperProofs.MimoIcConstantDof
