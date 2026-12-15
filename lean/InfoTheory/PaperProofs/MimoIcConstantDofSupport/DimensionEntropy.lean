import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DimensionGeometry
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Finite entropy bounds for the actual quantized measures in the
exact-dimensionality argument. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Set Finset MeasureTheory
open scoped ENNReal

theorem latticeFloor_measurable_for_dimension {n : ℕ} (scale : ℝ) :
    Measurable (latticeFloor (n := n) scale) := by
  exact measurable_pi_iff.mpr fun i => Int.measurable_floor.comp
    (measurable_const.mul (measurable_pi_apply i))

/-- Actual mesh-cell masses in the floor quantizer. -/
noncomputable def meshMass {n : ℕ} (μ : Measure (Fin n → ℝ)) (scale : ℝ)
    (z : Fin n → ℤ) : ℝ :=
  ((μ.map (latticeFloor scale)) {z}).toReal

theorem meshMass_eq_cell {n : ℕ} (μ : Measure (Fin n → ℝ)) (scale : ℝ)
    (z : Fin n → ℤ) : meshMass μ scale z = (μ (latticeFloor scale ⁻¹' {z})).toReal := by
  rw [meshMass,Measure.map_apply (latticeFloor_measurable_for_dimension scale)
    (measurableSet_singleton z)]

theorem meshMass_nonneg {n : ℕ} (μ : Measure (Fin n → ℝ)) (scale : ℝ) (z : Fin n → ℤ) :
    0 ≤ meshMass μ scale z := ENNReal.toReal_nonneg

theorem meshMass_le_one {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (scale : ℝ) (z : Fin n → ℤ) : meshMass μ scale z ≤ 1 := by
  rw [meshMass_eq_cell]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

theorem meshMass_finite_support_sum {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (scale : ℝ) (s : Finset (Fin n → ℤ)) :
    ∑ z ∈ s, meshMass μ scale z = (μ (latticeFloor scale ⁻¹' (s : Set (Fin n → ℤ)))).toReal := by
  simp_rw [meshMass_eq_cell]
  exact sum_measureReal_preimage_singleton s
    (fun z _ => (latticeFloor_measurable_for_dimension scale) (measurableSet_singleton z))

theorem floorQuantizedEntropy_eq_finite_sum {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (scale : ℝ) (s : Finset (Fin n → ℤ)) (hs : ∀ᵐ x ∂μ, latticeFloor scale x ∈ s) :
    floorQuantizedEntropy scale μ = ∑ z ∈ s, Real.negMulLog (meshMass μ scale z) := by
  unfold floorQuantizedEntropy
  change (∑' z, Real.negMulLog (meshMass μ scale z)) = _
  refine tsum_eq_sum (s := s) (fun z hz => ?_)
  have hz' : μ (latticeFloor scale ⁻¹' {z}) = 0 := by
    have hAE : ∀ᵐ x ∂μ, x ∉ latticeFloor scale ⁻¹' {z} := by
      filter_upwards [hs] with x hx
      intro he
      exact hz ((Set.mem_singleton_iff.mp he) ▸ hx)
    simpa only [not_not,Set.setOf_mem_eq] using (ae_iff.mp hAE)
  rw [meshMass_eq_cell,hz',ENNReal.toReal_zero,Real.negMulLog_zero]

theorem floorQuantizedEntropy_nonneg {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (scale : ℝ) : 0 ≤ floorQuantizedEntropy scale μ :=
  tsum_nonneg (fun z => Real.negMulLog_nonneg (meshMass_nonneg μ scale z) (meshMass_le_one μ scale z))

private theorem weighted_entropy_finset {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ p i) :
    let w := ∑ i ∈ s, p i
    ∑ i ∈ s, Real.negMulLog (p i) ≤ w*Real.log s.card+Real.negMulLog w := by
  intro w
  by_cases hs : s.Nonempty
  · let m : ℝ := s.card
    have hm : 0 < m := by dsimp [m]; exact_mod_cast hs.card_pos
    have hw : 0 ≤ w := sum_nonneg hn
    have hsum : ∑ _i ∈ s, m⁻¹ = 1 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_inv_cancel₀ hm.ne'
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => m⁻¹) (p := p)
      (fun _ _ => inv_nonneg.mpr hm.le) hsum (fun i hi => hn i hi)
    simp only [smul_eq_mul, ← mul_sum] at hj
    have hJ := mul_le_mul_of_nonneg_left hj hm.le
    rw [← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul] at hJ
    rw [Real.negMulLog_mul] at hJ
    have hmI : m*m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    have hmLog : m*Real.negMulLog m⁻¹ = Real.log m := by
      rw [Real.negMulLog_def]
      simp only [Real.log_inv]
      calc
        _ = (m*m⁻¹)*Real.log m := by ring
        _ = _ := by rw [hmI,one_mul]
    calc
      _ ≤ m*(w*Real.negMulLog m⁻¹+m⁻¹*Real.negMulLog w) := hJ
      _ = _ := by
        rw [mul_add,show m*(w*Real.negMulLog m⁻¹) = w*(m*Real.negMulLog m⁻¹) by ring,
          hmLog,← mul_assoc m m⁻¹,hmI,one_mul]
  · have he : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    simp [he,w]

/-- Split the actual floor entropy into the cells hit by a high-mass set
and the other cells. The penalty outside the first group uses its exact
probability mass. -/
theorem floorQuantizedEntropy_partition_upper {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (scale : ℝ) {s good : Finset (Fin n → ℤ)}
    (hs : ∀ᵐ x ∂μ, latticeFloor scale x ∈ s) (hsub : good ⊆ s)
    (hg : good.Nonempty) :
    let w := (μ (latticeFloor scale ⁻¹' (good : Set (Fin n → ℤ)))).toReal
    floorQuantizedEntropy scale μ ≤ Real.log 2 + Real.log good.card + (1-w)*Real.log s.card := by
  classical
  intro w
  let mass := meshMass μ scale
  let bad := s \ good
  have hUnion : good ∪ bad = s := by
    apply Finset.ext
    intro z
    rw [Finset.mem_union]
    change (z ∈ good ∨ z ∈ s \ good) ↔ z ∈ s
    rw [Finset.mem_sdiff]
    constructor
    · rintro (hz | ⟨hz,_⟩)
      · exact hsub hz
      · exact hz
    · intro hz
      by_cases h : z ∈ good
      · exact Or.inl h
      · exact Or.inr ⟨hz,h⟩
  have hdisj : Disjoint good bad := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    change z ∈ s \ good at hz'
    exact (Finset.mem_sdiff.mp hz').2 hz
  have hs₁ : (μ (latticeFloor scale ⁻¹' (s : Set (Fin n → ℤ)))).toReal = 1 := by
    have hAE : ∀ᵐ x ∂μ, x ∈ latticeFloor scale ⁻¹' (s : Set (Fin n → ℤ)) := hs
    have hnull : μ (Set.univ \ latticeFloor scale ⁻¹' (s : Set (Fin n → ℤ))) = 0 := by
      have hset : (Set.univ \ latticeFloor scale ⁻¹' (s : Set (Fin n → ℤ))) =
          {x | x ∉ latticeFloor scale ⁻¹' (s : Set (Fin n → ℤ))} := by
        ext x
        simp
      rw [hset]
      exact ae_iff.mp hAE
    rw [measure_eq_measure_of_null_sdiff (Set.subset_univ _) hnull,measure_univ,ENNReal.toReal_one]
  have hsum : ∑ z ∈ s, mass z = 1 := (meshMass_finite_support_sum μ scale s).trans hs₁
  have hw : ∑ z ∈ good, mass z = w := meshMass_finite_support_sum μ scale good
  have hbad : ∑ z ∈ bad, mass z = 1-w := by
    have htotal := sum_union (f := mass) hdisj
    rw [hUnion,hsum,hw] at htotal
    linarith only [htotal]
  have hw₀ : 0 ≤ w := ENNReal.toReal_nonneg
  have hbad₀ : 0 ≤ 1-w := by rw [← hbad]; exact sum_nonneg (fun _ _ => meshMass_nonneg μ scale _)
  have hn : ∀ z, 0 ≤ mass z := meshMass_nonneg μ scale
  have hsplit : floorQuantizedEntropy scale μ =
      (∑ z ∈ good, Real.negMulLog (mass z)) + ∑ z ∈ bad, Real.negMulLog (mass z) := by
    rw [floorQuantizedEntropy_eq_finite_sum μ scale s hs, ← hUnion, sum_union hdisj]
  rw [hsplit]
  have h₁ := weighted_entropy_finset good mass (fun z _ => hn z)
  have h₂ := weighted_entropy_finset bad mass (fun z _ => hn z)
  change ∑ z ∈ good, Real.negMulLog (mass z) ≤
     (∑ z ∈ good, mass z)*Real.log good.card+Real.negMulLog (∑ z ∈ good, mass z) at h₁
  change ∑ z ∈ bad, Real.negMulLog (mass z) ≤
     (∑ z ∈ bad, mass z)*Real.log bad.card+Real.negMulLog (∑ z ∈ bad, mass z) at h₂
  rw [hw] at h₁
  rw [hbad] at h₂
  have hlG : 0 ≤ Real.log (good.card : ℝ) := Real.log_nonneg (by exact_mod_cast hg.card_pos)
  have hlS : 0 ≤ Real.log (s.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hg.mono hsub |>.card_pos)
  have hlog : Real.log (bad.card : ℝ) ≤ Real.log (s.card : ℝ) := by
    by_cases h : bad.Nonempty
    · exact Real.log_le_log (by exact_mod_cast h.card_pos)
        (by
          dsimp [bad]
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := s) (t := good)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,Real.log_zero]
      exact hlS
  have hbin : Real.negMulLog w+Real.negMulLog (1-w) ≤ Real.log 2 := by
    convert Real.binEntropy_le_log_two (p := w) using 1
    simp only [Real.negMulLog_def,Real.binEntropy,Real.log_inv]
    ring
  nlinarith only [h₁,h₂,hbin,mul_le_mul_of_nonneg_left hlog hbad₀,
    mul_le_of_le_one_left hlG (show w ≤ 1 by linarith only [hbad₀])]

private noncomputable def occupiedDimensionCells {n : ℕ} (scale : ℝ)
    (s : Finset (Fin n → ℤ)) (A : Set (Fin n → ℝ)) : Finset (Fin n → ℤ) := by
  classical
  exact s.filter fun z => ∃ x ∈ A, latticeFloor scale x = z

private theorem measure_le_occupiedDimensionCells {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (scale : ℝ) {s : Finset (Fin n → ℤ)} (A : Set (Fin n → ℝ))
    (hs : ∀ᵐ x ∂μ, latticeFloor scale x ∈ s) :
    (μ A).toReal ≤ (μ (latticeFloor scale ⁻¹' (occupiedDimensionCells scale s A : Set (Fin n → ℤ)))).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  classical
  filter_upwards [hs] with x hx hA
  change latticeFloor scale x ∈ occupiedDimensionCells scale s A
  unfold occupiedDimensionCells
  exact Finset.mem_filter.mpr ⟨hx,⟨x,hA,rfl⟩⟩

/-- A common upper bound on the mass of the enclosing balls gives a
lower entropy bound for the actual floor quantizer. -/
theorem floorQuantizedEntropy_lower_of_ball_mass {n : ℕ} (hn : 0 < n)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] {scale mass : ℝ}
    (hscale : 0 < scale) (hmass : mass ∈ Ioc (0 : ℝ) 1)
    {s : Finset (Fin n → ℤ)} (A : Set (Fin n → ℝ))
    (hs : ∀ᵐ x ∂μ, latticeFloor scale x ∈ s)
    (hbound : ∀ x ∈ A, (μ (dimensionBall x (Real.sqrt n/scale))).toReal ≤ mass) :
    -Real.log mass*(μ A).toReal ≤ floorQuantizedEntropy scale μ := by
  classical
  let good := occupiedDimensionCells scale s A
  have hsub : good ⊆ s := by
    dsimp [good,occupiedDimensionCells]
    exact Finset.filter_subset _ _
  have hL : 0 ≤ -Real.log mass := neg_nonneg.mpr (Real.log_nonpos hmass.1.le hmass.2)
  have hcell (z) (hz : z ∈ good) : meshMass μ scale z ≤ mass := by
    change z ∈ occupiedDimensionCells scale s A at hz
    unfold occupiedDimensionCells at hz
    obtain ⟨_,x,hx,hxz⟩ := Finset.mem_filter.mp hz
    rw [meshMass_eq_cell]
    apply (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)).trans (hbound x hx)
    intro y hy
    exact realCoordinateDistance_lt_of_floor_eq hn hscale ((Set.mem_singleton_iff.mp hy).trans hxz.symm)
  have hOne (z) (hz : z ∈ good) :
      (-Real.log mass)*meshMass μ scale z ≤ Real.negMulLog (meshMass μ scale z) := by
    have hn := meshMass_nonneg μ scale z
    rcases hn.eq_or_lt with he | hpos
    · rw [← he]
      simp
    · have hlog := Real.log_le_log hpos (hcell z hz)
      change -Real.log mass*meshMass μ scale z ≤ -meshMass μ scale z*Real.log (meshMass μ scale z)
      calc
        _ ≤ -Real.log (meshMass μ scale z)*meshMass μ scale z :=
          mul_le_mul_of_nonneg_right (neg_le_neg hlog) hn
        _ = _ := by ring
  calc
    _ ≤ -Real.log mass*(μ (latticeFloor scale ⁻¹' (good : Set (Fin n → ℤ)))).toReal :=
      mul_le_mul_of_nonneg_left (measure_le_occupiedDimensionCells μ scale A hs) hL
    _ = ∑ z ∈ good, (-Real.log mass)*meshMass μ scale z := by
      rw [← mul_sum,meshMass_finite_support_sum]
    _ ≤ ∑ z ∈ good, Real.negMulLog (meshMass μ scale z) := sum_le_sum hOne
    _ ≤ _ := by
      rw [floorQuantizedEntropy_eq_finite_sum μ scale s hs]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ =>
        Real.negMulLog_nonneg (meshMass_nonneg μ scale z) (meshMass_le_one μ scale z))

/-- The actual entropy upper bound from separated occupied cells and the
mass of the good set. -/
theorem floorQuantizedEntropy_upper_of_ball_mass {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {scale mass : ℝ} (hscale : 0 < scale) (hmass : 0 < mass)
    {s : Finset (Fin n → ℤ)} (A : Set (Fin n → ℝ)) (hA : 0 < (μ A).toReal)
    (hs : ∀ᵐ x ∂μ, latticeFloor scale x ∈ s)
    (hbound : ∀ x ∈ A, mass ≤ (μ (dimensionBall x (1/(2*scale)))).toReal) :
    floorQuantizedEntropy scale μ ≤ Real.log 2 + Real.log ((3 : ℝ)^n/mass) +
      (1-(μ A).toReal)*Real.log s.card := by
  classical
  let good := occupiedDimensionCells scale s A
  have hsub : good ⊆ s := by
    dsimp [good,occupiedDimensionCells]
    exact Finset.filter_subset _ _
  have hm := measure_le_occupiedDimensionCells μ scale A hs
  change (μ A).toReal ≤ (μ (latticeFloor scale ⁻¹' (good : Set (Fin n → ℤ)))).toReal at hm
  have hg : good.Nonempty := by
    by_contra! hEmpty
    rw [hEmpty] at hm
    simp only [Finset.coe_empty,Set.preimage_empty,measure_empty,ENNReal.toReal_zero] at hm
    exact (not_le_of_gt hA) hm
  have hx (z : Fin n → ℤ) (hz : z ∈ good) : ∃ x ∈ A, latticeFloor scale x = z :=
    (Finset.mem_filter.mp (show z ∈ s.filter (fun z => ∃ x ∈ A, latticeFloor scale x = z) from hz)).2
  let point := fun z => if hz : z ∈ good then (hx z hz).choose else 0
  have hpt (z : Fin n → ℤ) (hz : z ∈ good) : point z ∈ A ∧ latticeFloor scale (point z) = z := by
    simp only [point,dif_pos hz]
    exact (hx z hz).choose_spec
  have hcount := dimension_mesh_count hscale hmass μ good point
    (fun z hz => (hpt z hz).2) (fun z hz => hbound _ (hpt z hz).1)
  have hlog := Real.log_le_log (show 0 < (good.card : ℝ) by exact_mod_cast hg.card_pos) hcount
  have hCardS : 0 ≤ Real.log (s.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hg.mono hsub |>.card_pos)
  have hE := floorQuantizedEntropy_partition_upper μ scale hs hsub hg
  have hL := mul_le_mul_of_nonneg_right (sub_le_sub_left hm 1) hCardS
  exact hE.trans (add_le_add (add_le_add (le_refl (Real.log 2)) hlog) hL)

open Lean in
run_cmd do
  for decl in #[``latticeFloor_measurable_for_dimension, ``meshMass_eq_cell, ``meshMass_nonneg,
      ``meshMass_le_one, ``meshMass_finite_support_sum, ``floorQuantizedEntropy_eq_finite_sum,
      ``floorQuantizedEntropy_nonneg, ``floorQuantizedEntropy_partition_upper,
      ``floorQuantizedEntropy_lower_of_ball_mass, ``floorQuantizedEntropy_upper_of_ball_mass] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
