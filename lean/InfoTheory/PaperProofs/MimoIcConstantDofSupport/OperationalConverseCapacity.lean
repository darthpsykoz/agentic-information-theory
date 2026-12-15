import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalConverseReduction

/-! Operational sum-capacity and DoF consequences of finite-code estimates. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Finset Filter Configuration MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 800000

private def trivialConverseCode (K M N n : ℕ) : ConstantMimoCode K M N n where
  messages := fun _ => 1
  messages_pos := fun _ => zero_lt_one
  encode := fun _ _ _ _ => 0
  decode := fun _ _ => 0
  measurable_decode := fun _ => measurable_const

private theorem trivialRateAchievable {K M N : ℕ} (H : ConstantMimoChannel K M N)
    {P : ℝ} (hP : 0 ≤ P) : mimoRateAchievable H P (fun _ => 0) := by
  intro ε hε
  exact Eventually.of_forall fun n => by
    let D := trivialConverseCode K M N n
    refine ⟨D,?_ ,?_ ,?_⟩
    · intro i w
      simp [D,trivialConverseCode,show 0 ≤ (n : ℝ)*P by positivity]
    · intro i
      simp [D,trivialConverseCode]
    · have hR (w : ∀ i, Fin (D.messages i)) : mimoErrorRegion D w = ∅ := by
        ext y
        simp only [mimoErrorRegion,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_exists,not_not]
        intro i
        change (0 : Fin 1) = w i
        exact Subsingleton.elim _ _
      have hE : D.averageError H = 0 := by
        unfold ConstantMimoCode.averageError
        simp only [hR,setIntegral_empty,Finset.sum_const_zero,zero_div]
      rw [hE]
      exact hε

/-- Fixed-power capacity bound under the explicit uniform finite-code
entropy hypothesis. -/
theorem mimoSumCapacity_le_of_finite_code_bounds {K M N L : ℕ} {p : ℕ → DimensionPair M N}
    (H : ConstantMimoChannel K M N) (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (h : Layers K L p) (C : ℝ) (hC : 0 ≤ C) (hfinite : UniformFiniteCodeEntropyBounds (L := L) H p C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : ℝ, 1 < P →
      mimoSumCapacity H P ≤ (K : ℝ)*envelopeDoF K M N*Real.log P+B*C := by
  obtain ⟨B,hB,hquant⟩ := h.converse_quantitative hK hM hN
  refine ⟨B,hB,?_⟩
  intro P hP
  unfold mimoSumCapacity
  apply csSup_le
  · exact ⟨0,fun _ => 0,fun _ => le_rfl,trivialRateAchievable H (by linarith),by simp⟩
  · rintro _ ⟨R,hR0,hR,rfl⟩
    exact achievable_sum_le_of_finite_code_bounds H hK hM hN h C hC hfinite B hB hquant P hP R hR0 hR

/-- Upper sum DoF follows from the explicit uniform finite-code entropy
hypothesis. This is a conditional reduction, not a proof of that hypothesis. -/
theorem upper_dof_of_finite_code_bounds {K M N L : ℕ} {p : ℕ → DimensionPair M N}
    (H : ConstantMimoChannel K M N) (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (h : Layers K L p) (C : ℝ) (hC : 0 ≤ C) (hfinite : UniformFiniteCodeEntropyBounds (L := L) H p C) :
    limsup (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop ≤ K*envelopeDoF K M N := by
  obtain ⟨B,hB,hbound⟩ := mimoSumCapacity_le_of_finite_code_bounds H hK hM hN h C hC hfinite
  obtain ⟨hu,hl⟩ := normalized_bounds H
  apply (limsup_le_iff hl.isCoboundedUnder_le hu).mpr
  intro y hy
  have hgap : 0 < y-(K : ℝ)*envelopeDoF K M N := sub_pos.mpr hy
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (B*C/(y-(K:ℝ)*envelopeDoF K M N))] with P hP hlarge
  have hlog := Real.log_pos hP
  have hp := hbound P hP
  have hc : B*C < (y-(K:ℝ)*envelopeDoF K M N)*Real.log P := by simpa [mul_comm] using (div_lt_iff₀ hgap).mp hlarge
  apply (div_lt_iff₀ hlog).mpr
  nlinarith

open Lean in
run_cmd do
  for decl in #[``mimoSumCapacity_le_of_finite_code_bounds, ``upper_dof_of_finite_code_bounds] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
