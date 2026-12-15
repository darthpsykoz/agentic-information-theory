import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VertexInterference
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ChannelSections
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UniformSignals
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FrameRate

/-! Rate reduction and common direct-link sections for the vertex construction. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Filter MeasureTheory
open scoped Topology Classical
set_option synthInstance.maxSize 256
variable {K M N : ℕ}

private def vertexZeroCode (K M N n : ℕ) : ConstantMimoCode K M N n where
  messages := fun _ => 1
  messages_pos := fun _ => zero_lt_one
  encode := fun _ _ _ _ => 0
  decode := fun _ _ => 0
  measurable_decode := fun _ => measurable_const

/-- Every nonpositive symmetric rate is achievable for positive power. -/
theorem vertex_nonpositive_rate (H : ConstantMimoChannel K M N) {P r : ℝ}
    (hP : 1 ≤ P) (hr : r ≤ 0) : symmetricRate H P r := by
  apply mimoRateAchievable_mono_rate (R := fun _ => 0)
  · intro ε hε
    exact Eventually.of_forall fun n => by
      let D := vertexZeroCode K M N n
      refine ⟨D, ?_, ?_, ?_⟩
      · intro i w
        simp [D,vertexZeroCode,show 0 ≤ (n : ℝ)*P by positivity]
      · intro i
        simp [D,vertexZeroCode]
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
  · intro i
    exact mul_nonpos_of_nonpos_of_nonneg hr (Real.log_nonneg hP)

/-- Convert individual almost-everywhere subrate results into one full-measure
set valid for every positive error margin. -/
theorem vertex_common_direct_sections (Hc : CrossArray K M N) {d : ℝ} (hd : 0 < d)
    (h : ∀ r : ℝ, 0 ≤ r → r < d → ∀ᵐ Hd : DirectArray K M N,
      ∀ᶠ P : ℝ in atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P r) :
    ∀ᵐ Hd : DirectArray K M N, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ P : ℝ in atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P (d-ε) := by
  let err (n : ℕ) := (1 : ℝ) / (n+1)
  have hg (n : ℕ) : ∀ᵐ Hd : DirectArray K M N,
      ∀ᶠ P : ℝ in atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P
        (max 0 (d - err n)) := by
    apply h _ (le_max_left _ _)
    exact max_lt hd (sub_lt_self d (by unfold err; positivity))
  filter_upwards [ae_all_iff.mpr hg] with Hd hHd ε hε
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (lt_min hd hε))).exists
  have hn' : err n < min d ε := hn
  have hlarge := tendsto_natCast_atTop_atTop.eventually (hHd n)
  apply lift_symmetric_power _ (le_max_left _ _) hlarge
  exact lt_of_lt_of_le (sub_lt_sub_left (lt_min_iff.mp hn').2 d) (le_max_right _ _)

/-- Achievability at a uniform alignment configuration, including zero
transmit dimension. The exceptional direct-link set is common to all margins. -/
theorem vertex_configuration_rate {d b : ℕ} (Hc : CrossArray K M N)
    (V : Fin K → Submodule ℂ (Fin M → ℂ)) (W : Fin K → Submodule ℂ (Fin N → ℂ))
    (hV : ∀ i, Module.finrank ℂ (V i) = d)
    (hW : ∀ j, Module.finrank ℂ (W j) = b)
    (hVW : ∀ i j (h : i ≠ j), (V i).map (vertexCrossMap Hc j i h) ≤ W j)
    (hdb : d+b ≤ N) :
    ∀ᵐ Hd : DirectArray K M N, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ P : ℝ in atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P ((d : ℝ)-ε) := by
  by_cases hd : d = 0
  · subst d
    filter_upwards [] with Hd ε hε
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with P hP
    exact vertex_nonpositive_rate _ hP (by simp; linarith)
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  apply vertex_common_direct_sections Hc hdpos
  intro r hr hrd
  choose Ψ hΨ hΨV hΨspan using fun i => exists_subspace_frame (V i) (hV i)
  choose Φ hΦ hΦW hΦspan using fun j => exists_receive_frame (W j) (hW j)
  obtain ⟨μ,hμ,hcompact,hexact⟩ := exists_uniform_signal (d*2)
  let η : Fin K → Measure (Fin (d*2) → ℝ) := fun _ => μ
  haveI : ∀ i, IsProbabilityMeasure (η i) := fun _ => hμ
  have hI (j : Fin K) : frameInterference Hc j (Φ j) Ψ η = Measure.dirac 0 := by
    exact vertex_projectedCrossLaw Hc 0 V W Ψ Φ hΨV hΦW hVW η j
  have hβ (j : Fin K) : IsExactDimensional (frameInterference Hc j (Φ j) Ψ η) 0 := by
    rw [hI]
    exact exactDimensional_dirac_zero _
  have hdim : (d : ℝ) ≤ ((N-b : ℕ) : ℝ) := by
    exact_mod_cast (show d ≤ N-b by omega)
  apply ae_frame_rate Hc Φ Ψ η (fun _ => (d*2 : ℕ)) (fun _ => 0)
    (fun _ => r+d) (fun _ => hcompact) (fun _ => hexact) hΦ hΨ hβ
  · intro j
    linarith
  · intro j
    push_cast
    linarith
  · intro j
    linarith
  · exact hr
  · intro j
    linarith

/-- An attainable dimension pair works at every cross-link array. -/
theorem vertex_attainable_rate (Hc : CrossArray K M N) (p : DimensionPair M N)
    (hp : Attainable K M N p) (h : p.1.val + p.2.val ≤ N) :
    ∀ᵐ Hd : DirectArray K M N, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ P : ℝ in atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P
        ((p.1.val : ℝ)-ε) := by
  let H : CrossLink K M N := fun j i => if h : i ≠ j then vertexCrossMap Hc j i h else 0
  obtain ⟨V,W,hV,hW,hVW⟩ := hp H
  apply vertex_configuration_rate Hc V W hV hW _ h
  intro i j hij
  simpa [H, hij] using hVW i j hij

open Lean in
run_cmd do
  for decl in #[``vertex_nonpositive_rate, ``vertex_common_direct_sections, ``vertex_configuration_rate, ``vertex_attainable_rate] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
