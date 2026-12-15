import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GreedyFilling
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ChannelSections

/-! Algebraic normalization of conditional finite-code converse estimates.
The finite-code entropy estimates themselves remain explicit hypotheses. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Finset Filter Configuration
open scoped Classical Topology

/-- Normalize the two finite-code entropy estimates and entropy boxes. The
right-hand finite-code estimates are hypotheses; this theorem does not assert
them for operational codes. -/
theorem normalize_finite_code_bounds {K M N L : ℕ} {p : ℕ → DimensionPair M N}
    (hK : 0 < K) (P n err C total sumMessages : ℝ)
    (hP : 1 < P) (hn : 0 < n) (herr : 0 ≤ err) (herr1 : err < 1) (hC : 0 ≤ C)
    (hRate : n*total ≤ sumMessages) (ell : ℕ → ℝ)
    (hbox : ∀ i < L, -n*C ≤ ell i ∧ ell i ≤ n*K*layerWidth p i*Real.log P+n*C)
    (hfirst : (1-err)*sumMessages ≤ (∑ i ∈ range L, ell i) + n*C)
    (hsecond : (1-err)*sumMessages + (∑ i ∈ range L, layerCost p i * ell i) ≤
      n*K*N*Real.log P + n*C) :
    ∃ z : ℕ → ℝ, let D := (1-err)*total/((K : ℝ)*Real.log P)
      let ε := C/((K : ℝ)*Real.log P)
      (∀ i < L, -ε ≤ z i ∧ z i ≤ layerWidth p i + ε) ∧
      D ≤ (∑ i ∈ range L, z i)+ε ∧
      D + (∑ i ∈ range L, layerCost p i*z i) ≤ N+ε := by
  let scale : ℝ := n * K * Real.log P
  have hlog : 0 < Real.log P := Real.log_pos hP
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hs : 0 < scale := by dsimp [scale]; positivity
  let z (i : ℕ) := ell i / scale
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hl,hu⟩ := hbox i hi
    constructor
    · have hh : -C/((K:ℝ)*Real.log P) = (-n*C)/scale := by dsimp [scale]; field_simp
      change -(C/((K:ℝ)*Real.log P)) ≤ ell i/scale
      rw [← neg_div, hh, div_le_div_iff_of_pos_right hs]
      exact hl
    · rw [div_le_iff₀ hs]
      have he : (layerWidth p i + C / ((K:ℝ)*Real.log P))*scale =
          n*K*layerWidth p i*Real.log P+n*C := by dsimp [scale]; field_simp <;> ring
      rw [he]
      exact hu
  · have hrate := mul_le_mul_of_nonneg_left hRate (sub_nonneg.mpr herr1.le)
    have hh : (1-err)*total/((K:ℝ)*Real.log P) = ((1-err)*(n*total))/scale := by
      dsimp [scale]; field_simp
    have he : C/((K:ℝ)*Real.log P) = (n*C)/scale := by dsimp [scale]; field_simp
    rw [hh,he, ← Finset.sum_div, ← add_div, div_le_div_iff_of_pos_right hs]
    linarith
  · have hrate := mul_le_mul_of_nonneg_left hRate (sub_nonneg.mpr herr1.le)
    have hh : (1-err)*total/((K:ℝ)*Real.log P) = ((1-err)*(n*total))/scale := by
      dsimp [scale]; field_simp
    have he : C/((K:ℝ)*Real.log P) = (n*C)/scale := by dsimp [scale]; field_simp
    have hsum : (∑ i ∈ range L, layerCost p i*z i) =
        (∑ i ∈ range L, layerCost p i*ell i)/scale := by
      simp only [z, mul_div_assoc, Finset.sum_div]
    rw [hh,he,hsum, ← add_div, div_le_iff₀ hs]
    have hN : ((N : ℝ) + (n*C)/scale)*scale = n*K*N*Real.log P+n*C := by
      dsimp [scale]; field_simp <;> ring
    rw [hN]
    linarith

open Lean in
run_cmd do
  for decl in #[``normalize_finite_code_bounds] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
