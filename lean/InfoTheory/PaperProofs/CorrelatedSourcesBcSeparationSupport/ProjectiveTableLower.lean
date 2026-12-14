import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ProjectiveAffineCode
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SpectralNumerics
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.TwoPhaseOperational

/-! The operational lower evaluations in Table II. -/

open InfoTheory.Bridge
open InfoTheory.Problems.CorrelatedSourcesOverBc

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation.ProjectivePlane

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The equal-marginal entropy curve on the actual incidence-graph source and channel. -/
theorem separationCurve_le_projective_separation (hG : (edges F).Nonempty)
    (hq : 2 ≤ Fintype.card F) :
    separationCurve (planeEntropyExponent (Fintype.card F)) ≤
      trivialSeparationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) ∧
    trivialSeparationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) ≤
      separationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) := by
  let q : ℝ := Fintype.card F
  let : Nonempty ↥(edges F) := ⟨⟨hG.choose, hG.choose_spec⟩⟩
  let P := edgeSource (edges F) hG
  let W := graphChannel (edges F)
  have hq' : 2 ≤ q := by dsimp [q]; exact_mod_cast hq
  have hM : 1 < planeOrder q := by unfold planeOrder; nlinarith
  have hE : 1 < planeOrder q * (q+1) := by
    nlinarith [mul_pos (show 0 < planeOrder q by linarith) (show 0 < q by linarith)]
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨h₁,h₂,h₁₂⟩ := edgeSource_entropies hG
  change shannonEntropy P.fst = log2 (planeOrder q) at h₁
  change shannonEntropy P.snd = log2 (planeOrder q) at h₂
  change shannonEntropy P = log2 (planeOrder q * (q+1)) at h₁₂
  have hm : 0 < shannonEntropy P.fst := by rw [h₁]; exact div_pos (Real.log_pos hM) hL
  have hj : 0 < shannonEntropy P := by rw [h₁₂]; exact div_pos (Real.log_pos hE) hL
  have hc : 2 ≤ (edges F).card := by
    rw [card_edges]
    have hMn : 2 ≤ Fintype.card F ^ 2 + Fintype.card F + 1 := by omega
    calc
      2 ≤ (Fintype.card F ^ 2 + Fintype.card F + 1) * 1 := by simpa using hMn
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hρ : optimalBcTransmissionRatio P W = 1 := optimalBcTransmissionRatio_graph _ hc
  have hCurve : shannonEntropy P / shannonEntropy P.fst = planeEntropyExponent q := by
    rw [h₁₂, h₁]
    unfold planeEntropyExponent log2
    field_simp [(Real.log_pos hM).ne', hL.ne']
  have h := operational_equalMarginal_lower P W hj (by rw [hρ]; norm_num) hm (h₁.trans h₂.symm)
  dsimp only at h
  rw [hCurve, hρ, div_one, div_one] at h
  exact h

/-- Table II, the operational lower companion bound at order 7. -/
theorem separation_table_lower_seven (hG : (edges F).Nonempty) (hq : Fintype.card F = 7) :
    808970 / 10^6 ≤ trivialSeparationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) := by
  have h := (separationCurve_le_projective_separation F hG (by omega)).1
  rw [hq] at h
  exact spectralTableLower_seven.trans h

/-- Table II, the operational lower companion bound at order 128, for both evaluations. -/
theorem separation_table_lower_128 (hG : (edges F).Nonempty) (hq : Fintype.card F = 128) :
    812400 / 10^6 ≤ trivialSeparationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) := by
  have h := (separationCurve_le_projective_separation F hG (by omega)).1
  rw [hq] at h
  exact spectralTableLower_128.trans h

/-- Table II, the operational lower companion bound at order 65536. -/
theorem separation_table_lower_65536 (hG : (edges F).Nonempty) (hq : Fintype.card F = 65536) :
    812499 / 10^6 ≤ trivialSeparationRatio (edgeSource (edges F) hG) (graphChannel (edges F)) := by
  have h := (separationCurve_le_projective_separation F hG (by omega)).1
  rw [hq] at h
  exact spectralTableLower_65536.trans h

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation.ProjectivePlane
