import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMain

/-! The binary unique-decoding case of the prefix-shortening corollary. -/

open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Corollary 1 for `L = 1`, using the verified two-ended LCS bound. -/
theorem adversarial_deletion_binary_unique_shortening {δ : ℝ} (hδ : δ ∈ Set.Icc 0 ((1-pairGain)/2)) :
    deletionListRate Bool 1 δ ≤ 1-δ/((1-pairGain)/2) := by
  have hcut₀ : 0 < (1-pairGain)/2 := by linarith [pairScalarBounds.2.2.2.1]
  have hcut₁ : (1-pairGain)/2 < 1 := by linarith [pairScalarBounds.2.2.1]
  have h := deletionListRate_le_threshold_line Bool (L:=1) (by decide) hcut₀ hcut₁ hδ.1 hδ.2
    (fun δ' hδ' => by
      obtain ⟨A,hA,-⟩ := adversarial_deletion_binary_unique_threshold.1 δ' ⟨hδ'.1,hδ'.2.le⟩
      exact (zeroDeletionListRate_of_quasipolynomial Bool (L:=1) (by decide) δ' A hA).2)
  have he : log2 (Fintype.card Bool : ℝ) = 1 := by
    simp only [Fintype.card_bool, Nat.cast_ofNat, log2]
    exact div_self (Real.log_pos (by norm_num)).ne'
  rwa [he,mul_one] at h

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
