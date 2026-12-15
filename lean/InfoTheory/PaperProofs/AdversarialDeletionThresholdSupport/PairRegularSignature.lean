import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairBlockComplete

/-! The remaining single-class step in the two-ended pair theorem. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

set_option maxHeartbeats 1200000 in
/-- Once the manuscript's regular pair-signature class has been selected,
its actual good blocks supply the pointwise hypothesis needed to conclude
Theorem 2. This uses the complete block estimate, including both matching
mechanisms and the common stage choice. -/
theorem pairDistinct_of_regular_signature (ε : ℚ)
    (hε : (ε : ℝ) ∈ Set.Ioc (0 : ℝ) (1/100))
    (Γ : ℕ → Set ℝ) (hΓ₀ : ∀ l, 1 ∈ Γ l)
    (hΓ : ∀ q : ℚ, 1 ≤ q → ∃ s : ℕ, ∀ l ≥ s, (q : ℝ) ∈ Γ l) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ {k lead n M : ℕ}, 0 < n →
      (8/(ε : ℝ) ≤ (l : ℝ)) →
      ∀ C : Finset (List Bool), C.Nonempty → l ≤ C.card →
      (∀ x ∈ C, x.length = n) →
      ∀ (gaps : List Bool → Fin k → List ℕ) (width zeros selected : Fin k → ℕ)
        (good : Fin k → Bool) (H : Fin k → ℝ → ℝ),
      (∀ x ∈ C, x = List.replicate lead false ++
        (List.ofFn fun i => unitGapWord false (gaps x i)).flatten) →
      (∀ x ∈ C, ∀ i, (gaps x i).length = width i) →
      (∀ x ∈ C, ∀ i, (gaps x i).sum = zeros i) →
      (∑ i, width i) = M → lead + M + (∑ i, zeros i) = n → n ≤ 2*M →
      (∑ i, if good i = false ∧ zeros i ≤ 2*width i then (width i : ℝ) else 0) ≤ 4*(M : ℝ)/l →
      (∀ i, good i = true → l ≤ width i ∧ zeros i ≤ 2*width i) →
      (∀ x ∈ C, ∀ i, good i = true →
        PairBlockLocalEstimates (gaps x i) l (Γ l) ∧
        pairSelectedWidth (fun j => ((gaps x i).getD j 0 : ℝ)) (width i) = selected i ∧
        ∀ t ≥ 0, 1+t ∈ Γ l →
          pairNormalizedExcess (fun j => ((gaps x i).getD j 0 : ℝ)) (width i) (selected i) t = H i t) →
      ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∃ w : List Bool,
        ((1+pairGain)/2-(ε : ℝ))*(n : ℝ) ≤ (w.length : ℝ) ∧ w.Sublist x ∧ w.Sublist y := by
  let θ : ℚ := ε/4
  have hθeq : (θ : ℝ) = (ε : ℝ)/4 := by norm_num [θ]
  have hθ : (θ : ℝ) ∈ Set.Ioo (0 : ℝ) (1/100) := by
    rw [hθeq]
    exact ⟨by linarith only [hε.1],by linarith only [hε.2]⟩
  obtain ⟨l₀,hBlock⟩ := pairBlock_mean θ hθ Γ hΓ₀ hΓ
  refine ⟨l₀,?_⟩
  intro l hl k lead n M hn hstage C hC hsize hlen gaps width zeros selected good H
    hdecomp hw hz hwidth hsize' hM hbad hgood hdata
  have hl' : 0 < (l : ℝ) := (div_pos (by norm_num) hε.1).trans_le hstage
  have hln : 0 < l := Nat.cast_pos.mp hl'
  apply pairDistinct_of_paper_stage_mean C hC hlen hn hε.1 hε.2 hstage hsize
  rw [← hθeq]
  apply pairSignatureClass_mean_bound C hC gaps width zeros good hdecomp hw hz hwidth hsize' hM hln hθ.1.le hbad
  intro i hi
  let ρ := (zeros i : ℝ)/(width i : ℝ)
  have hsz := hgood i hi
  have hwi : 0 < (width i : ℝ) := Nat.cast_pos.mpr (hln.trans_le hsz.1)
  have hzR : (zeros i : ℝ) ≤ 2*(width i : ℝ) := by exact_mod_cast hsz.2
  have hρ : ρ ≤ 2 := (div_le_iff₀ hwi).mpr hzR
  have hρ' : ρ*(width i : ℝ) = (zeros i : ℝ) := div_mul_cancel₀ _ hwi.ne'
  have hlocal := hBlock l hl C hC (fun x => gaps x i) (v := selected i) hsz.1 hρ
    (fun x hx => hw x hx i)
    (fun x hx => ⟨(hdata x hx i hi).2.1,by
      unfold pairBlockDensity
      rw [windowZeroCount_list,List.drop_zero,← hw x hx i,List.take_length,hz x hx i,hw x hx i]⟩)
    (fun x hx => (hdata x hx i hi).1) (H i)
    (fun x hx => (hdata x hx i hi).2.2)
  have he : (1+pairGain+pairAlpha*(ρ-1)-(θ : ℝ))*(width i : ℝ) =
      (1+pairGain-pairAlpha-(θ : ℝ))*(width i : ℝ)+pairAlpha*(zeros i : ℝ) := by
    rw [← hρ']
    ring
  rwa [he] at hlocal

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
