import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.AmplitudeDamping
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.BiasThreshold

/-! The actual two-copy channel used in the separation. -/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open InfoTheory.Bridge

noncomputable section

private theorem tensorChannelApply_kron {a b c d : ℕ}
    (N : QuantumChannel a b) (M : QuantumChannel c d)
    (ρ : Matrix (Fin a) (Fin a) ℂ) (σ : Matrix (Fin c) (Fin c) ℂ) :
    tensorChannelApply N M (kronMat ρ σ) = kronMat (N.applyMat ρ) (M.applyMat σ) := by
  unfold tensorChannelApply QuantumChannel.applyMat
  simp only [kronMat_conjTranspose, kronMat_mul]
  ext i j
  simp only [kronMat, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem biasedQubit_half : biasedQubit (1 / 2) = (maxMixedState 2 (by decide)).mat := by
  unfold biasedQubit maxMixedState
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

private theorem idFidelity_half : entanglementFidelity (biasedQubit (1 / 2)) (idQuantumChannel 2) = 1 := by
  change (∑ j : Fin 1, ‖(biasedQubit (1 / 2) * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace‖ ^ 2) = 1
  rw [Fin.sum_univ_one, Matrix.mul_one, biasedQubit_half, (maxMixedState 2 (by decide)).trace_one]
  simp

/-- The identity/amplitude-damping product witness has mean distortion `3/10`
and joint output entropy `1 + h(2(√(2/5) - 1/2)²)`. This is the quantum
witness used for the upper half of the two-copy comparison. -/
theorem twoCopy_amplitudeDamping_witness :
    ∃ N : QuantumChannel 2 2,
      let ρ := biasedQubit (1 / 2)
      (1 - entanglementFidelity ρ (idQuantumChannel 2) + (1 - entanglementFidelity ρ N)) / 2 =
        3 / 10 ∧
      matEntropy (tensorChannelApply (idQuantumChannel 2) N (kronMat ρ ρ)) =
        1 + binaryEntropy (2 * (Real.sqrt (2 / 5) - 1 / 2) ^ 2) := by
  obtain ⟨h₀, h₁, hF, hS⟩ := amplitudeDamping_at_distortion (p := 1 / 2) (D := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let ell := (Real.sqrt (1 - 3 / 5) - 1 / 2) / (1 - 1 / 2)
  let N := amplitudeDamping ell h₀ h₁
  refine ⟨N, ?_, ?_⟩
  · rw [idFidelity_half]
    rw [show 1 - entanglementFidelity (biasedQubit (1 / 2)) N = 3 / 5 from hF]
    norm_num
  · rw [tensorChannelApply_kron, idQuantumChannel_applyMat]
    let ρ := maxMixedState 2 (by decide)
    have hPS : (N.applyMat (biasedQubit (1 / 2))).PosSemidef := by
      rw [biasedQubit_half]
      exact applyMat_posSemidef N ρ.posSemidef
    have htr : (N.applyMat (biasedQubit (1 / 2))).trace = 1 := by
      rw [applyMat_trace, biasedQubit_half, ρ.trace_one]
    have hSρ : matEntropy (biasedQubit (1 / 2)) = 1 := by
      rw [biasedQubit_half, matEntropy_eq_vonNeumannEntropy, vonNeumannEntropy_maxMixed]
      norm_num [log2]
    rw [matEntropy_kronMat (by simpa only [biasedQubit_half] using ρ.posSemidef)
      (by simpa only [biasedQubit_half] using ρ.trace_one) hPS htr, hSρ]
    rw [show matEntropy (N.applyMat (biasedQubit (1 / 2))) =
      binaryEntropy ((Real.sqrt (1 - 3 / 5) - 1 / 2) ^ 2 / (1 - 1 / 2)) from hS]
    congr 2
    norm_num
    ring

private def witnessMassUpper : ℝ := 3508894 / 10 ^ 8

private theorem witnessMass_lt : 2 * (Real.sqrt (2 / 5) - 1 / 2) ^ 2 < witnessMassUpper := by
  have hl : (1 / 2 : ℝ) ≤ Real.sqrt (2 / 5) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hu : Real.sqrt (2 / 5) < (632455533 / 10 ^ 9 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 632455533 / 10 ^ 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs := pow_lt_pow_left₀ (sub_lt_sub_right hu (1 / 2)) (sub_nonneg.mpr hl) (by decide : 2 ≠ 0)
  norm_num [witnessMassUpper] at hs ⊢
  linarith

private theorem witnessLog_large : Real.log witnessMassUpper⁻¹ < (33498695 / 10 ^ 7 : ℝ) := by
  let x := (1 - 16 * witnessMassUpper) / (1 + 16 * witnessMassUpper)
  have he : witnessMassUpper⁻¹ = 2 ^ 4 * ((1 + x) / (1 - x)) := by norm_num [witnessMassUpper, x]
  have h := (log_scaled_bounds (x := x) (by norm_num [witnessMassUpper, x])
    (by norm_num [witnessMassUpper, x]) 10).2
  rw [he, Real.log_mul (by norm_num) (by norm_num [witnessMassUpper, x]), Real.log_pow]
  refine (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left log_two_certificate.2 (by norm_num : (0 : ℝ) < 4)) h).trans_le ?_
  norm_num [Finset.sum_range_succ, witnessMassUpper, x]

private theorem witnessLog_small : Real.log (1 - witnessMassUpper)⁻¹ < (357194 / 10 ^ 7 : ℝ) := by
  let x := witnessMassUpper / (2 - witnessMassUpper)
  have he : (1 - witnessMassUpper)⁻¹ = (1 + x) / (1 - x) := by norm_num [witnessMassUpper, x]
  have h := (log_scaled_bounds (x := x) (by norm_num [witnessMassUpper, x])
    (by norm_num [witnessMassUpper, x]) 5).2
  rw [he]
  refine h.trans_lt ?_
  norm_num [Finset.sum_range_succ, witnessMassUpper, x]

/-- The exact rational upper enclosure for the two-copy witness in equation `two-copy-ub`. -/
theorem twoCopy_amplitudeDamping_rate_bound :
    (1 + binaryEntropy (2 * (Real.sqrt (2 / 5) - 1 / 2) ^ 2)) / 2 < (609652 / 10 ^ 6 : ℝ) := by
  let q := 2 * (Real.sqrt (2 / 5) - 1 / 2) ^ 2
  have hqu : q < witnessMassUpper := witnessMass_lt
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hu₀ : 0 < witnessMassUpper := by norm_num [witnessMassUpper]
  have hu₁ : witnessMassUpper ≤ 2⁻¹ := by norm_num [witnessMassUpper]
  have hq₁ : q ≤ 2⁻¹ := hqu.le.trans hu₁
  have hmono := Real.binEntropy_strictMonoOn ⟨hq₀, hq₁⟩ ⟨hu₀.le, hu₁⟩ hqu
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.binEntropy witnessMassUpper / Real.log 2 < (219304 / 10 ^ 6 : ℝ) := by
    apply (div_lt_iff₀ hlog).mpr
    unfold Real.binEntropy
    have ha := mul_lt_mul_of_pos_left witnessLog_large hu₀
    have hb := mul_lt_mul_of_pos_left witnessLog_small (show 0 < 1 - witnessMassUpper by norm_num [witnessMassUpper])
    have hc := mul_lt_mul_of_pos_left log_two_certificate.1 (by norm_num : (0 : ℝ) < 219304 / 10 ^ 6)
    have hd : witnessMassUpper * (33498695 / 10 ^ 7) + (1 - witnessMassUpper) *
        (357194 / 10 ^ 7) ≤ (219304 / 10 ^ 6 : ℝ) * (693147180 / 10 ^ 9) := by
      norm_num [witnessMassUpper]
    exact ((add_lt_add ha hb).trans_le hd).trans hc
  change (1 + binaryEntropy q) / 2 < _
  rw [Known.binaryEntropy_eq_binEntropy hq₀ (hq₁.trans (by norm_num))]
  linarith [(div_lt_div_of_pos_right hmono hlog).trans hu]

end

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
