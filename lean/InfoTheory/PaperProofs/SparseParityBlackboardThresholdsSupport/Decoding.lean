import InfoTheory.Bridge.MrsGerber
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.ProductLaws

/-! The decoding-event reduction in the simultaneous converse. -/

open Finset Real InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

private theorem divergence_eq_bits {α : Type*} [Fintype α] (P Q : ProbDist α) :
    finiteDivergence P.pmf Q.pmf = log 2 * klDivergence P Q := by
  unfold finiteDivergence klDivergence
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  by_cases h : P.pmf x = 0
  · simp [h]
  · rw [if_neg (not_le.mpr (lt_of_le_of_ne (P.nonneg x) (Ne.symm h)))]
    unfold log2
    field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    <;> ring

private theorem divergence_dataProcessing {α β : Type*} [Fintype α] [Fintype β]
    (P Q : ProbDist α) (h : AbsCont P Q) (f : α → β) :
    finiteDivergence (P.map f).pmf (Q.map f).pmf ≤ finiteDivergence P.pmf Q.pmf := by
  rw [divergence_eq_bits, divergence_eq_bits]
  exact mul_le_mul_of_nonneg_left (Bridge.klDivergence_map_le f P Q h) (log_nonneg (by norm_num))

private theorem binaryDivergence_entropy (p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    binaryDivergence p q = -binaryEntropyNats p - p*log q - (1-p)*log (1-q) := by
  have h (a b : ℝ) (hb : 0 < b) : a*log (a/b) = a*log a - a*log b := by
    by_cases h0 : a = 0
    · simp [h0]
    · rw [log_div h0 hb.ne', mul_sub]
  unfold binaryDivergence binaryEntropyNats
  rw [h p q hq.1, h (1-p) (1-q) (sub_pos.mpr hq.2)]
  ring

private theorem binaryEntropyNats_bits {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    binaryEntropyNats p = log 2 * binaryEntropy p := by
  have h (x : ℝ) (hx : 0 ≤ x) : -x*log x = log 2 * negPLogP x := by
    rcases hx.eq_or_lt with he | hpos
    · simp [← he, negPLogP]
    · rw [negPLogP, if_neg hpos.not_ge]
      unfold log2
      field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      <;> ring
  unfold binaryEntropyNats binaryEntropy
  rw [sub_eq_add_neg, ← neg_mul, h p hp.1, h (1-p) (sub_nonneg.mpr hp.2), mul_add]

private theorem binaryEntropyNats_symm (p : ℝ) :
    binaryEntropyNats (1-p) = binaryEntropyNats p := by
  unfold binaryEntropyNats
  rw [show 1-(1-p) = p by ring]
  ring

theorem binaryDivergence_forward_monotone {p q : ℝ} (hp : p ∈ Set.Icc (2/3 : ℝ) 1)
    (hq : q ∈ Set.Ioc (0 : ℝ) (1/2)) :
    binaryDivergence (2/3) q ≤ binaryDivergence p q := by
  have hq' : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans_lt (by norm_num)⟩
  rw [binaryDivergence_entropy _ hq', binaryDivergence_entropy _ hq']
  have he : binaryEntropyNats p ≤ binaryEntropyNats (2/3) := by
    rw [← binaryEntropyNats_symm p, ← binaryEntropyNats_symm (2/3),
      binaryEntropyNats_bits ⟨by linarith [hp.2], by linarith [hp.1]⟩,
      binaryEntropyNats_bits (by norm_num)]
    refine mul_le_mul_of_nonneg_left (Bridge.binaryEntropy_strictMonoOn.monotoneOn
      (show 1-p ∈ Set.Icc 0 (1/2) from ⟨by linarith [hp.2], by linarith [hp.1]⟩)
      (by norm_num) (by linarith [hp.1])) (log_nonneg (by norm_num))
  have hl : log q ≤ log (1-q) := log_le_log hq.1 (by linarith [hq.2])
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hl)]

/-- The exact binary divergence lower bound after reducing transcript
recovery to the success indicator with a uniform secret. -/
theorem uniform_decoding_forward_lower {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq κ]
    (hcard : 2 ≤ Fintype.card κ) (P : κ → ProbDist α) (Q : ProbDist α)
    (hac : ∀ s, AbsCont (P s) Q) (decode : α → κ)
    (hsucc : ∀ s, (∑ y : α, if decode y = s then (P s).pmf y else 0) ≥ (2/3 : ℝ)) :
    (Fintype.card κ : ℝ) * binaryDivergence (2/3) (1 / Fintype.card κ) ≤
      ∑ s, finiteDivergence (P s).pmf Q.pmf := by
  classical
  let N : ℝ := Fintype.card κ
  have hN : 2 ≤ N := by change 2 ≤ (Fintype.card κ : ℝ); exact_mod_cast hcard
  have hNp : 0 < N := by linarith
  let v : ℝ := 1/N
  have hv : 0 < v := div_pos one_pos hNp
  have hvN : N*v = 1 := by dsimp [v]; field_simp
  let joint (laws : κ → ProbDist α) : ProbDist (κ × α) :=
    ⟨fun z => v*(laws z.1).pmf z.2, fun z => mul_nonneg hv.le ((laws z.1).nonneg z.2), by
      rw [Fintype.sum_prod_type]
      simpa [← mul_sum, ProbDist.sum_one] using hvN⟩
  let JP := joint P
  let JQ := joint (fun _ => Q)
  let hit : κ × α → Bool := fun z => decide (decode z.2 = z.1)
  let p : ℝ := (JP.map hit).pmf true
  have hq : (JQ.map hit).pmf true = v := by
    simp only [ProbDist.map, JQ, joint]
    rw [Fintype.sum_prod_type_right]
    simp only [hit, decide_eq_true_eq, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [← mul_sum, Q.sum_one, mul_one]
  have hp : (2/3 : ℝ) ≤ p := by
    simp only [p, ProbDist.map, JP, joint]
    rw [Fintype.sum_prod_type]
    simp only [hit, decide_eq_true_eq]
    have hterm (s : κ) : v*(2/3) ≤ ∑ y : α, if decode y = s then v*(P s).pmf y else 0 := by
      calc
        _ ≤ v*(∑ y : α, if decode y = s then (P s).pmf y else 0) :=
          mul_le_mul_of_nonneg_left (hsucc s) hv.le
        _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro y hy; split <;> simp_all
    have h := sum_le_sum (fun s (_ : s ∈ univ) => hterm s)
    simp only [sum_const, card_univ, nsmul_eq_mul] at h
    rw [← mul_assoc, hvN, one_mul] at h
    exact h
  have hup : p ≤ 1 := by
    have h := (JP.map hit).sum_one
    rw [Fintype.sum_bool] at h
    linarith [(JP.map hit).nonneg false]
  have hAbs : AbsCont JP JQ := by
    intro z hz
    change v*Q.pmf z.2 = 0 at hz
    exact mul_eq_zero.mpr (Or.inr (hac z.1 z.2 ((mul_eq_zero.mp hz).resolve_left hv.ne')))
  have hb : finiteDivergence (JP.map hit).pmf (JQ.map hit).pmf = binaryDivergence p v := by
    have hP := (JP.map hit).sum_one
    have hQ := (JQ.map hit).sum_one
    rw [Fintype.sum_bool] at hP hQ
    have hP₀ : (JP.map hit).pmf false = 1-p := by dsimp [p]; linarith
    have hQ₀ : (JQ.map hit).pmf false = 1-v := by rw [hq] at hQ; linarith
    rw [finiteDivergence, Fintype.sum_bool, hP₀, hQ₀, hq]
    rfl
  have hJ : finiteDivergence JP.pmf JQ.pmf = v * ∑ s, finiteDivergence (P s).pmf Q.pmf := by
    unfold finiteDivergence
    rw [Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    change v*(P s).pmf y * log (v*(P s).pmf y / (v*Q.pmf y)) =
      v*((P s).pmf y*log ((P s).pmf y / Q.pmf y))
    rw [mul_div_mul_left _ _ hv.ne', mul_assoc]
  have hv₂ : v ≤ 1/2 := by
    dsimp [v]
    exact (div_le_iff₀ hNp).2 (by linarith)
  have h := divergence_dataProcessing JP JQ hAbs hit
  rw [hb, hJ] at h
  have hh := mul_le_mul_of_nonneg_left ((binaryDivergence_forward_monotone ⟨hp,hup⟩ ⟨hv,hv₂⟩).trans h) hNp.le
  rw [← mul_assoc, hvN, one_mul] at hh
  exact hh


private theorem productLaw_total {m : ℕ} {β : Type*} [Fintype β]
    (P : Fin m → β → ℝ) (hP : ∀ j, ∑ y, P j y = 1) :
    (∑ y : Fin m → β, ∏ j, P j (y j)) = 1 := by
  classical
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  simp [hP]

set_option maxHeartbeats 500000 in
/-- The exact sample lower bound of Theorem 1 for simultaneous
deterministic protocols, with the actual noisy-parity product laws. -/
theorem deterministic_simultaneous_lower {n k b m : ℕ} {η : ℝ} (hb : 1 ≤ b)
    (hcount : 2 ≤ n.choose k) (hη : η ∈ Set.Ico (0 : ℝ) (1/2))
    (M : Fin m → Example n → Fin (2^b))
    (decode : (Fin m → Fin (2^b)) → ↥(secrets n k))
    (hsucc : ∀ S : ↥(secrets n k),
      (∑ y : Fin m → Fin (2^b), if decode y = S then
        ∏ j, messageMass (lpnMass S η) (M j) (y j) else 0) ≥ (2/3 : ℝ)) :
    binaryDivergence (2/3) (1/(n.choose k : ℝ)) / (1-2*η)^2 *
      ((n.choose k : ℝ)/F n k b) ≤ m := by
  classical
  let q (j : Fin m) := messageMass (nullMass n) (M j)
  let p (S : ↥(secrets n k)) (j : Fin m) := messageMass (lpnMass S η) (M j)
  let Q : ProbDist (Fin m → Fin (2^b)) := ⟨fun y => ∏ j, q j (y j),
    fun y => prod_nonneg fun j _ => messageMass_nonneg (nullMass_nonneg n) (M j) (y j),
    productLaw_total q (fun j => (messageMass_total _ _).trans (nullMass_total n))⟩
  let P (S : ↥(secrets n k)) : ProbDist (Fin m → Fin (2^b)) := ⟨fun y => ∏ j, p S j (y j),
    fun y => prod_nonneg fun j _ => messageMass_nonneg
      (lpnMass_nonneg S ⟨hη.1, hη.2.le.trans (by norm_num)⟩) (M j) (y j),
    productLaw_total (p S) (fun j => by
      dsimp [p]; rw [messageMass_total, lpnMass_total])⟩
  have hac (S : ↥(secrets n k)) : AbsCont (P S) Q := by
    intro y hy
    change ∏ j, q j (y j) = 0 at hy
    obtain ⟨j, hj, hzero⟩ := Finset.prod_eq_zero_iff.mp hy
    change ∏ j, p S j (y j) = 0
    apply Finset.prod_eq_zero hj
    change messageMass (lpnMass S η) (M j) (y j) = 0
    rw [lpnMessage_eq_density, show messageMass (nullMass n) (M j) (y j) = 0 from hzero, zero_mul]
  have hcard : Fintype.card ↥(secrets n k) = n.choose k := by simp
  have hl := uniform_decoding_forward_lower (hcard.symm ▸ hcount) P Q hac decode hsucc
  rw [hcard] at hl
  have hu := simultaneous_forward_sum_le (n := n) (k := k) (b := b) (m := m) hη M
  have hsum : ∑ S : ↥(secrets n k), finiteDivergence (P S).pmf Q.pmf =
      ∑ S ∈ secrets n k, finiteDivergence
        (fun y : Fin m → Fin (2^b) => ∏ j, messageMass (lpnMass S η) (M j) (y j))
        (fun y : Fin m → Fin (2^b) => ∏ j, messageMass (nullMass n) (M j) (y j)) := by
    exact Finset.sum_coe_sort (secrets n k) (fun S => finiteDivergence
      (fun y : Fin m → Fin (2^b) => ∏ j, messageMass (lpnMass S η) (M j) (y j))
      (fun y => ∏ j, messageMass (nullMass n) (M j) (y j)))
  rw [hsum] at hl
  have h := hl.trans hu
  have hk : k ≤ n := by by_contra! h; rw [Nat.choose_eq_zero_of_lt h] at hcount; omega
  have hF : 0 < F n k b := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hk hb)
  have hρ : 0 < 1-2*η := by linarith [hη.2]
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos (pow_pos hρ 2) hF)]
  convert h using 1 <;> ring

end
end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
