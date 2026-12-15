import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.EntropyInitialization
import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Known.Entropy

/-! The product-channel information contribution to entropy initialization. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2

private noncomputable local instance rmMemorylessCodeFintype (m r : ℕ) :
    Fintype (reedMullerCode m r) := by classical infer_instance

private noncomputable def codewordBits {m r : ℕ} (c : reedMullerCode m r) (i : Fin (2 ^ m)) : Bool :=
  decide (c.val ((coordinateEnumeration m).symm i) = 1)

/-- The indexed word law, with each binary field symbol represented as a channel input bit. -/
noncomputable def indexedReedMullerWordLaw (m r : ℕ) : ProbDist (Fin (2 ^ m) → Bool) :=
  (ProbDist.uniform : ProbDist (reedMullerCode m r)).map codewordBits

private theorem codewordBit_eq_bool {m r : ℕ} (c : reedMullerCode m r) (i : Fin (2 ^ m)) (b : Bool) :
    codewordBits c i = b ↔ c.val ((coordinateEnumeration m).symm i) = if b then 1 else 0 := by
  have h : ∀ x : ZMod 2, (decide (x = 1) = b) ↔ x = (if b then 1 else 0) := by decide +revert
  exact h _

/-- Every input coordinate of the uniformly chosen codeword is fair. -/
theorem indexedReedMullerWordLaw_coord (m r : ℕ) (i : Fin (2 ^ m)) :
    (indexedReedMullerWordLaw m r).map (fun x => x i) = ProbDist.uniform := by
  classical
  rw [indexedReedMullerWordLaw, map_comp_eq]
  unfold ProbDist.map ProbDist.uniform
  congr
  funext b
  change (∑ c : reedMullerCode m r, @ite ℝ (codewordBits c i = b) (Classical.propDecidable _)
      (1 / (Fintype.card (reedMullerCode m r) : ℝ)) 0) = _
  rw [← Nat.card_eq_fintype_card]
  rw [Fintype.card_bool]
  apply Eq.trans _ (uniform_codeword_bit_at (m := m) (r := r) ((coordinateEnumeration m).symm i) (if b then 1 else 0))
  apply sum_congr rfl
  intro c _
  by_cases h : codewordBits c i = b
  · simp only [h, (codewordBit_eq_bool c i b).mp h, ite_true]
  · have h' : ¬ c.val ((coordinateEnumeration m).symm i) = (if b then 1 else 0) :=
      fun hb => h ((codewordBit_eq_bool c i b).mpr hb)
    simp only [h, h', ite_false]

/-- Sending the indexed codeword bits through the product channel gives exactly
the indexed output law used by the leave-one-out entropy sum. -/
theorem indexedReedMullerOutputLaw_eq_power {m r k : ℕ} (W : DMC Bool (Fin k)) :
    indexedReedMullerOutputLaw (m := m) (r := r) W = ((W.power (2 ^ m)).joint (indexedReedMullerWordLaw m r)).snd := by
  classical
  let e := outputEnumeration m k
  unfold indexedReedMullerOutputLaw reedMullerOutputLaw ProbDist.map
  congr
  funext z
  change (∑ y, @ite ℝ (e y = z) (Classical.propDecidable _) ((reedMullerJointLaw (r := r) W).snd.pmf y) 0) = _
  rw [sum_eq_single (e.symm z)]
  · rw [ite_eq_left (e.apply_symm_apply z)]
    change (∑ c : reedMullerCode m r, (reedMullerJointLaw (r := r) W).pmf (c,e.symm z)) =
      ∑ x : Fin (2 ^ m) → Bool, (indexedReedMullerWordLaw m r).pmf x * (W.power (2 ^ m)).trans x z
    unfold indexedReedMullerWordLaw
    rw [← sum_pmf_mul_comp (ProbDist.uniform : ProbDist (reedMullerCode m r)) codewordBits]
    simp only [reedMullerJointLaw, DMC.joint, reedMullerBlockChannel, DMC.power]
    apply sum_congr rfl
    intro c _
    congr 1
    let q (x : Point m) := W.trans (decide (c.val x = 1)) ((e.symm z) x)
    calc
      _ = ∏ i, q ((coordinateEnumeration m).symm i) := ((coordinateEnumeration m).symm.prod_comp q).symm
      _ = _ := by
        apply prod_congr rfl
        intro i _
        change W.trans (codewordBits c i) (z ((coordinateEnumeration m) ((coordinateEnumeration m).symm i))) = _
        rw [Equiv.apply_symm_apply]
  · intro y _ h
    exact ite_eq_right fun h' => h (e.eq_symm_apply.mpr h')
  · intro h
    exact False.elim (h (mem_univ _))

/-- The memoryless-channel identity relating the full block output entropy,
its single-site mutual informations, and codeword entropy. -/
theorem rm_output_total_correlation_lower_bound {m r k : ℕ} (W : DMC Bool (Fin k)) :
    (2 : ℝ)^m * W.mutualInfo ProbDist.uniform -
      shannonEntropy (ProbDist.uniform : ProbDist (reedMullerCode m r)) ≤
      (∑ i : Fin (2 ^ m), shannonEntropy ((indexedReedMullerOutputLaw (r := r) W).map (fun y => y i))) -
        shannonEntropy (reedMullerOutputLaw (m := m) (r := r) W) := by
  classical
  let P := indexedReedMullerWordLaw m r
  let C := W.power (2 ^ m)
  let q (x : Bool) := shannonEntropy (dmcRow W x)
  let U : ProbDist Bool := ProbDist.uniform
  have hRow (x : Fin (2 ^ m) → Bool) : shannonEntropy (dmcRow C x) = ∑ i, q (x i) :=
    shannonEntropy_piProdDist (2 ^ m) (fun i => dmcRow W (x i))
  have hAvg : (∑ x : Fin (2 ^ m) → Bool, P.pmf x * shannonEntropy (dmcRow C x)) =
      (2 : ℝ)^m * (∑ b : Bool, U.pmf b * q b) := by
    simp_rw [hRow, mul_sum]
    rw [sum_comm]
    have h₁ (i : Fin (2 ^ m)) : (∑ x, P.pmf x * q (x i)) = ∑ b : Bool, U.pmf b * q b := by
      rw [sum_pmf_mul_comp, indexedReedMullerWordLaw_coord]
    simp only [h₁, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_sum]
  have hCoord (i : Fin (2 ^ m)) : ((indexedReedMullerOutputLaw (r := r) W).map (fun y => y i)) = (W.joint U).snd := by
    rw [indexedReedMullerOutputLaw_eq_power, dmcPower_output_coord_marginal, indexedReedMullerWordLaw_coord]
  have hLocal : W.mutualInfo U = shannonEntropy (W.joint U).snd - ∑ b : Bool, U.pmf b * q b := by
    unfold DMC.mutualInfo mutualInfo
    rw [dmc_joint_fst, dmc_joint_shannonEntropy]
    ring
  have hWhole : shannonEntropy ((C.joint P).snd) ≤
      shannonEntropy (ProbDist.uniform : ProbDist (reedMullerCode m r)) + (2 : ℝ)^m * (∑ b : Bool, U.pmf b * q b) := by
    have h₁ : shannonEntropy ((C.joint P).snd) ≤ shannonEntropy (C.joint P) := by
      rw [rm_marginal_snd_eq_map]
      exact shannonEntropy_map_le _ _
    rw [dmc_joint_shannonEntropy, hAvg] at h₁
    exact h₁.trans (add_le_add (shannonEntropy_map_le _ _) le_rfl)
  rw [← indexedReedMullerOutputLaw_entropy (m := m) (r := r) W, hLocal]
  simp_rw [hCoord]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [indexedReedMullerOutputLaw_eq_power]
  linarith only [hWhole]

/-- The averaged EXIT lower bound before identifying the coordinates by translation. -/
theorem rm_leave_one_out_sum_ge_uniform_info {m r k : ℕ} (W : DMC Bool (Fin k)) :
    (2 : ℝ)^m * W.mutualInfo ProbDist.uniform -
      shannonEntropy (ProbDist.uniform : ProbDist (reedMullerCode m r)) ≤
        ∑ i : Fin (2 ^ m), mutualInfo (outputCoordinatePair (indexedReedMullerOutputLaw (r := r) W) i) :=
  (rm_output_total_correlation_lower_bound W).trans (rm_output_entropy_le_leave_one_out_sum W)

run_cmd do
  for result in #[``indexedReedMullerWordLaw_coord, ``indexedReedMullerOutputLaw_eq_power,
      ``rm_output_total_correlation_lower_bound, ``rm_leave_one_out_sum_ge_uniform_info] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
