import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.AffineOutputLaw
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MemorylessEntropyInitialization
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.BinomialRate

/-! The leave-one-out entropy sum equals its origin term times blocklength. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Other {N : ℕ} (i : Fin N) := (univ.erase i : Finset (Fin N))

private def otherEquiv {N : ℕ} (A : Fin N ≃ Fin N) (i : Fin N) : Other i ≃ Other (A i) :=
  A.subtypeEquiv fun j => by simp [A.injective.eq_iff]

private def relabelPairEquiv {N k : ℕ} (A : Fin N ≃ Fin N) (i : Fin N) :
    (Fin k × (Other (A i) → Fin k)) ≃ (Fin k × (Other i → Fin k)) :=
  (Equiv.refl (Fin k)).prodCongr ((otherEquiv A i).symm.arrowCongr (Equiv.refl (Fin k)))

private theorem mutualInfo_relabel_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (e : β ≃ γ) : mutualInfo (P.map ((Equiv.refl α).prodCongr e)) = mutualInfo P := by
  have hF : (P.map ((Equiv.refl α).prodCongr e)).fst = P.fst := by
    rw [rm_marginal_fst_eq_map, rm_marginal_fst_eq_map P, map_comp_eq]
    rfl
  have hS : (P.map ((Equiv.refl α).prodCongr e)).snd = P.snd.map e := by
    rw [rm_marginal_snd_eq_map, rm_marginal_snd_eq_map P, map_comp_eq, map_comp_eq]
    rfl
  rw [mutualInfo, hF, hS, shannonEntropy_map_equiv, shannonEntropy_map_equiv]
  rfl

private theorem coordinatePair_relabel {N k : ℕ} (P : ProbDist (Fin N → Fin k)) (A : Fin N ≃ Fin N) (i : Fin N) :
    outputCoordinatePair (P.map (fun y j => y (A j))) i = (outputCoordinatePair P (A i)).map (relabelPairEquiv A i) := by
  unfold outputCoordinatePair
  rw [map_comp_eq, map_comp_eq]
  rfl

private noncomputable def indexedTranslate {m : ℕ} (v : Point m) : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
  ((coordinateEnumeration m).symm.trans (coordinateTranslate v)).trans (coordinateEnumeration m)

/-- The actual indexed output law is invariant under every coordinate translation. -/
theorem indexedReedMullerOutputLaw_translate {m r k : ℕ} (W : DMC Bool (Fin k)) (v : Point m) :
    (indexedReedMullerOutputLaw (r := r) W).map (fun y j => y (indexedTranslate v j)) =
      indexedReedMullerOutputLaw (r := r) W := by
  unfold indexedReedMullerOutputLaw
  have h : ((reedMullerOutputLaw (r := r) W).map (outputEnumeration m k)).map (fun y j => y (indexedTranslate v j)) =
      ((reedMullerOutputLaw (r := r) W).map (translateOutput v)).map (outputEnumeration m k) := by
    rw [map_comp_eq, map_comp_eq]
    congr 1
    funext y j
    change y ((coordinateEnumeration m).symm (coordinateEnumeration m (((coordinateEnumeration m).symm j) + v))) =
      y (((coordinateEnumeration m).symm j) + v)
    rw [Equiv.symm_apply_apply]
  exact h.trans (by rw [reedMullerOutputLaw_map_translate])

/-- The entropy-initialization pair on the actual joint law, with the
origin's output and its punctured observation. -/
noncomputable def originOutputPairLaw {m r k : ℕ} (W : DMC Bool (Fin k)) : ProbDist (Fin k × PuncturedOutput m k) :=
  (reedMullerOutputLaw (r := r) W).map (fun y => (y 0, punctureOutput y))

private noncomputable def originIndex (m : ℕ) : Fin (2 ^ m) := coordinateEnumeration m 0

private noncomputable def originOtherEquiv (m : ℕ) : NonOrigin m ≃ Other (originIndex m) :=
  (coordinateEnumeration m).subtypeEquiv fun j => by simp [originIndex, (coordinateEnumeration m).injective.eq_iff]

private theorem indexed_origin_pair {m r k : ℕ} (W : DMC Bool (Fin k)) :
    outputCoordinatePair (indexedReedMullerOutputLaw (r := r) W) (originIndex m) =
      (originOutputPairLaw (r := r) W).map
        ((Equiv.refl (Fin k)).prodCongr ((originOtherEquiv m).arrowCongr (Equiv.refl (Fin k)))) := by
  unfold outputCoordinatePair indexedReedMullerOutputLaw originOutputPairLaw
  rw [map_comp_eq, map_comp_eq]
  congr 1
  funext y
  apply Prod.ext
  · change y ((coordinateEnumeration m).symm (coordinateEnumeration m 0)) = y 0
    rw [Equiv.symm_apply_apply]
  · funext j
    change y ((coordinateEnumeration m).symm j.val) = y ((originOtherEquiv m).symm j).val
    rfl

/-- Translation invariance identifies every leave-one-out term with the
mutual information of the origin output and the punctured output. -/
theorem rm_coordinate_mutualInfo_eq_origin {m r k : ℕ} (W : DMC Bool (Fin k)) (i : Fin (2 ^ m)) :
    mutualInfo (outputCoordinatePair (indexedReedMullerOutputLaw (r := r) W) i) =
      mutualInfo (originOutputPairLaw (m := m) (r := r) W) := by
  let P := indexedReedMullerOutputLaw (m := m) (r := r) W
  let v := (coordinateEnumeration m).symm i
  let A := indexedTranslate v
  have hi : A (originIndex m) = i := by
    change coordinateEnumeration m ((coordinateEnumeration m).symm (coordinateEnumeration m 0) + v) = i
    rw [Equiv.symm_apply_apply, zero_add, Equiv.apply_symm_apply]
  have he := congrArg mutualInfo (coordinatePair_relabel P A (originIndex m))
  rw [indexedReedMullerOutputLaw_translate W v, relabelPairEquiv, mutualInfo_relabel_snd, hi] at he
  exact he.symm.trans (by rw [indexed_origin_pair W, mutualInfo_relabel_snd])

/-- Exact origin normalization of the leave-one-out entropy sum on the
manuscript's Reed–Muller output law. -/
theorem rm_leave_one_out_sum_eq_origin_mul {m r k : ℕ} (W : DMC Bool (Fin k)) :
    (∑ i : Fin (2 ^ m), mutualInfo (outputCoordinatePair (indexedReedMullerOutputLaw (r := r) W) i)) =
      (2 : ℝ)^m * mutualInfo (originOutputPairLaw (m := m) (r := r) W) := by
  simp only [rm_coordinate_mutualInfo_eq_origin, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private noncomputable local instance rmExitCodeFintype (m r : ℕ) :
    Fintype (reedMullerCode m r) := by classical infer_instance

/-- The dimension bound from the generators in the printed Reed–Muller degree range. -/
theorem rm_finrank_le_binomial_sum (m r : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode m r) ≤ ∑ j ∈ range (r + 1), m.choose j := by
  classical
  let S := (range (r+1)).biUnion fun j => (univ : Finset (Fin m)).powersetCard j
  have hS (T : Finset (Fin m)) : T ∈ S ↔ T.card ≤ r := by
    simp only [S, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun ⟨j, hj, hT⟩ => by omega, fun h => ⟨T.card, by omega, rfl⟩⟩
  have hCode : reedMullerCode m r = Submodule.span (ZMod 2) (↑(S.image (rmMonomial m)) : Set (Point m → ZMod 2)) := by
    unfold reedMullerCode
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, mem_coe, mem_image, hS]
    exact ⟨fun ⟨T, hT, hw⟩ => ⟨T, hT, hw.symm⟩, fun ⟨T, hT, hw⟩ => ⟨T, hT, hw.symm⟩⟩
  rw [hCode]
  refine (finrank_span_finset_le_card (R := ZMod 2) _).trans ((card_image_le).trans ?_)
  unfold S
  exact Finset.card_biUnion_le.trans_eq (by simp only [card_powersetCard, card_univ, Fintype.card_fin])

private theorem rm_uniform_code_entropy_eq_finrank (m r : ℕ) :
    shannonEntropy (ProbDist.uniform : ProbDist (reedMullerCode m r)) =
      (Module.finrank (ZMod 2) (reedMullerCode m r) : ℝ) := by
  classical
  let E := (Module.finBasis (ZMod 2) (reedMullerCode m r)).equivFun.toEquiv
  have hC : Fintype.card (reedMullerCode m r) = 2 ^ Module.finrank (ZMod 2) (reedMullerCode m r) := by
    rw [Fintype.card_congr E, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [InfoTheory.Known.shannonEntropy_uniform, hC, Nat.cast_pow, Nat.cast_ofNat]
  unfold log2
  rw [Real.log_pow]
  field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne']

/-- The first inequality of Lemma 6, on the original origin and punctured
output distribution and with the printed normalized binomial rate. -/
theorem origin_output_mutualInfo_ge_info_sub_rate {m r k : ℕ} (W : DMC Bool (Fin k)) :
    W.mutualInfo ProbDist.uniform - binomialRate m r ≤ mutualInfo (originOutputPairLaw (m := m) (r := r) W) := by
  classical
  have h := rm_leave_one_out_sum_ge_uniform_info (m := m) (r := r) W
  rw [rm_leave_one_out_sum_eq_origin_mul W, rm_uniform_code_entropy_eq_finrank] at h
  have hCard : (Module.finrank (ZMod 2) (reedMullerCode m r) : ℝ) ≤ ∑ j ∈ range (r + 1), (m.choose j : ℝ) := by
    exact_mod_cast rm_finrank_le_binomial_sum m r
  have hp : 0 < (2 : ℝ)^m := by positivity
  unfold binomialRate
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = (2 : ℝ)^m * W.mutualInfo ProbDist.uniform - ∑ j ∈ range (r + 1), (m.choose j : ℝ) := by
      rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
    _ ≤ _ := (sub_le_sub_left hCard _).trans h

run_cmd do
  for result in #[``indexedReedMullerOutputLaw_translate, ``rm_coordinate_mutualInfo_eq_origin,
      ``rm_leave_one_out_sum_eq_origin_mul, ``rm_finrank_le_binomial_sum,
      ``origin_output_mutualInfo_ge_info_sub_rate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
