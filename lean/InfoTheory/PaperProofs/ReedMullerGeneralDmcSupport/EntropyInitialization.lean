import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.TwoPhaseBoosting
import InfoTheory.Bridge.ContinuityAndShearer

/-! Entropy of the actual output block and its leave-one-out decomposition. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2

private noncomputable local instance rmEntropyCodeFintype (m r : ℕ) :
    Fintype (reedMullerCode m r) := by classical infer_instance

/-- The memoryless block channel with the Reed–Muller code as its input alphabet. -/
noncomputable def reedMullerBlockChannel {m r k : ℕ} (W : DMC Bool (Fin k)) :
    DMC (reedMullerCode m r) (Point m → Fin k) where
  trans c y := ∏ i, W.trans (decide (c.val i = 1)) (y i)
  nonneg c y := prod_nonneg fun _ _ => W.nonneg _ _
  sum_one c := by
    rw [← Fintype.prod_sum]
    simp only [W.sum_one, prod_const_one]

/-- The exact joint law obtained by feeding a uniform codeword to the memoryless block channel. -/
noncomputable def reedMullerJointLaw {m r k : ℕ} (W : DMC Bool (Fin k)) : ProbDist (JointState m r k) :=
  (reedMullerBlockChannel W).joint ProbDist.uniform

/-- The probability distribution interface uses exactly the same masses as
the preceding developments on the positive joint support. -/
theorem reedMullerJointLaw_pmf {m r k : ℕ} (W : DMC Bool (Fin k)) (a : JointState m r k) :
    (reedMullerJointLaw W).pmf a = jointAtom W a := by
  classical
  simp only [reedMullerJointLaw, DMC.joint, ProbDist.uniform, reedMullerBlockChannel, jointAtom,
    Nat.card_eq_fintype_card]

/-- The manuscript's full marginal channel-output law. -/
noncomputable def reedMullerOutputLaw {m r k : ℕ} (W : DMC Bool (Fin k)) : ProbDist (Point m → Fin k) :=
  (reedMullerJointLaw (r := r) W).snd

private theorem card_point (m : ℕ) : Fintype.card (Point m) = 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Enumerate the actual evaluation coordinates for the finite entropy sum. -/
noncomputable def coordinateEnumeration (m : ℕ) : Point m ≃ Fin (2 ^ m) :=
  (Fintype.equivFin (Point m)).trans (Fin.castOrderIso (card_point m)).toEquiv

/-- Reindex a full observed word by the binary evaluation-coordinate enumeration. -/
noncomputable def outputEnumeration (m k : ℕ) : (Point m → Fin k) ≃ (Fin (2 ^ m) → Fin k) :=
  (coordinateEnumeration m).arrowCongr (Equiv.refl (Fin k))

/-- The same output law with its coordinates indexed by `Fin (2 ^ m)`. -/
noncomputable def indexedReedMullerOutputLaw {m r k : ℕ} (W : DMC Bool (Fin k)) : ProbDist (Fin (2 ^ m) → Fin k) :=
  (reedMullerOutputLaw (r := r) W).map (outputEnumeration m k)

/-- Enumerating the positions leaves the full output entropy unchanged. -/
theorem indexedReedMullerOutputLaw_entropy {m r k : ℕ} (W : DMC Bool (Fin k)) :
    shannonEntropy (indexedReedMullerOutputLaw (m := m) (r := r) W) =
      shannonEntropy (reedMullerOutputLaw (m := m) (r := r) W) :=
  shannonEntropy_map_equiv (outputEnumeration m k) (reedMullerOutputLaw (r := r) W)

private abbrev OtherIndices {N : ℕ} (i : Fin N) := (univ.erase i : Finset (Fin N))

private def splitCoordinate {N k : ℕ} (i : Fin N) : (Fin N → Fin k) ≃ Fin k × (OtherIndices i → Fin k) where
  toFun y := (y i, fun j => y j.val)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, mem_erase.mpr ⟨h, mem_univ _⟩⟩
  left_inv y := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j
      have h : j.val ≠ i := (mem_erase.mp j.property).1
      simp [h]

/-- The first marginal is the pushforward to the first coordinate. -/
theorem rm_marginal_fst_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.fst = P.map Prod.fst := by
  classical
  unfold ProbDist.fst ProbDist.map
  congr
  funext a
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single a]
  · simp
  · intro b _ h
    simp [h]
  · intro ha
    exact False.elim (ha (mem_univ a))

/-- The second marginal is the pushforward to the second coordinate. -/
theorem rm_marginal_snd_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.snd = P.map Prod.snd := by
  classical
  unfold ProbDist.snd ProbDist.map
  congr
  funext b
  rw [Fintype.sum_prod_type]
  simp only [sum_ite_eq', ite_eq_left (mem_univ _)]

/-- The joint law of a selected output coordinate and all remaining coordinates. -/
noncomputable def outputCoordinatePair {N k : ℕ} (P : ProbDist (Fin N → Fin k)) (i : Fin N) :
    ProbDist (Fin k × (OtherIndices i → Fin k)) := P.map (splitCoordinate i)

private theorem coordinate_mutualInfo_eq {N k : ℕ} (P : ProbDist (Fin N → Fin k)) (i : Fin N) :
    mutualInfo (outputCoordinatePair P i) =
      shannonEntropy (P.map (fun y => y i)) + subsetEntropy P (univ.erase i) - shannonEntropy P := by
  have hF : (outputCoordinatePair P i).fst = P.map (fun y => y i) := by
    rw [rm_marginal_fst_eq_map, outputCoordinatePair, map_comp_eq]
    rfl
  have hS : (outputCoordinatePair P i).snd = P.map (fun y (j : OtherIndices i) => y j.val) := by
    rw [rm_marginal_snd_eq_map, outputCoordinatePair, map_comp_eq]
    rfl
  rw [mutualInfo, hF, hS, outputCoordinatePair, shannonEntropy_map_equiv]
  rfl

/-- The leave-one-out entropy sum used in the initialization, written in
terms of the exact finite joint distributions of the coordinate pairs. -/
theorem entropy_le_leave_one_out_mutualInfo_sum {N k : ℕ} (P : ProbDist (Fin N → Fin k)) (hN : 0 < N) :
    (∑ i : Fin N, shannonEntropy (P.map (fun y => y i))) - shannonEntropy P ≤
      ∑ i, mutualInfo (outputCoordinatePair P i) := by
  classical
  have hCov (j : Fin N) : N - 1 ≤ ((univ : Finset (Fin N)).filter (fun i => j ∈ univ.erase i)).card := by
    have hEq : (univ : Finset (Fin N)).filter (fun i => j ∈ univ.erase i) = univ.erase j := by
      ext i
      simp [ne_comm]
    rw [hEq, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hSh := shearer_inequality P (fun i : Fin N => univ.erase i) (N - 1) hCov
  rw [Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one] at hSh
  simp only [coordinate_mutualInfo_eq, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hSh]

/-- The EXIT sum inequality for the actual indexed Reed–Muller output
vector. Every pair uses the same memoryless product law and uniform codeword. -/
theorem rm_output_entropy_le_leave_one_out_sum {m r k : ℕ} (W : DMC Bool (Fin k)) :
    (∑ i : Fin (2 ^ m), shannonEntropy ((indexedReedMullerOutputLaw (r := r) W).map (fun y => y i))) -
      shannonEntropy (reedMullerOutputLaw (m := m) (r := r) W) ≤
    ∑ i : Fin (2 ^ m), mutualInfo (outputCoordinatePair (indexedReedMullerOutputLaw (r := r) W) i) := by
  rw [← indexedReedMullerOutputLaw_entropy (m := m) (r := r) W]
  exact entropy_le_leave_one_out_mutualInfo_sum (indexedReedMullerOutputLaw (m := m) (r := r) W) (by positivity)

/-- A small extrinsic posterior second moment implies the exact lower bound
on bit-MAP error obtained from the final inequality of Lemma 6. -/
theorem extrinsic_bit_error_ge_one_sub_sqrt {m r k : ℕ} (W : DMC Bool (Fin k)) :
    (1 - Real.sqrt (extrinsicPosteriorSecondMoment (m := m) (r := r) W)) / 2 ≤
      extrinsicBitError (m := m) (r := r) W := by
  rw [extrinsic_bit_map_formula]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (mean_abs_extrinsic_posterior_le_sqrt W) _) (by norm_num)

run_cmd do
  for result in #[``reedMullerJointLaw_pmf, ``indexedReedMullerOutputLaw_entropy,
      ``entropy_le_leave_one_out_mutualInfo_sum, ``rm_output_entropy_le_leave_one_out_sum,
      ``extrinsic_bit_error_ge_one_sub_sqrt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
