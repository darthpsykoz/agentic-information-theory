import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Recurrence
import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.BinaryDegree
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Walsh projection mass and Parseval's bound on the final classical list. -/

open Finset Matrix
open scoped RealInnerProductSpace

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

private theorem walsh_mul {n : ℕ} (a b z : Word n) :
    walshCharacter a z * walshCharacter b z = walshCharacter (a+b) z := by
  unfold walshCharacter
  rw [add_dotProduct, binarySign_add]

private theorem walsh_translate {n : ℕ} (a z w : Word n) :
    walshCharacter a (z+w) = walshCharacter a z * walshCharacter a w := by
  rw [walshCharacter, dotProduct_add, binarySign_add]
  rfl

theorem walsh_sum {n : ℕ} (a : Word n) :
    ∑ z : Word n, walshCharacter a z = if a = 0 then (Fintype.card (Word n) : ℝ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha,walshCharacter,binarySign,dotProduct]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    let v : Word n := Pi.single i 1
    have hv : walshCharacter a v = -1 := by
      unfold walshCharacter binarySign
      rw [dotProduct_comm]
      have he : dotProduct v a = a i := by
        unfold dotProduct
        rw [sum_eq_single i]
        · simp [v]
        · intro j _ hj
          simp [v, Pi.single_eq_of_ne hj]
        · simp
      simp [he, hi]
    have h := Equiv.sum_comp (Equiv.addLeft v) (walshCharacter a)
    change (∑ z : Word n, walshCharacter a (v+z)) = _ at h
    simp_rw [walsh_translate, hv, neg_one_mul, sum_neg_distrib] at h
    rw [ite_eq_right ha]
    linarith

noncomputable def walshRow {n : ℕ} (a : Word n) : Rows (Word n) :=
  WithLp.toLp 2 (walshCharacter a)

noncomputable def walshUnit {n : ℕ} (a : Word n) : Rows (Word n) :=
  ((Real.sqrt (Fintype.card (Word n)))⁻¹ : ℝ) • walshRow a

private theorem walshRow_inner {n : ℕ} (a b : Word n) :
    ⟪walshRow a, walshRow b⟫ =
      if a = b then (Fintype.card (Word n) : ℝ) else 0 := by
  have hab : a+b = 0 ↔ a=b := by
    rw [add_eq_zero_iff_eq_neg]
    have hb : -b = b := by
      funext i
      exact ZModModule.neg_eq_self (b i)
    rw [hb]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change (∑ z, walshCharacter b z * walshCharacter a z) = _
  simp_rw [mul_comm (walshCharacter b _), walsh_mul, walsh_sum, hab]

theorem walshUnit_orthonormal (n : ℕ) : Orthonormal ℝ (walshUnit : Word n → Rows (Word n)) := by
  rw [orthonormal_iff_ite]
  intro a b
  have hN : (0 : ℝ) < Fintype.card (Word n) := by exact_mod_cast Fintype.card_pos
  unfold walshUnit
  rw [real_inner_smul_left, real_inner_smul_right, walshRow_inner]
  split_ifs
  · rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  · simp

noncomputable def walshBasis (n : ℕ) : OrthonormalBasis (Word n) ℝ (Rows (Word n)) :=
  OrthonormalBasis.mk (walshUnit_orthonormal n)
    ((walshUnit_orthonormal n).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [finrank_euclideanSpace])).ge

@[simp] theorem walshBasis_apply (n : ℕ) (a : Word n) : walshBasis n a = walshUnit a := by
  simp [walshBasis, OrthonormalBasis.coe_mk]

/-- This is the squared projection of a unit Walsh character under the uniform law. -/
noncomputable def walshProjectionMass {n : ℕ} (W : Submodule ℝ (Rows (Word n))) (a : Word n) : ℝ :=
  ‖W.starProjection (walshUnit a)‖^2

/-- Parseval's exact mass identity for the final list. -/
theorem walshProjectionMass_sum {n : ℕ} (W : Submodule ℝ (Rows (Word n))) :
    ∑ a, walshProjectionMass W a = Module.finrank ℝ W := by
  let B := stdOrthonormalBasis ℝ W
  have hsingle (a : Word n) :
      walshProjectionMass W a = ∑ i, ⟪(B i : Rows (Word n)), walshUnit a⟫ ^ 2 := by
    unfold walshProjectionMass
    rw [Submodule.starProjection_apply]
    change ‖W.orthogonalProjectionOnto (walshUnit a)‖^2 = _
    rw [← B.sum_sq_inner_right]
    apply sum_congr rfl
    intro i _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp_rw [hsingle]
  rw [sum_comm]
  calc
    _ = ∑ _i : Fin (Module.finrank ℝ W), (1 : ℝ) := by
      apply sum_congr rfl
      intro i _
      simp_rw [← walshBasis_apply]
      rw [(walshBasis n).sum_sq_inner_left]
      change ‖B i‖^2 = 1
      rw [B.orthonormal.norm_eq_one, one_pow]
    _ = _ := by simp

noncomputable def walshList {n : ℕ} (W : Submodule ℝ (Rows (Word n))) (threshold : ℝ) :
    Finset (Word n) := by
  classical
  exact univ.filter fun a => threshold ≤ walshProjectionMass W a

/-- Both the one-half cutoff of Theorem 1 and the one-minus-tolerance cutoff
of Corollary 1 follow from the same candidate-list estimate. -/
theorem walshList_card_le {n : ℕ} (W : Submodule ℝ (Rows (Word n))) {threshold : ℝ}
    (ht : 0 < threshold) :
    ((walshList W threshold).card : ℝ) ≤ (Module.finrank ℝ W : ℝ) / threshold := by
  classical
  apply (le_div_iff₀ ht).mpr
  rw [← walshProjectionMass_sum W]
  calc
    _ = ∑ _a ∈ walshList W threshold, threshold := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ walshList W threshold, walshProjectionMass W a :=
      sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem walshProjectionMass_unnormalized {n : ℕ} (W : Submodule ℝ (Rows (Word n))) (a : Word n) :
    walshProjectionMass W a = ‖W.starProjection (walshRow a)‖^2 / Fintype.card (Word n) := by
  unfold walshProjectionMass walshUnit
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]

/-- An affine row's frequency belongs to the public list exactly when its
projection error is at most the complementary tolerance. -/
theorem walshList_mem_iff_error {n : ℕ} (W : Submodule ℝ (Rows (Word n)))
    (c : ZMod 2) (a : Word n) (τ : ℝ) :
    a ∈ walshList W (1-τ) ↔ projectionError W (binarySign c • walshRow a) ≤ τ := by
  classical
  have hN : (0 : ℝ) < Fintype.card (Word n) := by exact_mod_cast Fintype.card_pos
  let s := binarySign c • walshRow a
  have hs : ‖s‖^2 = (Fintype.card (Word n) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ _z : Word n, (1 : ℝ) := by
        apply sum_congr rfl
        intro z _
        change (binarySign c * walshCharacter a z)^2 = 1
        rw [mul_pow, binarySign_sq]
        simpa only [one_mul, walshCharacter] using binarySign_sq (dotProduct a z)
      _ = _ := by simp
  have hp := W.norm_sq_eq_add_norm_sq_starProjection s
  rw [Submodule.starProjection_orthogonal', hs] at hp
  change (Fintype.card (Word n) : ℝ) = ‖W.starProjection s‖^2 + ‖s-W.starProjection s‖^2 at hp
  have hp' := congrArg (fun v : ℝ => v / (Fintype.card (Word n) : ℝ)) hp
  rw [add_div, div_self hN.ne'] at hp'
  have hρ : ‖W.starProjection s‖^2 / Fintype.card (Word n) = walshProjectionMass W a := by
    rw [walshProjectionMass_unnormalized]
    dsimp [s]
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, binarySign_sq, one_mul]
  change 1 = _ + projectionError W s at hp'
  rw [hρ] at hp'
  have he : a ∈ walshList W (1-τ) ↔ 1-τ ≤ walshProjectionMass W a := by simp [walshList]
  rw [he]
  change _ ↔ projectionError W s ≤ τ
  constructor <;> intro h <;> linarith

/-- Corollary 1(2)'s deterministic send-and-decode protocol on the actual
degree-one rows, before converting the finite message alphabet to bits. -/
theorem degreeOne_publicList_protocol {X : Type*} {n : ℕ}
    (f : X → Word n → ZMod 2) (hdeg : ∀ x, f x ∈ booleanDegreeSpace n 1)
    (W : Submodule ℝ (Rows (Word n))) {τ : ℝ} (hτ : τ < 1)
    (herror : ∀ x, projectionError W (WithLp.toLp 2 fun z => binarySign (f x z)) ≤ τ) :
    ∃ (encode : X → (walshList W (1-τ)) × ZMod 2)
      (decode : (walshList W (1-τ)) × ZMod 2 → Word n → ℝ),
      (∀ x z, decode (encode x) z = binarySign (f x z)) ∧
      (Fintype.card ((walshList W (1-τ)) × ZMod 2) : ℝ) ≤
        2 * Module.finrank ℝ W / (1-τ) := by
  classical
  choose c a h using fun x => degree_one_scalar_sign_character (hdeg x)
  have hrow (x : X) : WithLp.toLp 2 (fun z => binarySign (f x z)) = binarySign (c x) • walshRow (a x) := by
    ext z
    exact h x z
  have hmem (x : X) : a x ∈ walshList W (1-τ) :=
    (walshList_mem_iff_error W (c x) (a x) τ).mpr (hrow x ▸ herror x)
  refine ⟨fun x => (⟨a x,hmem x⟩, c x), fun msg z => binarySign msg.2 * walshCharacter msg.1 z,
    fun x z => (h x z).symm, ?_⟩
  have hcard := walshList_card_le W (sub_pos.mpr hτ)
  simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm _ (2 : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hcard (by norm_num)

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
