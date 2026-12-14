import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.CodeGeometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The frequency-adapted Schur-product recurrence of Lemma 7. -/

open scoped BigOperators Matrix Kronecker
open Matrix

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

private def levels (n j : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard j

private theorem mem_levels {n j : ℕ} {S : Finset (Fin n)} :
    S ∈ levels n j ↔ S.card = j := by
  simp [levels]

private theorem sum_insert_erase {β : Type*} [AddCommMonoid β] {n : ℕ} (j : ℕ)
    (f : Finset (Fin n) → Fin n → β) :
    (∑ S ∈ levels n j, ∑ i ∈ Finset.univ \ S, f (insert i S) i) =
      ∑ U ∈ levels n (j+1), ∑ i ∈ U, f U i := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨insert a.2 a.1, a.2⟩)
    (fun a _ => ⟨a.1.erase a.2, a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ h
    have hs := Finset.mem_sigma.mp h
    have hni := (Finset.mem_sdiff.mp hs.2).2
    apply Finset.mem_sigma.mpr
    exact ⟨mem_levels.mpr (by rw [Finset.card_insert_of_notMem hni, mem_levels.mp hs.1]), by simp⟩
  · rintro ⟨U, i⟩ h
    have hu := Finset.mem_sigma.mp h
    apply Finset.mem_sigma.mpr
    exact ⟨mem_levels.mpr (by rw [Finset.card_erase_of_mem hu.2, mem_levels.mp hu.1]; omega), by simp⟩
  · rintro ⟨S, i⟩ h
    have hni := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h).2).2
    simp [Finset.erase_insert hni]
  · rintro ⟨U, i⟩ h
    simp [Finset.insert_erase (Finset.mem_sigma.mp h).2]
  · intro a ha
    rfl

private theorem schur_posSemidef {α : Type*} {A B : Matrix α α ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.hadamard A B).PosSemidef :=
  (hA.kronecker hB).submatrix (fun i => (i,i))

private theorem psd_sum {α β : Type*} (S : Finset β) (A : β → Matrix α α ℝ)
    (h : ∀ i ∈ S, (A i).PosSemidef) : (∑ i ∈ S, A i).PosSemidef :=
  (Matrix.PosSemidef.addSubmonoid α ℝ).sum_mem h

private theorem psd_sum_diff {α β : Type*} (S : Finset β) (A B : β → Matrix α α ℝ)
    (h : ∀ i ∈ S, (A i - B i).PosSemidef) :
    ((∑ i ∈ S, A i) - ∑ i ∈ S, B i).PosSemidef := by
  rw [← Finset.sum_sub_distrib]
  exact psd_sum S _ h

variable {α : Type*} {n : ℕ}

/-- The coordinate matrix, pulled back from four symbols to the code indices. -/
noncomputable def coordinateKernel (p : Fin n → Fin 4 → ℝ) (word : α → Fin n → Fin 4)
    (i : Fin n) : Matrix α α ℝ :=
  (kernel (p i)).submatrix (fun x => word x i) (fun x => word x i)

/-- The entrywise product at a set of coordinates, including the all-ones
matrix when the set is empty. -/
noncomputable def kernelProduct (p : Fin n → Fin 4 → ℝ) (word : α → Fin n → Fin 4)
    (S : Finset (Fin n)) : Matrix α α ℝ :=
  Matrix.of fun x y => ∏ i ∈ S, coordinateKernel p word i x y

/-- The sum of the kernel products at level j. -/
noncomputable def kernelLevel (p : Fin n → Fin 4 → ℝ) (word : α → Fin n → Fin 4)
    (j : ℕ) : Matrix α α ℝ :=
  ∑ S ∈ levels n j, kernelProduct p word S

/-- The sum of the individual coordinate kernels. -/
noncomputable def kernelTotal (p : Fin n → Fin 4 → ℝ) (word : α → Fin n → Fin 4) :
    Matrix α α ℝ := ∑ i, coordinateKernel p word i


theorem kernelTotal_eq_level_one (p : Fin n → Fin 4 → ℝ) (word : α → Fin n → Fin 4) :
    kernelTotal p word = kernelLevel p word 1 := by
  unfold kernelTotal kernelLevel levels
  rw [Finset.powersetCard_one, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  ext x y
  simp [kernelProduct]

private theorem kernelProduct_insert (p : Fin n → Fin 4 → ℝ) (word : α → Fin n → Fin 4)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    kernelProduct p word (insert i S) =
      Matrix.hadamard (coordinateKernel p word i) (kernelProduct p word S) := by
  ext x y
  simp [kernelProduct, Matrix.hadamard_apply, Finset.prod_insert hi]

private theorem kernelProduct_posSemidef {p : Fin n → Fin 4 → ℝ}
    (hp : ∀ i, AdmissibleMarginal (p i)) (word : α → Fin n → Fin 4) (S : Finset (Fin n)) :
    (kernelProduct p word S).PosSemidef := by
  induction S using Finset.induction_on with
  | empty =>
    have h := (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef).submatrix
      (fun _ : α => (0 : Fin 1))
    exact h
  | @insert i S hi ih =>
    rw [kernelProduct_insert p word hi]
    exact schur_posSemidef ((kernel_posSemidef (hp i)).submatrix _) ih

theorem kernelLevel_posSemidef {p : Fin n → Fin 4 → ℝ}
    (hp : ∀ i, AdmissibleMarginal (p i)) (word : α → Fin n → Fin 4) (j : ℕ) :
    (kernelLevel p word j).PosSemidef :=
  psd_sum _ _ (fun S _ => kernelProduct_posSemidef hp word S)

theorem kernelLevel_diag_pos {p : Fin n → Fin 4 → ℝ}
    (hp : ∀ i, AdmissibleMarginal (p i)) (word : α → Fin n → Fin 4)
    {j : ℕ} (hj : j ≤ n) (x : α) : 0 < kernelLevel p word j x x := by
  have hcard : (levels n j).card = n.choose j := by simp [levels, Finset.card_powersetCard]
  have hne : (levels n j).Nonempty := Finset.card_pos.mp
    (by rw [hcard]; exact Nat.choose_pos hj)
  have hp' (S : Finset (Fin n)) : 0 < kernelProduct p word S x x := by
    apply Finset.prod_pos
    intro i _
    exact (by norm_num : (0 : ℝ) < 132/100).trans_le ((kernel_entries (hp i)).1 (word x i)).2
  simp only [kernelLevel, Matrix.sum_apply]
  exact Finset.sum_pos (fun S _ => hp' S) hne

private theorem SchurRow.c_nonneg {b c : ℝ} (hrow : SchurRow b c) : 0 ≤ c := by
  rcases hrow with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num

private theorem kernel_product_split (p : Fin n → Fin 4 → ℝ) (word : α → Fin n → Fin 4)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    kernelProduct p word S =
      Matrix.hadamard (coordinateKernel p word i) (kernelProduct p word (S.erase i)) := by
  rw [← kernelProduct_insert p word (Finset.notMem_erase i S), Finset.insert_erase hi]

private theorem local_lower {p : Fin n → Fin 4 → ℝ}
    (hp : ∀ i, AdmissibleMarginal (p i)) (word : α → Fin n → Fin 4)
    {b c : ℝ} (hrow : SchurRow b c) (S : Finset (Fin n)) (i : Fin n) :
    (Matrix.hadamard (coordinateKernel p word i) (kernelProduct p word S) -
      (if i ∈ S then b • kernelProduct p word S +
        (3-c*marginalVariance (p i)) • kernelProduct p word (S.erase i)
      else kernelProduct p word (insert i S))).PosSemidef := by
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]
    have hG := schur_posSemidef ((localGap_posSemidef (hp i) hrow).submatrix (fun x => word x i))
      (kernelProduct_posSemidef hp word (S.erase i))
    convert hG using 1
    ext x y
    rw [kernel_product_split p word hi]
    simp only [localGap, Matrix.submatrix_apply, Matrix.hadamard_apply, Matrix.sub_apply,
      coordinateKernel, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
    ring
  · rw [ite_eq_right hi, kernelProduct_insert p word hi, sub_self]
    exact Matrix.PosSemidef.zero

/-- Lemma 7(ii). The lowering coefficient uses the total of the original
marginal variances, even if the matrices are evaluated on a subset of the code. -/
theorem kernelLevel_recurrence {p : Fin n → Fin 4 → ℝ}
    (hp : ∀ i, AdmissibleMarginal (p i)) (word : α → Fin n → Fin 4)
    {b c : ℝ} (hrow : SchurRow b c) {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    (Matrix.hadamard (kernelTotal p word) (kernelLevel p word j) -
      (((j+1 : ℕ) : ℝ) • kernelLevel p word (j+1) +
        (b*j) • kernelLevel p word j +
        (3*((n : ℝ)-j+1)-c*(∑ i, marginalVariance (p i))) • kernelLevel p word (j-1))).PosSemidef := by
  let K := kernelProduct p word
  let E := kernelLevel p word
  let V (i : Fin n) := marginalVariance (p i)
  let a (i : Fin n) := 3 - c * V i
  let D := 3*((n : ℝ)-j+1)-c*(∑ i, V i)
  let L (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then
    b • K S + a i • K (S.erase i) else K (insert i S)
  let T := Matrix.hadamard (kernelTotal p word) (E j)
  let R := (((j+1 : ℕ) : ℝ) • E (j+1) + (b*j) • E j)
  have hraw : (T - ∑ S ∈ levels n j, ∑ i, L S i).PosSemidef := by
    have he : T = ∑ S ∈ levels n j, ∑ i, Matrix.hadamard (coordinateKernel p word i) (K S) := by
      ext x y
      simp only [T, kernelLevel, kernelTotal, E, K, Matrix.sum_apply, Matrix.hadamard_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [he]
    refine psd_sum_diff _ _ _ fun S _ => psd_sum_diff _ _ _ fun i _ => ?_
    exact local_lower hp word hrow S i
  have hstep (S : Finset (Fin n)) (hS : S ∈ levels n j) :
      (∑ i, L S i) = (∑ i ∈ Finset.univ \ S, K (insert i S)) +
        (b*j) • K S + ∑ i ∈ S, a i • K (S.erase i) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have hs₁ : (∑ i ∈ Finset.univ \ S, L S i) = ∑ i ∈ Finset.univ \ S, K (insert i S) :=
      Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
    have hs₂ : (∑ i ∈ S, L S i) = ∑ i ∈ S, (b • K S + a i • K (S.erase i)) :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    rw [hs₁, hs₂, Finset.sum_add_distrib, Finset.sum_const, mem_levels.mp hS,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (j : ℝ), add_assoc]
  have hout : (∑ S ∈ levels n j, ∑ i ∈ Finset.univ \ S, K (insert i S)) =
      (((j+1 : ℕ) : ℝ) • E (j+1)) := by
    rw [sum_insert_erase j (fun U _ => K U)]
    dsimp only [E, kernelLevel]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun U hU => by
      rw [Finset.sum_const, mem_levels.mp hU, Nat.cast_smul_eq_nsmul]
  have herase : (∑ S ∈ levels n j, ∑ i ∈ S, a i • K (S.erase i)) =
      ∑ U ∈ levels n (j-1), (∑ i ∈ Finset.univ \ U, a i) • K U := by
    have heq := (sum_insert_erase (j-1) (fun U i => a i • K (U.erase i))).symm
    rw [show j-1+1=j by omega] at heq
    refine heq.trans ?_
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by rw [Finset.erase_insert (Finset.mem_sdiff.mp hi).2]
  have hE : (∑ S ∈ levels n j, ∑ i, L S i) =
      R + ∑ U ∈ levels n (j-1), (∑ i ∈ Finset.univ \ U, a i) • K U := by
    rw [Finset.sum_congr rfl hstep]
    simp only [Finset.sum_add_distrib, hout, ← Finset.smul_sum, herase]
    rfl
  have hcoeff (U : Finset (Fin n)) (hU : U ∈ levels n (j-1)) :
      D ≤ ∑ i ∈ Finset.univ \ U, a i := by
    have hv (i : Fin n) : 0 ≤ V i := by
      unfold V marginalVariance InfoTheory.Solutions.PerfectHashingFourCapacitySupport.variance
      exact Finset.sum_nonneg fun a _ => sq_nonneg _
    have hV := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ \ U)) (fun i _ _ => hv i)
    have hcard : (Finset.univ \ U).card = n-j+1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
        Fintype.card_fin, mem_levels.mp hU]
      omega
    have hcard' : ((n-j+1 : ℕ) : ℝ) = (n : ℝ)-j+1 := by
      rw [Nat.cast_add, Nat.cast_sub hjn.le, Nat.cast_one]
    simp only [a, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, hcard,
      nsmul_eq_mul, hcard']
    dsimp [D]
    linarith only [mul_le_mul_of_nonneg_left hV hrow.c_nonneg]
  have hpos :
      ((∑ U ∈ levels n (j-1), (∑ i ∈ Finset.univ \ U, a i) • K U) -
        D • E (j-1)).PosSemidef := by
    rw [show D • E (j-1) = ∑ U ∈ levels n (j-1), D • K U by exact Finset.smul_sum]
    refine psd_sum_diff _ _ _ fun U hU => ?_
    rw [← sub_smul]
    exact (kernelProduct_posSemidef hp word U).smul (sub_nonneg.mpr (hcoeff U hU))
  rw [hE] at hraw
  change (T - (R+D • E (j-1))).PosSemidef
  convert hraw.add hpos using 1
  abel


private noncomputable def kernelLeft (p : Fin 4 → ℝ) (a : Fin 4) (i : Fin 3) : ℝ :=
  kernel p a i.castSucc

private def kernelRight (i : Fin 3) (b : Fin 4) : ℝ :=
  if b = 3 then -1 else if i.castSucc = b then 1 else 0

private theorem kernel_factorization {p : Fin 4 → ℝ} (hp : AdmissibleMarginal p) (a b : Fin 4) :
    kernel p a b = ∑ i : Fin 3, kernelLeft p a i * kernelRight i b := by
  have hs : ∑ i, centered p i = 0 := by
    simp [centered, Finset.sum_sub_distrib, hp.1, nsmul_eq_mul]
  simp only [Fin.sum_univ_four] at hs
  fin_cases a <;> fin_cases b <;>
    norm_num [kernelLeft, kernelRight, kernel, InfoTheory.Solutions.PerfectHashingFourCapacitySupport.localKernel,
      Fin.sum_univ_three] <;> linarith only [hs]

/-- The binomial rank bound from Lemma 7(i). Each product factors through the
three features at each selected coordinate. -/
theorem kernelLevel_rank [Fintype α] {p : Fin n → Fin 4 → ℝ}
    (hp : ∀ i, AdmissibleMarginal (p i)) (word : α → Fin n → Fin 4) (j : ℕ) :
    (kernelLevel p word j).rank ≤ n.choose j * 3^j := by
  classical
  let U := levels n j
  let A : Type := Σ S : U, (↑S.val → Fin 3)
  have hc (S : U) : Fintype.card (↑S.val → Fin 3) = 3^j := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, mem_levels.mp S.prop]
  have hA : Fintype.card A = n.choose j * 3^j := by
    unfold A
    rw [Fintype.card_sigma]
    simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
    simp [U, levels, Finset.card_powersetCard]
  let P : Matrix α A ℝ := Matrix.of fun x a => ∏ i : a.1.val, kernelLeft (p i) (word x i) (a.2 i)
  let Q : Matrix A α ℝ := Matrix.of fun a y => ∏ i : a.1.val, kernelRight (a.2 i) (word y i)
  have he : kernelLevel p word j = P * Q := by
    ext x y
    rw [Matrix.mul_apply]
    change _ = ∑ a : Σ S : U, (↑S.val → Fin 3),
      (∏ i : a.1.val, kernelLeft (p i) (word x i) (a.2 i)) *
        (∏ i : a.1.val, kernelRight (a.2 i) (word y i))
    rw [Fintype.sum_sigma]
    have hS (S : U) :
        (∑ f : ↑S.val → Fin 3,
          (∏ i : S.val, kernelLeft (p i) (word x i) (f i)) *
            (∏ i : S.val, kernelRight (f i) (word y i))) = kernelProduct p word S.val x y := by
      simp_rw [← Finset.prod_mul_distrib]
      let g (i : ↑S.val) (a : Fin 3) := kernelLeft (p i) (word x i) a * kernelRight a (word y i)
      have hs : (∑ f : ↑S.val → Fin 3, ∏ i : S.val, g i (f i)) = ∏ i : S.val, ∑ a, g i a :=
        (Fintype.prod_sum g).symm
      change (∑ f : ↑S.val → Fin 3, ∏ i : S.val, g i (f i)) = _
      rw [hs]
      have hg (i : ↑S.val) : (∑ a, g i a) = coordinateKernel p word i x y :=
        (kernel_factorization (hp i) (word x i) (word y i)).symm
      calc
        _ = ∏ i : S.val, coordinateKernel p word i x y :=
          Finset.prod_congr rfl fun i _ => hg i
        _ = _ := Finset.prod_coe_sort S.val (fun i => coordinateKernel p word i x y)
    simp_rw [hS]
    simp only [kernelLevel, Matrix.sum_apply]
    exact (Finset.sum_coe_sort (levels n j) (fun S => kernelProduct p word S x y)).symm
  rw [he, ← hA]
  exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)


/-- Lemma 7 on a nonempty subcode, with the coordinate kernels still formed
using the marginals of the entire code. -/
theorem schur_recurrence_for_code {n : ℕ} {C C' : Finset (Fin n → Fin 4)}
    (hsub : C' ⊆ C) (hC' : C'.Nonempty) (hb : Balanced C) :
    let word : C' → Fin n → Fin 4 := Subtype.val
    let p := symbolFrequency C
    let E := kernelLevel p word
    let T := kernelTotal p word
    let v := (∑ i, marginalVariance (p i))/(n : ℝ)
    T = E 1 ∧
    (∀ j ≤ n, (E j).PosSemidef ∧ (E j).rank ≤ n.choose j * 3^j ∧ ∀ x, 0 < E j x x) ∧
    ∀ b c : ℝ, SchurRow b c → ∀ j : ℕ, 1 ≤ j → j < n →
      (Matrix.hadamard T (E j) -
        (((j+1 : ℕ) : ℝ) • E (j+1) + (b*j) • E j +
          (3*((n : ℝ)-j+1)-c*(n : ℝ)*v) • E (j-1))).PosSemidef := by
  let word : C' → Fin n → Fin 4 := Subtype.val
  have hC : C.Nonempty := hC'.mono hsub
  have hp (i : Fin n) := admissible_of_balanced hC hb i
  refine ⟨kernelTotal_eq_level_one (symbolFrequency C) word,
    fun j hj => ⟨kernelLevel_posSemidef hp word j, kernelLevel_rank hp word j,
      kernelLevel_diag_pos hp word hj⟩, fun b c hrow j hj hjn => ?_⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := kernelLevel_recurrence hp word hrow hj hjn
  convert h using 2
  rw [mul_assoc, mul_div_cancel₀ _ hn.ne']

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
