import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.PentagonForney

/-! The fixed-compatibility Forney functional on products of affine pentagon lines. -/

open scoped BigOperators Classical
open InfoTheory.PaperProofs.PentagonFourierRigidity

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private abbrev PairWord := Fin 2 → ZMod 5

private def affinePair (t c : ZMod 5) (ht : t = 1 ∨ t = -1) : PairWord ≃ PairWord where
  toFun x := ![c + t * x 1, x 0]
  invFun y := ![y 1, t * (y 0 - c)]
  left_inv x := by
    funext i
    fin_cases i
    · rfl
    · change t * (c + t * x 1 - c) = x 1
      rcases ht with rfl | rfl <;> ring
  right_inv y := by
    funext i
    fin_cases i
    · change c + t * (t * (y 0 - c)) = y 0
      rcases ht with rfl | rfl <;> ring
    · rfl

private lemma affinePair_zero (t c : ZMod 5) (ht : t = 1 ∨ t = -1) (x : PairWord) :
    affinePair t c ht x 0 = c + t * x 1 := rfl

private lemma affinePair_one (t c : ZMod 5) (ht : t = 1 ∨ t = -1) (x : PairWord) :
    affinePair t c ht x 1 = x 0 := rfl

private lemma affinePair_symm_zero (t c : ZMod 5) (ht : t = 1 ∨ t = -1) (x : PairWord) :
    (affinePair t c ht).symm x 0 = x 1 := rfl

private lemma affinePair_symm_one (t c : ZMod 5) (ht : t = 1 ∨ t = -1) (x : PairWord) :
    (affinePair t c ht).symm x 1 = t * (x 0 - c) := rfl

private noncomputable def reindexPaired {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) :
    (Fin m → PairWord) ≃ (Fin n → ZMod 5) where
  toFun x i := affinePair (t (e i).1) (c (e i).1) (ht (e i).1) (x (e i).1) (e i).2
  invFun x j := (affinePair (t j) (c j) (ht j)).symm (fun r => x (e.symm (j,r)))
  left_inv x := by
    funext j
    change (affinePair _ _ _).symm (fun r => affinePair (t (e (e.symm (j,r))).1)
      (c (e (e.symm (j,r))).1) (ht (e (e.symm (j,r))).1) (x (e (e.symm (j,r))).1)
      (e (e.symm (j,r))).2) = x j
    simp only [Equiv.apply_symm_apply]
    exact (affinePair (t j) (c j) (ht j)).symm_apply_apply (x j)
  right_inv x := by
    funext i
    change affinePair _ _ _ ((affinePair _ _ _).symm (fun r => x (e.symm ((e i).1,r)))) (e i).2 = x i
    simp

private lemma reindexPaired_apply {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) (x : Fin m → PairWord)
    (j : Fin m) (r : Fin 2) :
    reindexPaired e t c ht x (e.symm (j,r)) = affinePair (t j) (c j) (ht j) (x j) r := by
  simp [reindexPaired]

private lemma mem_pentagonShannonLine (x : PairWord) :
    x ∈ pentagonShannonLine ↔ x 1 = 2 * x 0 := by
  simp only [pentagonShannonLine, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k,rfl⟩
    rfl
  · intro h
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact h.symm

private lemma mem_affinePair_shannon (x : PairWord) (t c : ZMod 5) (ht : t = 1 ∨ t = -1) :
    (affinePair t c ht).symm x ∈ pentagonShannonLine ↔ x 0 - 2*t*x 1 = c := by
  rw [mem_pentagonShannonLine, affinePair_symm_one, affinePair_symm_zero]
  rcases ht with rfl | rfl
  · constructor <;> intro h
    · linear_combination h
    · linear_combination h
  · constructor <;> intro h
    · linear_combination -h
    · linear_combination -h

private def shannonProduct (m : ℕ) : Finset (Fin m → PairWord) :=
  Fintype.piFinset (fun _ => pentagonShannonLine)

/-- A shuffled product of signed affine Shannon lines, with one offset per pair. -/
noncomputable def pairedPentagonCode {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) : Finset (Fin n → ZMod 5) :=
  (shannonProduct m).map (reindexPaired e t c ht).toEmbedding

/-- The shuffled product has exactly the defining equations of the manuscript's paired codes. -/
theorem mem_pairedPentagonCode {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) (x : Fin n → ZMod 5) :
    x ∈ pairedPentagonCode e t c ht ↔
      ∀ j, x (e.symm (j,0)) - 2*t j*x (e.symm (j,1)) = c j := by
  let E := reindexPaired e t c ht
  have h : x ∈ pairedPentagonCode e t c ht ↔ E.symm x ∈ shannonProduct m := by
    change x ∈ (shannonProduct m).map E.toEmbedding ↔ _
    simp
  rw [h]
  unfold shannonProduct
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun j => mem_affinePair_shannon (fun r => x (e.symm (j,r))) (t j) (c j) (ht j)

private lemma shannonLine_card : pentagonShannonLine.card = 5 := by simp [pentagonShannonLine]

/-- Each of the pairs contributes five independent choices of parameter. -/
theorem pairedPentagonCode_card {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) :
    (pairedPentagonCode e t c ht).card = 5^m := by
  simp [pairedPentagonCode, shannonProduct, shannonLine_card]

private def isStep (x : ZMod 5) : Prop := x = 0 ∨ x = 1 ∨ x = -1

private lemma isStep_neg (x : ZMod 5) : isStep (-x) ↔ isStep x := by
  unfold isStep
  revert x
  decide

private lemma chan_even (ε : ℝ) (x : ZMod 5) : chan ε (-x) = chan ε x := by
  have h : (-x = 1 ∨ -x = -1) ↔ x = 1 ∨ x = -1 := by revert x; decide
  simp only [chan, neg_eq_zero, h]

private lemma affinePair_compat (y x : PairWord) (t c : ZMod 5) (ht : t = 1 ∨ t = -1) :
    Compat (affinePair t c ht y) (affinePair t c ht x) ↔ Compat y x := by
  simp only [compat_iff, Fin.forall_fin_two, affinePair_zero, affinePair_one]
  change (isStep (c + t*x 1 - (c + t*y 1)) ∧ isStep (x 0-y 0)) ↔
    isStep (x 0-y 0) ∧ isStep (x 1-y 1)
  rw [show c + t * x 1 - (c + t * y 1) = t * (x 1 - y 1) by ring]
  rcases ht with rfl | rfl
  · rw [one_mul, and_comm]
  · rw [neg_one_mul, isStep_neg, and_comm]

private lemma affinePair_Wn (ε : ℝ) (x y : PairWord) (t c : ZMod 5) (ht : t = 1 ∨ t = -1) :
    Wn ε (affinePair t c ht x) (affinePair t c ht y) = Wn ε x y := by
  simp only [Wn, Fin.prod_univ_two, affinePair_zero, affinePair_one]
  rw [show c + t * y 1 - (c + t * x 1) = t * (y 1 - x 1) by ring]
  rcases ht with rfl | rfl
  · rw [one_mul, mul_comm]
  · rw [neg_one_mul, chan_even, mul_comm]

private lemma paired_compat {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) (y x : Fin m → PairWord) :
    Compat (reindexPaired e t c ht y) (reindexPaired e t c ht x) ↔ ∀ j, Compat (y j) (x j) := by
  calc
    _ ↔ ∀ j, Compat (affinePair (t j) (c j) (ht j) (y j))
          (affinePair (t j) (c j) (ht j) (x j)) := by
      simp only [compat_iff]
      constructor
      · intro h j r
        simpa only [reindexPaired_apply] using h (e.symm (j,r))
      · intro h i
        exact h (e i).1 (e i).2
    _ ↔ _ := forall_congr' fun j => affinePair_compat (y j) (x j) (t j) (c j) (ht j)

private lemma paired_Wn {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) (ε : ℝ) (x y : Fin m → PairWord) :
    Wn ε (reindexPaired e t c ht x) (reindexPaired e t c ht y) = ∏ j, Wn ε (x j) (y j) := by
  calc
    _ = ∏ p : Fin m × Fin 2, chan ε
        (affinePair (t p.1) (c p.1) (ht p.1) (y p.1) p.2 -
          affinePair (t p.1) (c p.1) (ht p.1) (x p.1) p.2) := by
      unfold Wn
      exact Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun j _ => affinePair_Wn ε (x j) (y j) (t j) (c j) (ht j)

/-- The manuscript's fixed compatibility counts multiply across affine pairs. -/
theorem pairedPentagonCode_NA_product {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) (y : Fin m → PairWord) :
    NA (pairedPentagonCode e t c ht) (reindexPaired e t c ht y) = ∏ j, NA pentagonShannonLine (y j) := by
  unfold NA pairedPentagonCode
  rw [Finset.filter_map, Finset.card_map]
  have he : (shannonProduct m).filter (Compat (reindexPaired e t c ht y) ∘
      (reindexPaired e t c ht).toEmbedding) =
      Fintype.piFinset (fun j => pentagonShannonLine.filter (Compat (y j))) := by
    ext x
    simp only [Finset.mem_filter, shannonProduct, Fintype.mem_piFinset, Function.comp_apply,
      Equiv.toEmbedding_apply, paired_compat e t c ht, forall_and]
  rw [he, Fintype.card_piFinset]

private lemma NA_shannon_pos (y : PairWord) : 0 < NA pentagonShannonLine y := by
  have h : ∀ a b : ZMod 5, ∃ k : ZMod 5, isStep (k-a) ∧ isStep (2*k-b) := by
    unfold isStep
    decide
  obtain ⟨k,h0,h1⟩ := h (y 0) (y 1)
  apply Finset.card_pos.mpr
  refine ⟨pentagonShannonWord k, Finset.mem_filter.mpr ⟨by simp [pentagonShannonLine], ?_⟩⟩
  rw [compat_iff, Fin.forall_fin_two]
  exact ⟨h0,h1⟩

private lemma weighted_product_sum {m : ℕ}
    (p f : Fin m → PairWord → ℝ) (hp : ∀ j, ∑ b, p j b = 1) :
    (∑ y : Fin m → PairWord, (∏ j, p j (y j)) * (∑ j, f j (y j))) =
      ∑ j, ∑ b, p j b * f j b := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let w (i : Fin m) (b : PairWord) := if i = j then p i b * f i b else p i b
  have ht (y : Fin m → PairWord) : (∏ i, p i (y i)) * f j (y j) = ∏ i, w i (y i) := by
    let q (i : Fin m) := if i = j then f i (y i) else 1
    have hq : (∏ i, q i) = f j (y j) := by
      rw [Finset.prod_eq_single j]
      · simp [q]
      · intro i _ hi
        simp [q,hi]
      · simp
    rw [← hq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : i = j <;> simp [q,w,hi]
  simp_rw [ht]
  rw [← Fintype.prod_sum w, Finset.prod_eq_single j]
  · simp [w]
  · intro i _ hi
    simp [w,hi,hp i]
  · simp

private noncomputable def shannonPenalty (ε : ℝ) (x : PairWord) : ℝ :=
  ∑ y, Wn ε x y * Real.logb 2 (NA pentagonShannonLine y)

private lemma paired_shannonPenalty {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) (ε : ℝ) (x : Fin m → PairWord) :
    (∑ y, Wn ε (reindexPaired e t c ht x) y * Real.logb 2 (NA (pairedPentagonCode e t c ht) y)) =
      ∑ j, shannonPenalty ε (x j) := by
  let E := reindexPaired e t c ht
  have hindex : (∑ y, Wn ε (E x) y * Real.logb 2 (NA (pairedPentagonCode e t c ht) y)) =
      ∑ y : Fin m → PairWord, Wn ε (E x) (E y) * Real.logb 2 (NA (pairedPentagonCode e t c ht) (E y)) :=
    (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
  change (∑ y, Wn ε (E x) y * Real.logb 2 (NA (pairedPentagonCode e t c ht) y)) = _
  rw [hindex]
  dsimp only [E]
  simp_rw [paired_Wn e t c ht, pairedPentagonCode_NA_product e t c ht, Nat.cast_prod]
  have hlog (y : Fin m → PairWord) : Real.logb 2 (∏ j, (NA pentagonShannonLine (y j) : ℝ)) =
      ∑ j, Real.logb 2 (NA pentagonShannonLine (y j)) :=
    Real.logb_prod _ _ fun j _ => Nat.cast_ne_zero.mpr (NA_shannon_pos (y j)).ne'
  simp_rw [hlog]
  unfold shannonPenalty
  exact weighted_product_sum (m := m) (fun j => Wn ε (x j))
    (fun _ y => Real.logb 2 (NA pentagonShannonLine y)) (fun j => Wn_sum ε (x j))

private noncomputable def shannonWeight (x : PairWord) : ℝ :=
  if x ∈ pentagonShannonLine then (5 : ℝ)⁻¹ else 0

private lemma shannonWeight_sum : ∑ x, shannonWeight x = 1 := by
  unfold shannonWeight
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun x => x ∈ pentagonShannonLine) = pentagonShannonLine := by
    ext x
    simp
  rw [he, Finset.sum_const, shannonLine_card]
  norm_num

private lemma shannonProduct_mean {m : ℕ} (f : PairWord → ℝ) :
    (∑ x ∈ shannonProduct m, ∑ j, f (x j)) / (5 : ℝ)^m =
      ∑ _j : Fin m, (∑ y ∈ pentagonShannonLine, f y) / 5 := by
  have hw (x : Fin m → PairWord) : (∏ j, shannonWeight (x j)) =
      if x ∈ shannonProduct m then ((5 : ℝ)^m)⁻¹ else 0 := by
    unfold shannonWeight
    rw [Fintype.prod_ite_zero]
    simp [shannonProduct, Fintype.mem_piFinset]
  calc
    _ = ∑ x : Fin m → PairWord, (∏ j, shannonWeight (x j)) * (∑ j, f (x j)) := by
      simp_rw [hw, ite_mul, zero_mul, ← Finset.sum_filter]
      have he : Finset.univ.filter (fun x => x ∈ shannonProduct m) = shannonProduct m := by
        ext x
        simp
      rw [he, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    _ = ∑ _j : Fin m, ∑ y, shannonWeight y * f y :=
      weighted_product_sum (m := m)
        (fun _ => shannonWeight) (fun _ => f) (fun _ => shannonWeight_sum)
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold shannonWeight
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      have he : Finset.univ.filter (fun x => x ∈ pentagonShannonLine) = pentagonShannonLine := by
        ext x
        simp
      rw [he, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-- The fixed-compatibility Forney expression adds over the independent pairs. -/
theorem pairedPentagonCode_forney {n m : ℕ} (e : Fin n ≃ Fin m × Fin 2)
    (t c : Fin m → ZMod 5) (ht : ∀ j, t j = 1 ∨ t j = -1) (ε : ℝ) :
    forney ε (pairedPentagonCode e t c ht) = (m : ℝ) * forney ε pentagonShannonLine := by
  have hs : (∑ x ∈ pairedPentagonCode e t c ht, ∑ y,
      Wn ε x y * Real.logb 2 (NA (pairedPentagonCode e t c ht) y)) =
      ∑ x ∈ shannonProduct m, ∑ j, shannonPenalty ε (x j) := by
    have he := Finset.sum_map (shannonProduct m) (reindexPaired e t c ht).toEmbedding
      (fun x => ∑ y, Wn ε x y * Real.logb 2 (NA (pairedPentagonCode e t c ht) y))
    refine he.trans (Finset.sum_congr rfl fun x _ => ?_)
    exact paired_shannonPenalty e t c ht ε x
  unfold forney
  rw [hs, pairedPentagonCode_card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, shannonProduct_mean,
    shannonLine_card]
  change (m : ℝ) * Real.logb 2 5 - (∑ _j : Fin m, (∑ x ∈ pentagonShannonLine, shannonPenalty ε x) / 5) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold shannonPenalty
  push_cast
  ring

/-- The quadratic rate formula in Proposition 1, including both noise endpoints. -/
theorem forney_eq_of_paired_affine {n m : ℕ} (hn : 2 ≤ n) (A : Finset (Fin n → ZMod 5))
    (e : Fin n ≃ Fin m × Fin 2) (t c : Fin m → ZMod 5)
    (ht : ∀ j, t j = 1 ∨ t j = -1)
    (hA : ∀ x, x ∈ A ↔ ∀ j, x (e.symm (j,0)) - 2*t j*x (e.symm (j,1)) = c j)
    (ε : ℝ) : forney ε A / n = Real.logb 2 5 / 2 - ε + ε^2 / 2 := by
  have hcode : A = pairedPentagonCode e t c ht := Finset.ext fun x =>
    (hA x).trans (mem_pairedPentagonCode e t c ht x).symm
  have hsize : n = m*2 := by simpa [Fintype.card_prod] using Fintype.card_congr e
  have hsizeR : (n : ℝ) = (m : ℝ)*2 := by exact_mod_cast hsize
  have hmn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcode, pairedPentagonCode_forney, hsizeR,
    show (m : ℝ) * forney ε pentagonShannonLine / ((m : ℝ)*2) =
        forney ε pentagonShannonLine / 2 by field_simp [hmn],
    pentagonShannon_forney]

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``mem_pairedPentagonCode, ``pairedPentagonCode_card,
      ``pairedPentagonCode_NA_product, ``pairedPentagonCode_forney, ``forney_eq_of_paired_affine] do
    let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"
  logInfo "Paired pentagon code axiom guard passed."

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
