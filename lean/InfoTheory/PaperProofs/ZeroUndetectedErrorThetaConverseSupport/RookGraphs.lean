import Mathlib.Combinatorics.SimpleGraph.Prod
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.HoffmanTight

/-! The rook-graph family in Theorem 4(c). -/

open InfoTheory InfoTheory.Known InfoTheory.Problems.ZeroUndetectedErrorCapacity
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

/-- The rook graph is the Cartesian square of the complete graph on `m` vertices. -/
def rookGraph (m : ℕ) : SimpleGraph (Fin m × Fin m) :=
  SimpleGraph.boxProd (⊤ : SimpleGraph (Fin m)) ⊤

private theorem rookGraph_adj {m : ℕ} (x y : Fin m × Fin m) :
    (rookGraph m).Adj x y ↔ x.1 ≠ y.1 ∧ x.2 = y.2 ∨ x.2 ≠ y.2 ∧ x.1 = y.1 := by
  simp [rookGraph, SimpleGraph.top_adj]

/-- Every vertex of the rook graph has exactly two off-diagonal strips of
neighbors, each of size `m-1`. -/
theorem rookGraph_regular (m : ℕ) (x : Fin m × Fin m) :
    (Finset.univ.filter ((rookGraph m).Adj x)).card = 2 * (m - 1) := by
  let A := (Finset.univ.erase x.1) ×ˢ ({x.2} : Finset (Fin m))
  let B := ({x.1} : Finset (Fin m)) ×ˢ (Finset.univ.erase x.2)
  have hpartition : Finset.univ.filter ((rookGraph m).Adj x) = A ∪ B := by
    ext y
    simp only [A, B, rookGraph_adj, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_product, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact Or.inl ⟨⟨h₁.symm, trivial⟩, h₂.symm⟩
      · exact Or.inr ⟨h₂.symm, h₁.symm, trivial⟩
    · rintro (⟨⟨h₁, _⟩, h₂⟩ | ⟨h₂, h₁, _⟩)
      · exact Or.inl ⟨h₁.symm, h₂.symm⟩
      · exact Or.inr ⟨h₁.symm, h₂.symm⟩
  have hdisjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    simp only [A, B, Finset.mem_product, Finset.mem_erase, Finset.mem_singleton] at hy hy'
    exact hy.1.1 hy'.1
  rw [hpartition, Finset.card_union_of_disjoint hdisjoint]
  simp [A, B, Finset.card_erase_of_mem, two_mul]

/-- Adding twice the identity to the rook adjacency matrix gives the Gram
matrix of row and column indicators. -/
theorem rookGraph_spectralShift_posSemidef (m : ℕ) :
    (spectralShift (rookGraph m) (-2)).PosSemidef := by
  let b (x : Fin m × Fin m) (i : Fin m ⊕ Fin m) : ℝ :=
    i.elim (fun j => if j = x.1 then 1 else 0) (fun j => if j = x.2 then 1 else 0)
  have hf (i j : Fin m) :
      (∑ c : Fin m, (if c = i then (1 : ℝ) else 0) * (if c = j then 1 else 0)) =
        if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  have hgram : spectralShift (rookGraph m) (-2) = fun x y => ∑ i, b x i * b y i := by
    ext x y
    rw [Fintype.sum_sum_type]
    change spectralShift (rookGraph m) (-2) x y =
      (∑ i : Fin m, (if i = x.1 then (1 : ℝ) else 0) * (if i = y.1 then 1 else 0)) +
        (∑ j : Fin m, (if j = x.2 then (1 : ℝ) else 0) * (if j = y.2 then 1 else 0))
    rw [hf, hf]
    by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
      norm_num [spectralShift, rookGraph_adj, Prod.ext_iff, h₁, h₂]
  rw [hgram]
  exact posSemidef_gram b

private def rookDiagonal (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.map ⟨fun j => (j, j), fun _ _ h => congrArg Prod.fst h⟩

private theorem rookDiagonal_card (m : ℕ) : (rookDiagonal m).card = m := by
  simp [rookDiagonal]

private theorem rookDiagonal_indep (m : ℕ) : InfoTheory.IsIndepSet (rookGraph m) (rookDiagonal m) := by
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
  change ¬ (rookGraph m).Adj (i, i) (j, j)
  simp [rookGraph_adj]

/-- The independence number, Shannon graph capacity, and Lovász theta
all equal `m` for the rook graph. -/
theorem rookGraph_indepNumber_and_theta (m : ℕ) (hm : 2 ≤ m) :
    indepNumber (rookGraph m) = m ∧ lovaszTheta (rookGraph m) = m ∧
      shannonCapacity (rookGraph m) = m := by
  have hm0 : 0 < m := by omega
  let : NeZero m := ⟨hm0.ne'⟩
  have hθ := lovaszTheta_le_hoffmanRatio (rookGraph m) (2 * (m - 1)) (-2)
    (rookGraph_regular m) (by norm_num) (rookGraph_spectralShift_posSemidef m)
  have hu : lovaszTheta (rookGraph m) ≤ m := by
    apply hθ.trans_eq
    simp [Fintype.card_prod, Nat.cast_sub (by omega : 1 ≤ m)]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    field_simp [hmR]
    ring
  have hl : m ≤ indepNumber (rookGraph m) := by
    simpa only [rookDiagonal_card] using card_le_indepNumber (rookDiagonal_indep m)
  have hα : (indepNumber (rookGraph m) : ℝ) ≤ m :=
    (indepNumber_le_lovaszTheta _).trans hu
  have hint : indepNumber (rookGraph m) ≤ m := by exact_mod_cast hα
  have hα' := hint.antisymm hl
  have hT := hu.antisymm (by simpa only [hα'] using indepNumber_le_lovaszTheta (rookGraph m))
  have hC := ((shannonCapacity_le_lovaszTheta _).trans_eq hT).antisymm
    (by simpa only [hα'] using le_shannonCapacity (rookGraph m))
  exact ⟨hα', hT, hC⟩

/-- Distinct nonadjacent squares have a common rook neighbor at the
intersection of the first square's row and the second square's column. -/
theorem rookGraph_diameter_le_two (m : ℕ) (x y : Fin m × Fin m) :
    x = y ∨ (rookGraph m).Adj x y ∨ ∃ z, (rookGraph m).Adj x z ∧ (rookGraph m).Adj y z := by
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2
  · exact Or.inl (Prod.ext h₁ h₂)
  · exact Or.inr (Or.inl ((rookGraph_adj x y).mpr (Or.inr ⟨h₂, h₁⟩)))
  · exact Or.inr (Or.inl ((rookGraph_adj x y).mpr (Or.inl ⟨h₁, h₂⟩)))
  · exact Or.inr (Or.inr ⟨(x.1, y.2), (rookGraph_adj _ _).mpr (Or.inr ⟨h₂, rfl⟩),
      (rookGraph_adj _ _).mpr (Or.inl ⟨Ne.symm h₁, rfl⟩)⟩)

private theorem rookDiagonal_neighbors (m : ℕ) {x : Fin m × Fin m}
    (hx : x ∉ rookDiagonal m) : outsideNeighborCount (rookGraph m) (rookDiagonal m) x = 2 := by
  have hne : x.1 ≠ x.2 := by
    intro he
    exact hx (Finset.mem_map.mpr ⟨x.1, Finset.mem_univ _, Prod.ext rfl he⟩)
  have hfilter : (rookDiagonal m).filter ((rookGraph m).Adj x) =
      {(x.1, x.1), (x.2, x.2)} := by
    ext y
    simp only [rookDiagonal, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, rookGraph_adj]
    constructor
    · rintro ⟨⟨i, rfl⟩, h | h⟩
      · exact Or.inr (Prod.ext h.2.symm h.2.symm)
      · exact Or.inl (Prod.ext h.2.symm h.2.symm)
    · rintro (rfl | rfl)
      · exact ⟨⟨_, rfl⟩, Or.inr ⟨Ne.symm hne, rfl⟩⟩
      · exact ⟨⟨_, rfl⟩, Or.inl ⟨hne, rfl⟩⟩
  unfold outsideNeighborCount
  rw [hfilter]
  simp [Prod.ext_iff, hne]

/-- The rook-graph capacity in Theorem 4(c), including exact low-noise capacity
and ordinary zero-error code size one at each blocklength. -/
theorem rookGraphNoise_exact (hForney : ForneyOneLetterLowerBound) (m : ℕ) (hm : 2 ≤ m)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ 1 - 1 / (m : ℝ)) :
    letI : NeZero m := ⟨by omega⟩
    let W := graphNoise (rookGraph m) (2 * (m - 1)) (rookGraph_regular m) (by omega) ε hε hε₁
    zeroUndetectedErrorCapacity W = log2 m - ε ∧ thetaCirc W = log2 m - ε ∧
      (ε < 1 - 1 / (m : ℝ) →
        0 < zeroUndetectedErrorCapacity W ∧ zeroUndetectedErrorCapacity W < W.capacity) ∧
      (∀ n M, (∃ (enc : Fin M → Fin n → Fin m × Fin m)
        (dec : (Fin n → Fin m × Fin m) → Option (Fin M)),
        ∀ k y, 0 < (W.power n).trans (enc k) y → dec y = some k) ↔ M ≤ 1) := by
  let : NeZero m := ⟨by omega⟩
  let I := rookDiagonal m
  have hθ := (rookGraph_indepNumber_and_theta m hm).2.1
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : ((2 * (m - 1) : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have hcard : (Fintype.card (Fin m × Fin m) : ℝ) = (m : ℝ)^2 := by
    simp [Fintype.card_prod, pow_two]
  have hIc : (I.card : ℝ) = m := by simp [I, rookDiagonal_card]
  have hcall : ε ≤ 1 - lovaszTheta (rookGraph m) / (Fintype.card (Fin m × Fin m) : ℝ) := by
    rw [hθ, hcard]
    simpa [pow_two, hm0.ne'] using hsmall
  have heq (y : Fin m × Fin m) (hy : y ∉ I) :
      (outsideNeighborCount (rookGraph m) I y : ℝ) =
        (2 * (m - 1) : ℕ) * (I.card : ℝ) /
          ((Fintype.card (Fin m × Fin m) : ℝ) - I.card) := by
    rw [rookDiagonal_neighbors m hy, hcast, hcard, hIc]
    have hnon : (m : ℝ)^2 - m ≠ 0 := by
      have hp := mul_pos hm0 (show 0 < (m : ℝ) - 1 by linarith)
      nlinarith
    rw [eq_comm, div_eq_iff hnon]
    push_cast
    ring
  have hresult := graphNoise_equitableCapacity hForney (rookGraph m) (2 * (m - 1))
    (rookGraph_regular m) (by omega) ε hε hε₁ hcall I
    (Finset.card_pos.mp (by rw [show I.card = m from rookDiagonal_card m]; omega))
    (rookDiagonal_indep m) (hIc.trans hθ.symm) heq
  have hbranch :
      (1 - ε) * log2 I.card + ε * log2 (((Fintype.card (Fin m × Fin m) : ℝ) - I.card) /
        (2 * (m - 1) : ℕ)) = log2 m - ε := by
    rw [hcard, hIc, hcast]
    have hne : (m : ℝ) - 1 ≠ 0 := by linarith
    have hdiv : ((m : ℝ)^2 - m) / (2 * (m - 1)) = m / 2 := by
      field_simp
    rw [hdiv]
    have hl : log2 ((m : ℝ) / 2) = log2 m - 1 := by
      unfold log2
      rw [Real.log_div hm0.ne' (by norm_num)]
      field_simp [(Real.log_pos one_lt_two).ne']
    rw [hl]
    ring
  have hnecomplete : rookGraph m ≠ ⊤ := by
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hne : i ≠ j := fun h => by have h' := congrArg Fin.val h; simp [i, j] at h'
    intro hg
    have htop : (rookGraph m).Adj (i, i) (j, j) := by
      rw [hg, SimpleGraph.top_adj]
      exact fun h => hne (congrArg Prod.fst h)
    simp [rookGraph_adj] at htop
  dsimp only
  refine ⟨hresult.1.trans hbranch, hresult.2.trans hbranch, ?_,
    graphNoise_zeroError_codeSize (rookGraph m) _ (rookGraph_regular m) (by omega) hε hε₁
      (rookGraph_diameter_le_two m)⟩
  intro hlt
  have hlt' : ε < 1 - lovaszTheta (rookGraph m) / (Fintype.card (Fin m × Fin m) : ℝ) := by
    rw [hθ, hcard]
    simpa [pow_two, hm0.ne'] using hlt
  exact graphNoise_equitableCapacity_separation hForney (rookGraph m) (2 * (m - 1))
    (rookGraph_regular m) (by omega) ε hε hε₁ hlt' I
    ((rookDiagonal_card m).trans (rookGraph_indepNumber_and_theta m hm).1.symm)
    hnecomplete (rookDiagonal_indep m) (hIc.trans hθ.symm) heq

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
