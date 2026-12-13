import InfoTheory.PaperProofs.NormalityConstantBlock

/-!
# Normality of binary linear codes: the half-flip bound

Let `C ≤ 𝔽₂ⁿ` be a binary linear code with covering radius `R`, `i` a coordinate, `T` a set of
`t` coordinates on which every codeword equals its `i`-th entry, and `w ∈ C` with `w i = 1`.
Writing `h = ⌈wt(w)/2⌉ = wt(w) - ⌊wt(w)/2⌋`, every word `x` has codewords `c₀, c₁` with
`c₀ i = 0`, `c₁ i = 1` and

* either `d(x, c₀) + d(x, c₁) ≤ 2R + 1`,
* or `t ≤ R` and `d(x, c₀) + d(x, c₁) + t ≤ 2R + h`.

Hence `N⁽ⁱ⁾ ≤ max(2R + 1, 2R + ⌈wt(w)/2⌉ - t)`, which improves the bound
`max(2R + 1, 2R + wt(w) - 2t)` of `NormalityConstantBlock` whenever `wt(w) ≥ 2t + 3`, and the
coordinate `i` is acceptable as soon as `wt(w) ≤ 2t + 2`.  For `t = 1`: **every coordinate on a
codeword of weight at most four is acceptable**, so every binary linear code with a nonzero
codeword of weight `≤ 4` is normal.

The new ingredient is the *half flip*: for any word `y`, flip `⌊wt(w)/2⌋` positions of the
support of `w` and cover the result within `R` by some `b ∈ C`; then both `b` and `b + w`, which
lie in opposite halves, are within `R + ⌈wt(w)/2⌉` of `y`.  This is applied to the far half in
the unbalanced case of the sliding argument of `NormalityConstantBlock`.
-/

namespace InfoTheory.PaperProofs.NormalityHalfFlip

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock

variable {n : ℕ}

/-- Indicator vector of a finset. -/
def ind (P : Finset (Fin n)) : Fin n → ZMod 2 := fun k => if k ∈ P then 1 else 0

theorem weight_ind (P : Finset (Fin n)) : weight (ind P) = P.card := by
  unfold weight ind
  congr 1
  ext k
  by_cases hk : k ∈ P <;> simp [hk]

theorem weight_ind_add (P : Finset (Fin n)) (w : Fin n → ZMod 2)
    (hP : P ⊆ Finset.univ.filter fun k => w k ≠ 0) :
    weight (ind P + w) = weight w - P.card := by
  have hsd : (Finset.univ.filter fun k => (ind P + w) k ≠ 0) =
      (Finset.univ.filter fun k => w k ≠ 0) \ P := by
    ext k
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Pi.add_apply, ind]
    by_cases hk : k ∈ P
    · have hw : w k ≠ 0 := (Finset.mem_filter.1 (hP hk)).2
      have hw1 := zmod2_eq_one_of_ne_zero hw
      rw [ite_eq_left_iff.mpr (fun h => absurd hk h), hw1]
      simp only [hk, not_true_eq_false, and_false, iff_false, not_not]
      decide
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk), zero_add]
      simp [hk]
  unfold weight
  rw [hsd, Finset.card_sdiff_of_subset hP]

theorem dist_add_right (u v w : Fin n → ZMod 2) :
    hammingDistVec (u + w) (v + w) = hammingDistVec u v := by
  unfold hammingDistVec
  congr 1
  apply Finset.filter_congr
  intro k _
  simp only [Pi.add_apply, ne_eq, add_left_inj]

/-- **Half flip.**  For every word `y` and `w ∈ C` there is `b ∈ C` such that both `b` and
    `b + w` are within `R + ⌈wt(w)/2⌉` of `y`. -/
theorem half_flip (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (w : Fin n → ZMod 2)
    (y : Fin n → ZMod 2) :
    ∃ b ∈ C, hammingDistVec y b ≤ coveringRadius C + (weight w - weight w / 2) ∧
      hammingDistVec y (b + w) ≤ coveringRadius C + (weight w - weight w / 2) := by
  classical
  have hcard : weight w / 2 ≤ (Finset.univ.filter fun k => w k ≠ 0).card :=
    Nat.div_le_self _ _
  obtain ⟨P, hPS, hPcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨b, hbC, hb⟩ := coveringRadius_mem C (y + ind P)
  refine ⟨b, hbC, ?_, ?_⟩
  · have h1 := dist_triangle y (y + ind P) b
    rw [dist_self_add, weight_ind, hPcard] at h1
    have : weight w / 2 ≤ weight w - weight w / 2 := by omega
    omega
  · have h1 := dist_triangle y (y + ind P + w) (b + w)
    have h2 : hammingDistVec y (y + ind P + w) = weight w - weight w / 2 := by
      rw [add_assoc, dist_self_add, weight_ind_add P w hPS, hPcard]
    rw [h2, dist_add_right] at h1
    omega

/-- **Main lemma (half-flip form).** -/
theorem exists_pair_half_flip (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i)
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw : w i = 1) (x : Fin n → ZMod 2) :
    ∃ c₀ ∈ C, c₀ i = 0 ∧ ∃ c₁ ∈ C, c₁ i = 1 ∧
      (hammingDistVec x c₀ + hammingDistVec x c₁ ≤ 2 * coveringRadius C + 1 ∨
        (T.card ≤ coveringRadius C ∧
          hammingDistVec x c₀ + hammingDistVec x c₁ + T.card ≤
            2 * coveringRadius C + (weight w - weight w / 2))) := by
  classical
  set R := coveringRadius C
  set t := T.card
  set h := weight w - weight w / 2
  set S₀ : Finset (Fin n → ZMod 2) := Finset.univ.filter fun c => c ∈ C ∧ c i = 0
  set S₁ : Finset (Fin n → ZMod 2) := Finset.univ.filter fun c => c ∈ C ∧ c i = 1
  have hS₀ : S₀.Nonempty := ⟨0, by simp [S₀, C.zero_mem]⟩
  have hS₁ : S₁.Nonempty := ⟨w, by simp [S₁, hwC, hw]⟩
  obtain ⟨c₀, hc₀S, hc₀min⟩ := Finset.exists_min_image S₀ (outDist T x) hS₀
  obtain ⟨c₁, hc₁S, hc₁min⟩ := Finset.exists_min_image S₁ (outDist T x) hS₁
  simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀S hc₁S hc₀min hc₁min
  set A := outDist T x c₀
  set B := outDist T x c₁
  have hblock : ∀ c ∈ C, ∀ a : ZMod 2, c i = a → ∀ k ∈ T, c k = a := fun c hc a ha k hk =>
    (hT c hc k hk).trans ha
  have hd₀ := dist_split T x c₀ 0 (hblock c₀ hc₀S.1 0 hc₀S.2)
  have hd₁ := dist_split T x c₁ 1 (hblock c₁ hc₁S.1 1 hc₁S.2)
  have hsum : hammingDistVec x c₀ + hammingDistVec x c₁ = A + B + t := by
    rw [hd₀, hd₁]; have := inDist_add T x; omega
  -- every word has codewords in both halves within `R + h` (half flip)
  have hhalf : ∀ y : Fin n → ZMod 2, ∀ a : ZMod 2,
      ∃ c ∈ C, c i = a ∧ hammingDistVec y c ≤ R + h := by
    intro y a
    obtain ⟨b, hbC, hb1, hb2⟩ := half_flip C w y
    have hbw : b + w ∈ C := C.add_mem hbC hwC
    rcases zmod2_cases (b i) with hbi | hbi <;> rcases zmod2_cases a with ha | ha <;> subst ha
    · exact ⟨b, hbC, hbi, hb1⟩
    · exact ⟨b + w, hbw, by simp [hbi, hw], hb2⟩
    · exact ⟨b + w, hbw, by rw [Pi.add_apply, hbi, hw]; decide, hb2⟩
    · exact ⟨b, hbC, hbi, hb1⟩
  -- covering the rewritten words (sliding)
  have hcov : ∀ s ≤ t, A + s ≤ R ∨ B + t ≤ R + s := by
    intro s hs
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hs
    obtain ⟨c, hcC, hc⟩ := coveringRadius_mem C (rewrite T U x)
    rcases zmod2_cases (c i) with hci | hci
    · left
      have := dist_split T (rewrite T U x) c 0 (hblock c hcC 0 hci)
      rw [outDist_rewrite T U hUT, inDist_rewrite_zero T U hUT, hUcard] at this
      have := hc₀min c ⟨hcC, hci⟩
      omega
    · right
      have := dist_split T (rewrite T U x) c 1 (hblock c hcC 1 hci)
      rw [outDist_rewrite T U hUT] at this
      have h1 := inDist_rewrite_one T U hUT x
      have := hc₁min c ⟨hcC, hci⟩
      omega
  -- far-half bounds from the half flip
  have hfar₁ : B + t ≤ R + h := by
    obtain ⟨c, hcC, hci, hc⟩ := hhalf (rewrite T ∅ x) 1
    have := dist_split T (rewrite T ∅ x) c 1 (hblock c hcC 1 hci)
    rw [outDist_rewrite T ∅ (Finset.empty_subset T)] at this
    have h1 := inDist_rewrite_one T ∅ (Finset.empty_subset T) x
    have := hc₁min c ⟨hcC, hci⟩
    simp only [Finset.card_empty] at h1
    omega
  have hfar₀ : A + t ≤ R + h := by
    obtain ⟨c, hcC, hci, hc⟩ := hhalf (rewrite T T x) 0
    have := dist_split T (rewrite T T x) c 0 (hblock c hcC 0 hci)
    rw [outDist_rewrite T T (subset_refl T), inDist_rewrite_zero T T (subset_refl T)] at this
    have := hc₀min c ⟨hcC, hci⟩
    omega
  refine ⟨c₀, hc₀S.1, hc₀S.2, c₁, hc₁S.1, hc₁S.2, ?_⟩
  rw [hsum]
  by_cases hA : A + t ≤ R
  · right; constructor <;> omega
  by_cases hB : B + t ≤ R
  · right; constructor <;> omega
  left
  by_cases hAR : A ≤ R
  · rcases hcov (R - A + 1) (by omega) with h | h <;> omega
  · rcases hcov 0 (by omega) with h | h <;> omega

/-- **Half-flip norm bound.**  `N⁽ⁱ⁾ ≤ max(2R + 1, 2R + ⌈wt(w)/2⌉ - t)`. -/
theorem normAt_le_half_flip (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i)
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw : w i = 1) :
    normAt C i ≤
      ((max (2 * coveringRadius C + 1)
        (2 * coveringRadius C + (weight w - weight w / 2) - T.card) : ℕ) : ℕ∞) := by
  rw [normAt_le_iff]
  intro x
  obtain ⟨c₀, hc₀, h₀, c₁, hc₁, h₁, hor⟩ := exists_pair_half_flip C i T hT hwC hw x
  refine ⟨c₀, hc₀, h₀, c₁, hc₁, h₁, ?_⟩
  rcases hor with hle | ⟨_, hle⟩ <;> omega

/-- **Acceptability.**  `i` is acceptable if some `w ∈ C` with `w i = 1` has
    `wt(w) ≤ 2t + 2`, where `t = |T|`. -/
theorem normAt_le_of_weight_le (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i)
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw : w i = 1) (hwt : weight w ≤ 2 * T.card + 2) :
    normAt C i ≤ 2 * (coveringRadius C : ℕ∞) + 1 := by
  have hcast : 2 * (coveringRadius C : ℕ∞) + 1 = ((2 * coveringRadius C + 1 : ℕ) : ℕ∞) := by
    push_cast; rfl
  rw [hcast, normAt_le_iff]
  intro x
  obtain ⟨c₀, hc₀, h₀, c₁, hc₁, h₁, hor⟩ := exists_pair_half_flip C i T hT hwC hw x
  refine ⟨c₀, hc₀, h₀, c₁, hc₁, h₁, ?_⟩
  rcases hor with hle | ⟨_, hle⟩ <;> omega

/-- **Every coordinate on a codeword of weight at most four is acceptable.** -/
theorem normAt_le_of_mem_weight_le_four (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw : w i ≠ 0) (hwt : weight w ≤ 4) :
    normAt C i ≤ 2 * (coveringRadius C : ℕ∞) + 1 := by
  refine normAt_le_of_weight_le C i {i} (fun c _ k hk => by rw [Finset.mem_singleton.1 hk])
    hwC (zmod2_eq_one_of_ne_zero hw) ?_
  simpa using hwt

/-- **Codes with a nonzero codeword of weight `≤ 4` are normal** (in particular every binary
    linear code of minimum distance at most four). -/
theorem isNormal_of_weight_le_four (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw0 : w ≠ 0) (hwt : weight w ≤ 4) : IsNormal C := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext h)
  exact ⟨i, normAt_le_of_mem_weight_le_four C i hwC hi hwt⟩

run_cmd do
  for result in #[``half_flip, ``exists_pair_half_flip, ``normAt_le_half_flip,
      ``normAt_le_of_weight_le, ``normAt_le_of_mem_weight_le_four,
      ``isNormal_of_weight_le_four] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NormalityHalfFlip
