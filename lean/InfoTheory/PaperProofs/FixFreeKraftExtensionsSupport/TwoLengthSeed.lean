import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Codes
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Order.Preorder.Finite

/-! Exact two-length seeds over a finite alphabet. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped FinsetFamily

private theorem exists_lowerSet_card {P : Type*} [Fintype P] [PartialOrder P] {r : ℕ}
    (hr : r ≤ Fintype.card P) :
    ∃ S : Finset P, S.card = r ∧ IsLowerSet (S : Set P) := by
  classical
  induction r with
  | zero => exact ⟨∅, rfl, by simp [IsLowerSet]⟩
  | succ r ih =>
    obtain ⟨S, hS, hlower⟩ := ih (by omega)
    have hnonempty : ((univ : Finset P) \ S).Nonempty := by
      obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card
        (show S.card < (univ : Finset P).card by rw [hS, card_univ]; omega)
      exact ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩
    obtain ⟨a, ha⟩ := Finset.exists_minimal hnonempty
    have ha' : a ∉ S := (mem_sdiff.mp ha.prop).2
    refine ⟨insert a S, by simp [ha', hS], ?_⟩
    intro x y hy hx
    simp only [mem_coe, mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · by_cases hys : y ∈ S
      · exact Or.inr hys
      · exact Or.inl (le_antisymm hy (ha.le_of_le (mem_sdiff.mpr ⟨mem_univ _, hys⟩) hy))
    · exact Or.inr (hlower hy hx)

private theorem lowerSet_card_inter {P : Type*} [Fintype P] [DistribLattice P] [DecidableEq P]
    (A B : Finset P) (hA : IsLowerSet (A : Set P)) (hB : IsLowerSet (B : Set P)) :
    A.card * B.card ≤ (A ∩ B).card * Fintype.card P := by
  refine (Finset.le_card_infs_mul_card_sups A B).trans (Nat.mul_le_mul ?_ ?_)
  · apply card_le_card
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_infs.mp hx
    exact mem_inter.mpr ⟨hA inf_le_left ha, hB inf_le_right hb⟩
  · rw [← card_univ]
    exact card_le_card (subset_univ _)

private theorem front_wordEquiv {α : Type*} {k L : ℕ} (hk : k ≤ L) (w : Fin L → α) :
    front hk (wordEquiv α L w) =
      wordEquiv α k (fun i => w ⟨i, i.isLt.trans_le hk⟩) := by
  apply (wordEquiv α k).symm.injective
  funext i
  change (List.ofFn w |>.take k)[(i : ℕ)]'(by
    simp only [List.length_take, List.length_ofFn, Nat.lt_min]
    exact ⟨i.isLt, i.isLt.trans_le hk⟩) = _
  simp

private theorem back_wordEquiv {α : Type*} {k L : ℕ} (hk : k ≤ L) (w : Fin L → α) :
    back hk (wordEquiv α L w) =
      wordEquiv α k (fun i => w ⟨L - k + i, by omega⟩) := by
  apply (wordEquiv α k).symm.injective
  funext i
  change (List.ofFn w |>.drop (L - k))[(i : ℕ)]'(by
    simp only [List.length_drop, List.length_ofFn]
    have := i.isLt
    omega) = _
  simp

private theorem density_overlap_lowerSet {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {k L : ℕ} (hk : k ≤ L) (S : Finset (Fin k → α)) (hs : IsLowerSet (S : Set (Fin k → α))) :
    density (S.map (wordEquiv α k).toEmbedding) ^ 2 ≤
      density (overlap hk (S.map (wordEquiv α k).toEmbedding)) := by
  classical
  let D := S.map (wordEquiv α k).toEmbedding
  let e := wordEquiv α L
  let A := (univ : Finset (Fin L → α)).filter fun w => front hk (e w) ∈ D
  let B := (univ : Finset (Fin L → α)).filter fun w => back hk (e w) ∈ D
  have ha (w : Fin L → α) : w ∈ A ↔ (fun i : Fin k => w ⟨i, i.isLt.trans_le hk⟩) ∈ S := by
    simp [A, e, front_wordEquiv, D]
  have hb (w : Fin L → α) :
      w ∈ B ↔ (fun i : Fin k => w ⟨L - k + i, by omega⟩) ∈ S := by
    simp [B, e, back_wordEquiv, D]
  have haLower : IsLowerSet (A : Set (Fin L → α)) :=
    fun _ _ hxy hy => (ha _).mpr (hs (fun i => hxy _) ((ha _).mp hy))
  have hbLower : IsLowerSet (B : Set (Fin L → α)) :=
    fun _ _ hxy hy => (hb _).mpr (hs (fun i => hxy _) ((hb _).mp hy))
  have hcard := lowerSet_card_inter A B haLower hbLower
  let U : Finset (Word α 0) := univ
  have hU : density U = 1 := by simp [U, density, card_word]
  have haMap : A.map e.toEmbedding = endBlocks hk (Nat.zero_le L) D U := by
    ext w
    simp [A, U, mem_map_equiv]
  have hbMap : B.map e.toEmbedding = endBlocks (Nat.zero_le L) hk U D := by
    ext w
    simp [B, U, mem_map_equiv]
  have hAB : (A ∩ B).map e.toEmbedding = overlap hk D := by
    ext w
    simp [A, B, overlap, mem_map_equiv]
  have hAd : density (A.map e.toEmbedding) = density D := by
    rw [haMap, density_endBlocks (by omega), hU, mul_one]
  have hBd : density (B.map e.toEmbedding) = density D := by
    rw [hbMap, density_endBlocks (by omega), hU, one_mul]
  have hq : 0 < (Fintype.card α : ℚ) ^ L := by positivity
  have hab : (((A.card : ℚ) * B.card) ≤ ((A ∩ B).card : ℚ) * (Fintype.card α : ℚ) ^ L) := by
    exact_mod_cast (by simpa only [Fintype.card_pi_const, Fintype.card_fin] using hcard)
  change density D ^ 2 ≤ density (overlap hk D)
  rw [sq, ← hAB]
  nth_rw 1 [← hAd]
  rw [← hBd]
  simp only [density, card_map]
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hq hq) hq).2
  nlinarith only [mul_le_mul_of_nonneg_right hab hq.le]

/-- Two positive lengths over any finite alphabet admit a fix-free seed at
the three-quarters bound. Coordinatewise lower sets make the two end
constraints positively correlated by the four-functions theorem. -/
theorem twoLength_seed {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {k L r s : ℕ} (hk : 0 < k) (hkL : k < L)
    (hK : (r : ℚ) / (Fintype.card α : ℚ) ^ k + (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤ 3 / 4) :
    ExtendsBy ([] : List (List α)) k L r s := by
  classical
  have hs : 0 ≤ (s : ℚ) / (Fintype.card α : ℚ) ^ L := by positivity
  have hr : (r : ℚ) ≤ (Fintype.card α : ℚ) ^ k := by
    apply (div_le_one (by positivity)).mp
    linarith
  obtain ⟨S, hc, hS⟩ := exists_lowerSet_card (P := Fin k → α)
    (r := r) (by simpa only [Fintype.card_pi_const, Fintype.card_fin] using
      (show r ≤ Fintype.card α ^ k by exact_mod_cast hr))
  let D := S.map (wordEquiv α k).toEmbedding
  have hJ := density_overlap_lowerSet hkL.le S hS
  have hC : IsBifix ([] : List (List α)) := by simp [IsBifix]
  have hm : ∀ c ∈ ([] : List (List α)), c.length ≤ 0 := by simp
  apply extendsBy_of_overlap hC hm hk hkL (by omega)
    (density_allowedLeft hC hm) (density_allowedRight hC hm) D ?_ (by simpa [D] using hc) ?_ ?_
  · intro w _
    simp
  · change density D ^ 2 ≤ density (overlap hkL.le D) at hJ
    norm_num [kraft]
    nlinarith only [hJ, sq_nonneg (density D - 1 / 2)]
  · simpa [kraft] using hK

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
