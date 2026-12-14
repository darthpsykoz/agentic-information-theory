import InfoTheory.Problems.QuantumLdpcRateDistance
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Exact projection of binary CSS check matrices

Project a CSS pair away from a coordinate set and enough additional columns to recover
the full rank of the opposite check matrix. This keeps the kernel dimension and the
zero-extension test for logical operators explicit.
-/

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoff

open Matrix
open InfoTheory.Problems.QuantumLdpcRateDistance
open scoped BigOperators Matrix

private abbrev Binary := ZMod 2

/-- Restrict a binary matrix to the selected columns. -/
def restrictColumns {r m : ℕ} (H : Matrix (Fin r) (Fin m) Binary)
    (A : Finset (Fin m)) : Matrix (Fin r) A Binary :=
  H.submatrix id Subtype.val

/-- Extend a word by zero outside the selected coordinates. -/
def extendWord {m : ℕ} (A : Finset (Fin m)) : (A → Binary) →ₗ[Binary] Fin m → Binary where
  toFun u i := if h : i ∈ A then u ⟨i, h⟩ else 0
  map_add' u v := by
    funext i
    by_cases h : i ∈ A <;> simp [h]
  map_smul' c u := by
    funext i
    by_cases h : i ∈ A <;> simp [h]

/-- The subspace of words supported in a fixed coordinate set. -/
def supportedWords {m : ℕ} (A : Finset (Fin m)) : Submodule Binary (Fin m → Binary) :=
  LinearMap.range (extendWord A)

private theorem mem_supportedWords {m : ℕ} (A : Finset (Fin m)) (v : Fin m → Binary) :
    v ∈ supportedWords A ↔ ∀ i ∉ A, v i = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ i hi
    simp [extendWord, hi]
  · intro hv
    refine ⟨fun i => v i, ?_⟩
    funext i
    by_cases hi : i ∈ A
    · simp [extendWord, hi]
    · simpa [extendWord, hi] using (hv i hi).symm

private theorem extendWord_injective {m : ℕ} (A : Finset (Fin m)) :
    Function.Injective (extendWord A) := by
  intro u v h
  funext i
  simpa [extendWord, i.property] using congrFun h i.val

private theorem mulVec_extendWord {r m : ℕ} (H : Matrix (Fin r) (Fin m) Binary)
    (A : Finset (Fin m)) (u : A → Binary) :
    H *ᵥ extendWord A u = restrictColumns H A *ᵥ u := by
  funext i
  simp only [mulVec, dotProduct, restrictColumns, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ A)]
  have hzero : (∑ j with j ∉ A, H i j * extendWord A u j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [extendWord, (Finset.mem_filter.mp hj).2]
  rw [hzero, add_zero, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  apply Finset.sum_congr rfl
  intro j _
  simp [extendWord, j.property]

private theorem extendWord_map_ker {r m : ℕ} (H : Matrix (Fin r) (Fin m) Binary)
    (A : Finset (Fin m)) :
    Submodule.map (extendWord A) (LinearMap.ker (restrictColumns H A).mulVecLin) =
      supportedWords A ⊓ LinearMap.ker H.mulVecLin := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, rfl⟩, by simpa [LinearMap.mem_ker, mulVec_extendWord] using hu⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    exact ⟨u, by simpa [LinearMap.mem_ker, mulVec_extendWord] using hu, rfl⟩

private theorem finrank_supported_ker_add_rank {r m : ℕ}
    (H : Matrix (Fin r) (Fin m) Binary) (A : Finset (Fin m)) :
    Module.finrank Binary ↥(supportedWords A ⊓ LinearMap.ker H.mulVecLin) +
      (restrictColumns H A).rank = A.card := by
  rw [← extendWord_map_ker]
  let e := Submodule.equivMapOfInjective (extendWord A) (extendWord_injective A)
    (LinearMap.ker (restrictColumns H A).mulVecLin)
  rw [← e.finrank_eq]
  have h := (restrictColumns H A).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_coe, ← Matrix.rank] at h
  omega

private theorem rowSpace_eq_range {r m : ℕ} (H : Matrix (Fin r) (Fin m) Binary) :
    rowSpace H = LinearMap.range H.vecMulLinear := by
  rw [range_vecMulLinear]
  unfold rowSpace
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Matrix.row]
  exact exists_congr (fun i => eq_comm)

private theorem span_cols_in {r m : ℕ} (H : Matrix (Fin r) (Fin m) Binary)
    (A : Finset (Fin m)) :
    Set.range (restrictColumns H A).col = H.col '' (A : Set (Fin m)) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

/-- Choose enough columns outside `A` to extend a basis of its column space to the
full column space. -/
theorem exists_projection_columns {x m : ℕ} (Hx : Matrix (Fin x) (Fin m) Binary)
    (hx : Hx.rank = x) (A : Finset (Fin m)) :
    ∃ P : Finset (Fin m), Disjoint A P ∧
      P.card = x - (restrictColumns Hx A).rank ∧
      (restrictColumns Hx (A ∪ P)).rank = x := by
  classical
  have hEmpty : LinearIndepOn Binary Hx.col (∅ : Set (Fin m)) := linearIndependent_empty_type
  obtain ⟨I, hIA, -, hspanAI, hI⟩ := exists_linearIndepOn_extension hEmpty (Set.empty_subset
    (A : Set (Fin m)))
  obtain ⟨B, -, hIB, hspanFull, hB⟩ := exists_linearIndepOn_extension hI (Set.subset_univ I)
  have hspanI : Submodule.span Binary (Hx.col '' I) =
      Submodule.span Binary (Hx.col '' (A : Set (Fin m))) :=
    le_antisymm (Submodule.span_mono (Set.image_mono hIA)) (Submodule.span_le.mpr hspanAI)
  have hspanB : Submodule.span Binary (Hx.col '' B) = Submodule.span Binary (Set.range Hx.col) := by
    apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    simpa only [Set.image_univ] using (Submodule.span_le.mpr hspanFull)
  let Ifin : Finset (Fin m) := I.toFinset
  let Bfin : Finset (Fin m) := B.toFinset
  have hcardI : (restrictColumns Hx A).rank = Ifin.card := by
    rw [Matrix.rank_eq_finrank_span_cols, span_cols_in, ← hspanI, Set.image_eq_range Hx.col I]
    simpa [Ifin] using finrank_span_eq_card hI
  have hcardB : x = Bfin.card := by
    rw [← hx, Matrix.rank_eq_finrank_span_cols, ← hspanB, Set.image_eq_range Hx.col B]
    simpa [Bfin] using finrank_span_eq_card hB
  have hIBfin : Ifin ⊆ Bfin := by simpa [Ifin, Bfin] using hIB
  have hIinter : Bfin ∩ A = Ifin := by
    apply Finset.Subset.antisymm
    · intro i hi
      have hiB : i ∈ B := by simpa [Bfin] using (Finset.mem_inter.mp hi).1
      have hiA : i ∈ (A : Set (Fin m)) := (Finset.mem_inter.mp hi).2
      have hiI : i ∈ I := by
        by_contra hiI
        have hSpan := hspanAI (Set.mem_image_of_mem Hx.col hiA)
        exact (hB.mono (Set.insert_subset hiB hIB)).notMem_span_of_insert hiI hSpan
      simpa [Ifin] using hiI
    · intro i hi
      refine Finset.mem_inter.mpr ⟨hIBfin hi, ?_⟩
      exact hIA (by simpa [Ifin] using hi)
  let P := Bfin \ A
  refine ⟨P, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr (fun i hiA hiP => (Finset.mem_sdiff.mp hiP).2 hiA)
  · have hcard : (Bfin ∩ A).card + (Bfin \ A).card = Bfin.card :=
      Finset.card_inter_add_card_sdiff _ _
    rw [hIinter] at hcard
    dsimp [P]
    omega
  · have hsub : B ⊆ ((A ∪ P : Finset (Fin m)) : Set (Fin m)) := by
      intro i hi
      by_cases hiA : i ∈ A
      · exact Finset.mem_union_left _ hiA
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨by simpa [Bfin] using hi, hiA⟩)
    apply le_antisymm
    · simpa [hx, restrictColumns] using Hx.rank_submatrix_le id (fun i : ↑(A ∪ P) => i.val)
    · calc
        x = Module.finrank Binary (Submodule.span Binary (Hx.col '' B)) := by
          rw [hspanB, ← Matrix.rank_eq_finrank_span_cols, hx]
        _ ≤ (restrictColumns Hx (A ∪ P)).rank := by
          rw [Matrix.rank_eq_finrank_span_cols, span_cols_in]
          exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hsub))

private abbrev restrictWord {m : ℕ} (J : Finset (Fin m)) :=
  LinearMap.funLeft Binary Binary (Subtype.val : J → Fin m)

private theorem restrictWord_vecMulLinear {r m : ℕ} (H : Matrix (Fin r) (Fin m) Binary)
    (J : Finset (Fin m)) :
    (restrictWord J).comp H.vecMulLinear = (restrictColumns H J).vecMulLinear := by
  ext v j
  rfl

private theorem restrictWord_ker_on_rows {r m : ℕ} (H : Matrix (Fin r) (Fin m) Binary)
    (J : Finset (Fin m)) :
    Submodule.map (rowSpace H).subtype
        (LinearMap.ker ((restrictWord J).comp (rowSpace H).subtype)) =
      rowSpace H ⊓ supportedWords Jᶜ := by
  ext v
  rw [Submodule.mem_inf, mem_supportedWords]
  constructor
  · rintro ⟨u, hU, rfl⟩
    refine ⟨u.property, fun i hi => ?_⟩
    have hiJ : i ∈ J := by simpa using hi
    exact congrFun (LinearMap.mem_ker.mp hU) ⟨i, hiJ⟩
  · rintro ⟨hv, hs⟩
    refine ⟨⟨v, hv⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    funext i
    exact hs i (by simp)

private theorem rank_add_supported_row_finrank {r m : ℕ}
    (H : Matrix (Fin r) (Fin m) Binary) (J : Finset (Fin m)) :
    (restrictColumns H J).rank +
      Module.finrank Binary ↥(rowSpace H ⊓ supportedWords Jᶜ) = H.rank := by
  let f := (restrictWord J).comp (rowSpace H).subtype
  have hrange : LinearMap.range f = LinearMap.range (restrictColumns H J).vecMulLinear := by
    unfold f
    rw [LinearMap.range_comp, Submodule.range_subtype, rowSpace_eq_range,
      ← LinearMap.range_comp, restrictWord_vecMulLinear]
  let e := Submodule.equivMapOfInjective (rowSpace H).subtype Subtype.val_injective
    (LinearMap.ker f)
  have hker : Module.finrank Binary (LinearMap.ker f) =
      Module.finrank Binary ↥(rowSpace H ⊓ supportedWords Jᶜ) := by
    refine e.finrank_eq.trans ?_
    rw [show f = (restrictWord J).comp (rowSpace H).subtype from rfl, restrictWord_ker_on_rows]
  have hspace : Module.finrank Binary (rowSpace H) = H.rank := by
    rw [rowSpace_eq_range, ← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  rw [← hker, ← hspace, Matrix.rank_eq_finrank_span_row, ← range_vecMulLinear, ← hrange]
  exact f.finrank_range_add_finrank_ker

/-- Lemma 9. With `J` the complement of the original coordinate set and its additional
pivot columns, the projection of the Z checks loses precisely the Z checks supported
on the original set. Its kernel has the stated dimension, and zero-extension lifts each
nonzero kernel word to a nontrivial X logical. -/
theorem css_graph_edge_projection {x z m : ℕ} (Hx : Matrix (Fin x) (Fin m) Binary)
    (Hz : Matrix (Fin z) (Fin m) Binary)
    (hcss : Hx * Hzᵀ = 0) (hx : Hx.rank = x) (hz : Hz.rank = z)
    (A P : Finset (Fin m)) (hdisj : Disjoint A P)
    (hP : P.card = x - (restrictColumns Hx A).rank)
    (hfull : (restrictColumns Hx (A ∪ P)).rank = x) :
    let J := (A ∪ P)ᶜ
    let a := (restrictColumns Hx A).rank
    let tZ := Module.finrank Binary ↥(rowSpace Hz ⊓ supportedWords A)
    let h := A.card - a - tZ
    let k := m - x - z
    (restrictColumns Hz J).rank = z - tZ ∧
      Module.finrank Binary (LinearMap.ker (restrictColumns Hz J).mulVecLin) = k - h ∧
      ∀ u : J → Binary, u ≠ 0 → restrictColumns Hz J *ᵥ u = 0 →
        Hz *ᵥ extendWord J u = 0 ∧ extendWord J u ∉ rowSpace Hx := by
  dsimp only
  let J := (A ∪ P)ᶜ
  let a := (restrictColumns Hx A).rank
  let tZ := Module.finrank Binary ↥(rowSpace Hz ⊓ supportedWords A)
  have hZA : rowSpace Hz ≤ LinearMap.ker Hx.mulVecLin := by
    rw [rowSpace_eq_range]
    rintro v ⟨c, rfl⟩
    change Hx *ᵥ (c ᵥ* Hz) = 0
    rw [Matrix.mulVec_vecMul, hcss, Matrix.zero_mulVec]
  have hA_le : a ≤ x := by
    simpa [a, hx, restrictColumns] using Hx.rank_submatrix_le id (fun i : A => i.val)
  have hcard : (A ∪ P).card = A.card + P.card := Finset.card_union_of_disjoint hdisj
  have hfinA := finrank_supported_ker_add_rank Hx A
  have hfinAP := finrank_supported_ker_add_rank Hx (A ∪ P)
  rw [hfull, hcard, hP] at hfinAP
  have hkerEq : supportedWords A ⊓ LinearMap.ker Hx.mulVecLin =
      supportedWords (A ∪ P) ⊓ LinearMap.ker Hx.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      refine ⟨(mem_supportedWords _ _).mpr (fun i hi => ?_), hv.2⟩
      exact (mem_supportedWords _ _).mp hv.1 i
        (fun hiA => hi (Finset.mem_union_left _ hiA))
    · change a ≤ x at hA_le
      change _ + a = A.card at hfinA
      change _ + x = A.card + (x - a) at hfinAP
      omega
  have hsuppEq : rowSpace Hz ⊓ supportedWords (A ∪ P) = rowSpace Hz ⊓ supportedWords A := by
    apply le_antisymm
    · intro v hv
      have hs : v ∈ supportedWords (A ∪ P) ⊓ LinearMap.ker Hx.mulVecLin := ⟨hv.2, hZA hv.1⟩
      rw [← hkerEq] at hs
      exact ⟨hv.1, hs.1⟩
    · intro v hv
      have hs : v ∈ supportedWords A ⊓ LinearMap.ker Hx.mulVecLin := ⟨hv.2, hZA hv.1⟩
      rw [hkerEq] at hs
      exact ⟨hv.1, hs.1⟩
  have hrankJ := rank_add_supported_row_finrank Hz J
  have hJcomp : Jᶜ = A ∪ P := compl_compl _
  rw [hJcomp, hsuppEq, hz] at hrankJ
  change (restrictColumns Hz J).rank + tZ = z at hrankJ
  have hRankJ : (restrictColumns Hz J).rank = z - tZ := Nat.eq_sub_of_add_eq hrankJ
  refine ⟨hRankJ, ?_, ?_⟩
  · have hkerJ := (restrictColumns Hz J).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_pi, Fintype.card_coe] at hkerJ
    have hJcard : J.card + (A.card + P.card) = m := by
      simpa [J, hcard] using Finset.card_compl_add_card (A ∪ P)
    have hxker : x + Module.finrank Binary (LinearMap.ker Hx.mulVecLin) = m := by
      have h := Hx.mulVecLin.finrank_range_add_finrank_ker
      rwa [← Matrix.rank, hx, Module.finrank_pi, Fintype.card_fin] at h
    have hzspace : Module.finrank Binary (rowSpace Hz) = z := by
      rw [rowSpace_eq_range, ← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose, hz]
    have hzx : z ≤ Module.finrank Binary (LinearMap.ker Hx.mulVecLin) := by
      rw [← hzspace]
      exact Submodule.finrank_mono hZA
    have hT : tZ ≤ Module.finrank Binary ↥(supportedWords A ⊓ LinearMap.ker Hx.mulVecLin) :=
      Submodule.finrank_mono (show rowSpace Hz ⊓ supportedWords A ≤
        supportedWords A ⊓ LinearMap.ker Hx.mulVecLin from fun v hv => ⟨hv.2, hZA hv.1⟩)
    change P.card = x - a at hP
    change Module.finrank Binary (LinearMap.ker (restrictColumns Hz J).mulVecLin) =
      m - x - z - (A.card - a - tZ)
    have hxz : x + z ≤ m := by omega
    have hatZ : a + tZ ≤ A.card := by
      change Module.finrank Binary ↥(supportedWords A ⊓ LinearMap.ker Hx.mulVecLin) + a =
        A.card at hfinA
      omega
    calc
      _ = J.card - (restrictColumns Hz J).rank :=
        Nat.eq_sub_of_add_eq (by rw [add_comm]; exact hkerJ)
      _ = _ := by omega
  · intro u hu hus
    change (restrictColumns Hz J) *ᵥ u = 0 at hus
    refine ⟨(mulVec_extendWord Hz J u).trans hus, ?_⟩
    intro hv
    rw [rowSpace_eq_range] at hv
    obtain ⟨c, hc⟩ := hv
    have hc0 : (restrictColumns Hx (A ∪ P)).vecMulLinear c = 0 := by
      rw [← restrictWord_vecMulLinear, LinearMap.comp_apply, hc]
      funext i
      have hi : i.val ∉ J := by
        change i.val ∉ (A ∪ P)ᶜ
        rw [Finset.mem_compl]
        exact not_not_intro i.property
      change extendWord J u i.val = 0
      exact (mem_supportedWords _ _).mp ⟨u, rfl⟩ _ hi
    have hinj : Function.Injective (restrictColumns Hx (A ∪ P)).vecMul := by
      apply Matrix.vecMul_injective_iff.mpr
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
        ← Matrix.rank_eq_finrank_span_row, hfull, Fintype.card_fin]
    have hc' : c = 0 := hinj (by simpa using hc0)
    apply hu
    apply extendWord_injective J
    rw [← hc, hc', map_zero, map_zero]

run_cmd
  for result in #[``restrictColumns, ``extendWord, ``supportedWords,
      ``exists_projection_columns, ``css_graph_edge_projection] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CssQldpcGvTradeoff
