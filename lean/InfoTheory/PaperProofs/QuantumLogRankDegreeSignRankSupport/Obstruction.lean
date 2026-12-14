import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.Parseval

/-! The gated inner-product witness and its exact rank-one distance. -/

open Finset Matrix
open scoped RealInnerProductSpace

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

private def allOneWord (q : ℕ) : Word q := fun _ => 1

/-- In the witness, the right-hand block is a gate for the binary inner product. -/
def gatedInnerProduct {m q : ℕ} (x : Word m) (y : Word m × Word q) : ZMod 2 :=
  dotProduct x y.1 * ∏ j, y.2 j

theorem gatedInnerProduct_restrict {m q : ℕ} (x z : Word m) :
    gatedInnerProduct x (z, allOneWord q) = dotProduct x z := by
  simp [gatedInnerProduct, allOneWord]

private theorem gate_zero_of_ne {q : ℕ} {w : Word q} (h : w ≠ allOneWord q) :
    ∏ j, w j = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 1 := by
    by_contra! h₁
    exact h (funext h₁)
  have hj₀ : w j = 0 := by
    have hv : (w j).val = 0 ∨ (w j).val = 1 := by have := (w j).val_lt; omega
    rcases hv with hz | ho
    · exact (ZMod.val_eq_zero _).mp hz
    · exact (hj ((ZMod.val_injective 2) (ho.trans (by decide)))).elim
  exact prod_eq_zero (mem_univ j) hj₀

noncomputable def gatedSignRow {m q : ℕ} (x : Word m) : Rows (Word m × Word q) :=
  WithLp.toLp 2 (fun y => binarySign (gatedInnerProduct x y))

noncomputable def gateComplementRow (m q : ℕ) : Rows (Word m × Word q) :=
  WithLp.toLp 2 (fun y => if y.2 = allOneWord q then 0 else 1)

noncomputable def gateComplementLine (m q : ℕ) : Submodule ℝ (Rows (Word m × Word q)) :=
  Submodule.span ℝ {gateComplementRow m q}

theorem gateComplementLine_rank_one {m q : ℕ} (hq : 0 < q) :
    Module.finrank ℝ (gateComplementLine m q) = 1 := by
  have hd : (0 : Word q) ≠ allOneWord q := by
    intro h
    have hz := congrFun h ⟨0,hq⟩
    exact (by decide : (0 : ZMod 2) ≠ 1) hz
  have hne : gateComplementRow m q ≠ 0 := by
    intro h
    have he := congrArg (fun v : Rows (Word m × Word q) => v (0,0)) h
    simp [gateComplementRow, hd] at he
  exact finrank_span_singleton hne

private theorem gateComplement_projection {m q : ℕ} (x : Word m) :
    (gateComplementLine m q).starProjection (gatedSignRow (q := q) x) = gateComplementRow m q := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.subset_span (Set.mem_singleton _))
  intro u hu
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [real_inner_smul_right]
  suffices ⟪gatedSignRow (q := q) x-gateComplementRow m q, gateComplementRow m q⟫ = 0 by
    simp [this]
  rw [PiLp.inner_apply]
  apply sum_eq_zero
  rintro ⟨z,w⟩ _
  by_cases h : w = allOneWord q
  · simp [gateComplementRow, h]
  · simp [gateComplementRow, gatedSignRow, gatedInnerProduct, gate_zero_of_ne h, binarySign, h]

/-- Every row has the exact error (2^{1-d}) for the manuscript's line when (q=d-1>0).
The active gate occupies exactly one out of (2^q) right-hand-block words. -/
theorem gatedSignRow_error {m q : ℕ} (x : Word m) :
    projectionError (gateComplementLine m q) (gatedSignRow x) = 1 / ((2 : ℝ)^q) := by
  unfold projectionError
  rw [gateComplement_projection, EuclideanSpace.real_norm_sq_eq]
  have hsum : (∑ y : Word m × Word q, ((gatedSignRow (q := q) x - gateComplementRow m q) y)^2) =
      Fintype.card (Word m) := by
    calc
      _ = ∑ y : Word m × Word q, (if y.2 = allOneWord q then 1 else 0 : ℝ) := by
        apply sum_congr rfl
        rintro ⟨z,w⟩ _
        by_cases h : w = allOneWord q
        · simpa [gatedSignRow, gateComplementRow, h] using binarySign_sq (gatedInnerProduct x (z,w))
        · simp [gatedSignRow, gateComplementRow, h, gatedInnerProduct, gate_zero_of_ne h, binarySign]
      _ = _ := by rw [Fintype.sum_prod_type]; simp
  have hm : (0 : ℝ) < Fintype.card (Word m) := by exact_mod_cast Fintype.card_pos
  rw [hsum, Fintype.card_prod, Nat.cast_mul, div_mul_eq_div_div, div_self hm.ne']
  simp [Word]

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
