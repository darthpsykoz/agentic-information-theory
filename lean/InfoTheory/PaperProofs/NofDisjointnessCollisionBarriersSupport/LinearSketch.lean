import InfoTheory.Core.Entropy
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Exact finite laws of the linear and affine sketches. -/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open Finset
open scoped BigOperators

/-- The pushforward of the uniform input by an affine map. -/
noncomputable def affineLaw {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [Fintype M] [Fintype N]
    (f : M →ₗ[F] N) (b : N) : ProbDist N :=
  ProbDist.uniform.map fun x => f x + b

open Classical in
/-- Uniform input induces the uniform law on the translated linear image,
including zero mass outside that image. -/
theorem affineLaw_pmf {F M N : Type*} [Field F] [Fintype F]
    [AddCommGroup M] [Module F M] [Fintype M] [FiniteDimensional F M]
    [AddCommGroup N] [Module F N] [Fintype N]
    (f : M →ₗ[F] N) (b y : N) :
    (affineLaw f b).pmf y =
      if y - b ∈ f.range then 1 / (Fintype.card f.range : ℝ) else 0 := by
  unfold affineLaw ProbDist.map ProbDist.uniform
  have hterm (x : M) : f x + b = y ↔ f x = y - b := eq_sub_iff_add_eq.symm
  simp_rw [hterm]
  have hs : (∑ x : M, if f x = y - b then (1 : ℝ) / Fintype.card M else 0) =
      ((Finset.univ.filter (fun x => f x = y - b)).card : ℝ) / Fintype.card M := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hs]
  by_cases h : y - b ∈ f.range
  · rw [ite_eq_left h]
    obtain ⟨x₀, hx₀⟩ := LinearMap.mem_range.mp h
    have hcard : (Finset.univ.filter (fun x => f x = y - b)).card =
        Fintype.card f.ker := by
      rw [← Fintype.card_subtype, ← hx₀]
      exact Fintype.card_congr (f.toAddMonoidHom.fiberEquivKer x₀)
    have hc : Fintype.card M = Fintype.card f.range * Fintype.card f.ker := by
      rw [Module.card_eq_pow_finrank (K := F) (V := M),
        Module.card_eq_pow_finrank (K := F) (V := f.range),
        Module.card_eq_pow_finrank (K := F) (V := f.ker),
        ← pow_add, f.finrank_range_add_finrank_ker]
    rw [hcard, hc, Nat.cast_mul]
    have h₁ : (Fintype.card f.ker : ℝ) ≠ 0 := by positivity
    have h₂ : (Fintype.card f.range : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [ite_eq_right h]
    have hems : (Finset.univ.filter (fun x => f x = y - b)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h (LinearMap.mem_range.mpr ⟨x, (Finset.mem_filter.mp hx).2⟩)
    simp [hems]

private abbrev Vec (F : Type*) (m : ℕ) := Fin m → F

/-- The actual pair of simultaneous linear messages in Appendix B. -/
def rankSketch {F : Type*} [Field F] {m : ℕ} (A B : Matrix (Fin m) (Fin m) F) :
    Vec F m × Vec F m →ₗ[F] Vec F m × Vec F m :=
  (A.mulVecLin.coprod LinearMap.id).prod (B.mulVecLin.coprod LinearMap.id)

private theorem rankSketch_apply {F : Type*} [Field F] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) F) (u v : Vec F m) :
    rankSketch A B (u, v) = (A.mulVecLin u + v, B.mulVecLin u + v) := rfl

private theorem twoVec_add_eq_zero {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    (v : Vec F m) : v + v = 0 := by
  ext i
  change v i + v i = 0
  rw [← two_mul, show (2 : F) = 0 from CharP.cast_eq_zero F 2, zero_mul]

private theorem addSketchSum {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) F) (u v : Vec F m) :
    (A.mulVecLin u + v) + (B.mulVecLin u + v) = (A + B).mulVecLin u := by
  rw [Matrix.mulVecLin_add, LinearMap.add_apply]
  rw [show A.mulVecLin u + v + (B.mulVecLin u + v) =
      A.mulVecLin u + B.mulVecLin u + (v + v) by abel, twoVec_add_eq_zero, add_zero]

private def rankSketchImageEquiv {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) F) :
    (rankSketch A B).range ≃ Vec F m × (A + B).mulVecLin.range where
  toFun w := (w.val.1, ⟨w.val.1 + w.val.2, by
    obtain ⟨⟨u,v⟩, huv⟩ := LinearMap.mem_range.mp w.2
    rw [← huv, rankSketch_apply]
    exact LinearMap.mem_range.mpr ⟨u, (addSketchSum A B u v).symm⟩⟩)
  invFun w := ⟨(w.1, w.2.val - w.1), by
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp w.2.2
    let v := w.1 - A.mulVecLin u
    have hv : A.mulVecLin u + v = w.1 := by dsimp [v]; abel
    refine LinearMap.mem_range.mpr ⟨(u,v), ?_⟩
    rw [rankSketch_apply, hv]
    congr 1
    rw [← hu, ← addSketchSum A B u v, hv]
    abel⟩
  left_inv w := by
    apply Subtype.ext
    simp
  right_inv w := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp

open Classical in
/-- Lemma 5. The actual uniform-input message law is uniform on a subspace
with precisely the stated rank-dependent cardinality. -/
theorem characteristic_two_rank_sketch_distribution {F : Type*}
    [Field F] [Fintype F] [CharP F 2] {m : ℕ} (_hm : 1 ≤ m)
    (A B : Matrix (Fin m) (Fin m) F) :
    ∃ W : Submodule F (Vec F m × Vec F m),
      Nat.card W = Fintype.card F ^ (m + (A + B).rank) ∧
      ∀ w, (ProbDist.uniform.map (fun uv : Vec F m × Vec F m =>
        (A.mulVecLin uv.1 + uv.2, B.mulVecLin uv.1 + uv.2))).pmf w =
          if w ∈ W then 1 / (Nat.card W : ℝ) else 0 := by
  refine ⟨(rankSketch A B).range, ?_, ?_⟩
  · rw [Nat.card_congr (rankSketchImageEquiv A B), Nat.card_eq_fintype_card, Fintype.card_prod,
      Module.card_eq_pow_finrank (K := F) (V := (A + B).mulVecLin.range), pow_add]
    simp [Vec, Matrix.rank]
  · intro w
    have hfun : (fun uv : Vec F m × Vec F m => (A.mulVecLin uv.1 + uv.2, B.mulVecLin uv.1 + uv.2)) =
        fun uv => rankSketch A B uv + 0 := by
      funext ⟨u,v⟩
      rw [rankSketch_apply, add_zero]
    rw [hfun]
    change (affineLaw (rankSketch A B) 0).pmf w =
      if w ∈ (rankSketch A B).range then 1 / (Nat.card (rankSketch A B).range : ℝ) else 0
    rw [affineLaw_pmf, sub_zero]
    by_cases hw : w ∈ (rankSketch A B).range <;> simp only [hw, ite_true, ite_false, ← Nat.card_eq_fintype_card]

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
