import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.SecondMoment
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.LinearSketch
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The exact coupled-versus-decoupled ratio of simultaneous affine messages. -/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open Finset
open scoped BigOperators

/-- The coupled message law, using the same uniform input in both maps. -/
noncomputable def coupledLinear {F M N L : Type*} [Field F]
    [AddCommGroup M] [Module F M] [Fintype M]
    [AddCommGroup N] [Module F N] [Fintype N] [AddCommGroup L] [Module F L] [Fintype L]
    (f : M →ₗ[F] N) (g : M →ₗ[F] L) (a : N) (b : L) : ProbDist (N × L) :=
  affineLaw (f.prod g) (a, b)

/-- The decoupled message law, using independent uniform inputs. -/
noncomputable def decoupledLinear {F M N L : Type*} [Field F]
    [AddCommGroup M] [Module F M] [Fintype M]
    [AddCommGroup N] [Module F N] [Fintype N] [AddCommGroup L] [Module F L] [Fintype L]
    (f : M →ₗ[F] N) (g : M →ₗ[F] L) (a : N) (b : L) : ProbDist (N × L) :=
  (affineLaw f a).prod (affineLaw g b)

open Classical in
theorem affine_ratio_card {F M N L : Type*} [Field F] [Fintype F]
    [AddCommGroup M] [Module F M] [Fintype M] [FiniteDimensional F M]
    [AddCommGroup N] [Module F N] [Fintype N] [AddCommGroup L] [Module F L] [Fintype L]
    (f : M →ₗ[F] N) (g : M →ₗ[F] L) (a : N) (b : L) :
    secondMoment (coupledLinear f g a b) (decoupledLinear f g a b) =
      (Nat.card f.range : ℝ) * (Nat.card g.range : ℝ) /
        (Nat.card (f.prod g).range : ℝ) := by
  let P := coupledLinear f g a b
  let Q := decoupledLinear f g a b
  let A := (Nat.card f.range : ℝ)
  let B := (Nat.card g.range : ℝ)
  let C := (Nat.card (f.prod g).range : ℝ)
  have ha : A ≠ 0 := by dsimp [A]; rw [Nat.card_eq_fintype_card]; positivity
  have hb : B ≠ 0 := by dsimp [B]; rw [Nat.card_eq_fintype_card]; positivity
  have hc : C ≠ 0 := by dsimp [C]; rw [Nat.card_eq_fintype_card]; positivity
  change ∑ t, (P.pmf t) ^ 2 / Q.pmf t = A * B / C
  calc
    _ = ∑ t, P.pmf t * (A * B / C) := by
      apply Finset.sum_congr rfl
      rintro ⟨u,v⟩ _
      by_cases h : ((u,v) : N × L) - (a,b) ∈ (f.prod g).range
      · have hp : P.pmf (u,v) = 1 / C := by
          dsimp only [P, coupledLinear, C]
          rw [affineLaw_pmf, ite_eq_left h]
          simp only [← Nat.card_eq_fintype_card]
        obtain ⟨z, hz⟩ := LinearMap.mem_range.mp h
        have h₁ : u - a ∈ f.range := ⟨z, congrArg Prod.fst hz⟩
        have h₂ : v - b ∈ g.range := ⟨z, congrArg Prod.snd hz⟩
        have hq : Q.pmf (u,v) = (1 / A) * (1 / B) := by
          change (affineLaw f a).pmf u * (affineLaw g b).pmf v = _
          rw [affineLaw_pmf, affineLaw_pmf, ite_eq_left h₁, ite_eq_left h₂]
          simp only [A, B, ← Nat.card_eq_fintype_card]
        rw [hp, hq]
        field_simp
      · have hp : P.pmf (u,v) = 0 := by
          dsimp only [P, coupledLinear]
          rw [affineLaw_pmf, ite_eq_right h]
        simp [hp]
    _ = _ := by rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- Row space of a matrix as the span of its row vectors. -/
def rowSpace {F X Y : Type*} [Field F] (A : Matrix X Y F) : Submodule F (Y → F) :=
  Submodule.span F (Set.range A.row)

private theorem finrank_joint_range {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y] [Fintype Z]
    (A : Matrix X Z F) (B : Matrix Y Z F) :
    Module.finrank F (A.mulVecLin.prod B.mulVecLin).range =
      Module.finrank F ↥(rowSpace A ⊔ rowSpace B) := by
  let e := LinearEquiv.sumArrowLequivProdArrow X Y F F
  have he : A.mulVecLin.prod B.mulVecLin = e.toLinearMap.comp (Matrix.fromRows A B).mulVecLin := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · funext x
      simp [e, LinearEquiv.sumArrowLequivProdArrow_apply_fst]
    · funext y
      simp [e, LinearEquiv.sumArrowLequivProdArrow_apply_snd]
  have hr : Set.range (Matrix.fromRows A B).row = Set.range A.row ∪ Set.range B.row := by
    change Set.range (Sum.elim A.row B.row) = _
    exact Set.Sum.elim_range A.row B.row
  rw [he, LinearMap.range_comp, e.finrank_map_eq]
  change (Matrix.fromRows A B).rank = Module.finrank F ↥(rowSpace A ⊔ rowSpace B)
  rw [Matrix.rank_eq_finrank_span_row, hr, Submodule.span_union]
  rfl

/-- The exact finite identity in Corollary 1, including affine offsets. -/
theorem binary_linear_overlap_ratio {n c₁ c₂ : ℕ}
    (A : Matrix (Fin c₁) (Fin n) (ZMod 2)) (B : Matrix (Fin c₂) (Fin n) (ZMod 2))
    (a : Fin c₁ → ZMod 2) (b : Fin c₂ → ZMod 2) :
    secondMoment (coupledLinear A.mulVecLin B.mulVecLin a b)
        (decoupledLinear A.mulVecLin B.mulVecLin a b) =
      (2 : ℝ) ^ Module.finrank (ZMod 2) ↥(rowSpace A ⊓ rowSpace B) := by
  classical
  have hcard (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
      Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [affine_ratio_card, hcard ↥A.mulVecLin.range, hcard ↥B.mulVecLin.range,
    hcard ↥(A.mulVecLin.prod B.mulVecLin).range]
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  have hA : Module.finrank (ZMod 2) A.mulVecLin.range =
      Module.finrank (ZMod 2) (rowSpace A) := Matrix.rank_eq_finrank_span_row A
  have hB : Module.finrank (ZMod 2) B.mulVecLin.range =
      Module.finrank (ZMod 2) (rowSpace B) := Matrix.rank_eq_finrank_span_row B
  rw [hA, hB, finrank_joint_range, ← Submodule.finrank_sup_add_finrank_inf_eq (rowSpace A) (rowSpace B),
    pow_add]
  field_simp

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
