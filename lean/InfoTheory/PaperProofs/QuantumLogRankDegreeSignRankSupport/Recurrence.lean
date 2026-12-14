import InfoTheory.PaperProofs.QuantumLogRankDegreeSignRankSupport.BinaryDegree
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! The normalized projection error and its product-translate recurrence. -/

open Finset
open scoped RealInnerProductSpace

namespace InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank

abbrev Rows (G : Type*) := EuclideanSpace ℝ G

noncomputable def uniformMean {G : Type*} [Fintype G] (f : G → ℝ) : ℝ :=
  (∑ z, f z) / Fintype.card G

/-- Squared uniform L² distance. Scaling the Euclidean inner product by the
uniform weight leaves orthogonal projections unchanged. -/
noncomputable def projectionError {G : Type*} [Fintype G]
    (W : Submodule ℝ (Rows G)) (s : Rows G) : ℝ :=
  ‖s - W.starProjection s‖^2 / Fintype.card G

noncomputable def rowOne {G : Type*} : Rows G := WithLp.toLp 2 (fun _ => 1)

noncomputable def shiftedProduct {G : Type*} [Add G]
    (a b : Rows G) (t : G) : Rows G :=
  WithLp.toLp 2 (fun z => a z * b (z+t))

noncomputable def shiftedSpan {G : Type*} [Add G]
    (W : Submodule ℝ (Rows G)) (t : G) : Submodule ℝ (Rows G) :=
  Submodule.span ℝ (Set.range fun v : W × W => shiftedProduct v.1 v.2 t)

theorem shiftedSpan_one {G : Type*} [Add G] (W : Submodule ℝ (Rows G))
    (h : rowOne ∈ W) (t : G) : rowOne ∈ shiftedSpan W t := by
  apply Submodule.subset_span
  refine ⟨(⟨rowOne,h⟩,⟨rowOne,h⟩), ?_⟩
  ext z
  simp [shiftedProduct,rowOne]

theorem shiftedSpan_finrank {G : Type*} [Fintype G] [Add G]
    (W : Submodule ℝ (Rows G)) (t : G) :
    Module.finrank ℝ (shiftedSpan W t) ≤ (Module.finrank ℝ W)^2 := by
  classical
  let B := Module.finBasis ℝ W
  let M (ij : Fin (Module.finrank ℝ W) × Fin (Module.finrank ℝ W)) : Rows G :=
    shiftedProduct (B ij.1) (B ij.2) t
  have hspan : shiftedSpan W t ≤ Submodule.span ℝ (Set.range M) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v⟩,rfl⟩
    have hcoord (w : W) (z : G) :
        ∑ i, B.repr w i * (B i : Rows G) z = (w : Rows G) z := by
      let L : W →ₗ[ℝ] ℝ := (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : G => ℝ) z).comp W.subtype
      have h := congrArg L (B.sum_repr w)
      rw [map_sum] at h
      simp only [map_smul, smul_eq_mul] at h
      exact h
    have he : shiftedProduct (u : Rows G) (v : Rows G) t =
        ∑ i, ∑ j, (B.repr u i * B.repr v j) • M (i,j) := by
      ext z
      change (u : Rows G) z * (v : Rows G) (z+t) = _
      rw [← hcoord u z, ← hcoord v (z+t), sum_mul]
      let L : Rows G →ₗ[ℝ] ℝ := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : G => ℝ) z
      change _ = L (∑ i, ∑ j, (B.repr u i * B.repr v j) • M (i,j))
      simp only [map_sum, map_smul, smul_eq_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      change _ = (B.repr u i * B.repr v j) * ((B i : Rows G) z * (B j : Rows G) (z+t))
      ring
    change shiftedProduct (u : Rows G) (v : Rows G) t ∈ _
    rw [he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (i,j)))
  refine (Submodule.finrank_mono hspan).trans ?_
  change Set.finrank ℝ (Set.range M) ≤ _
  simpa [pow_two] using (finrank_range_le_card (R := ℝ) M)

theorem projectionError_le_of_mem {G : Type*} [Fintype G]
    (W : Submodule ℝ (Rows G)) (s v : Rows G) (hv : v ∈ W) :
    projectionError W s ≤ uniformMean (fun z => (s z - v z)^2) := by
  have hnorm : ‖s - W.starProjection s‖ ≤ ‖s-v‖ := by
    rw [← dist_eq_norm, W.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem hv
  unfold projectionError uniformMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ‖s-W.starProjection s‖^2 ≤ ∑ z, ((s-v) z)^2
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private theorem mean_mul_shift {G : Type*} [Fintype G] [AddCommGroup G] (f g : G → ℝ) :
    uniformMean (fun t : G => uniformMean (fun z : G => f z * g (z+t))) =
      uniformMean f * uniformMean g := by
  have hs (z : G) : (∑ t : G, g (z+t)) = ∑ t, g t := Equiv.sum_comp (Equiv.addLeft z) g
  unfold uniformMean
  simp_rw [← sum_div]
  rw [sum_comm]
  simp_rw [← mul_sum, hs, ← sum_mul, div_div, div_mul_div_comm]

private theorem mean_sign_sq {G : Type*} [Fintype G] [Nonempty G]
    (s : Rows G) (hs : ∀ z, s z ^ 2 = 1) :
    uniformMean (fun z => s z ^ 2) = 1 := by
  simp_rw [hs]
  simp [uniformMean, Fintype.card_ne_zero]

/-- Exact pointwise zero-error preservation under every shift. -/
theorem shifted_projectionError_zero {G : Type*} [Fintype G] [AddCommGroup G]
    (s : Rows G) (W : Submodule ℝ (Rows G)) (he : projectionError W s = 0) (t : G) :
    projectionError (shiftedSpan W t) (shiftedProduct s s t) = 0 := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hz : ‖s-W.starProjection s‖ = 0 := by
    unfold projectionError at he
    rcases div_eq_zero_iff.mp he with h | h
    · exact sq_eq_zero_iff.mp h
    · exact (hn.ne' h).elim
  have hs : s ∈ W := by
    have hh := sub_eq_zero.mp (norm_eq_zero.mp hz)
    exact hh.symm ▸ W.starProjection_apply_mem s
  have hm : shiftedProduct s s t ∈ shiftedSpan W t :=
    Submodule.subset_span ⟨(⟨s,hs⟩,⟨s,hs⟩),rfl⟩
  simp [projectionError, Submodule.starProjection_eq_self_iff.mpr hm]

/-- The derivative-projection recurrence, with no pointwise restriction on the projection. -/
theorem shifted_projectionError_mean {G : Type*} [Fintype G] [AddCommGroup G]
    (s : Rows G) (hs : ∀ z, s z ^ 2 = 1) (W : Submodule ℝ (Rows G)) :
    let e := projectionError W s
    uniformMean (fun t : G => projectionError (shiftedSpan W t) (shiftedProduct s s t)) ≤
      1 - (1-e)^2 ∧ 1 - (1-e)^2 ≤ 2*e := by
  let p := W.starProjection s
  let e := projectionError W s
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpn : p ∈ W := W.starProjection_apply_mem s
  have hp : uniformMean (fun z => p z ^ 2) = 1-e := by
    have h := W.norm_sq_eq_add_norm_sq_starProjection s
    rw [Submodule.starProjection_orthogonal'] at h
    change ‖s‖^2 = ‖p‖^2 + ‖s-p‖^2 at h
    have h' := congrArg (fun q : ℝ => q / (Fintype.card G : ℝ)) h
    rw [add_div] at h'
    rw [EuclideanSpace.real_norm_sq_eq p, EuclideanSpace.real_norm_sq_eq s] at h'
    change uniformMean (fun z => s z ^ 2) = uniformMean (fun z => p z ^ 2) + e at h'
    rw [mean_sign_sq s hs] at h'
    linarith
  have hsp : uniformMean (fun z => s z * p z) = 1-e := by
    have h := W.starProjection_inner_eq_zero s p hpn
    rw [inner_sub_left] at h
    have heq : (∑ z, s z * p z) = ∑ z, p z ^ 2 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm, pow_two, sub_eq_zero] using h
    unfold uniformMean at hp ⊢
    rwa [heq]
  constructor
  · calc
      _ ≤ uniformMean (fun t : G => uniformMean
          (fun z : G => (s z * s (z+t) - p z * p (z+t))^2)) := by
        apply div_le_div_of_nonneg_right _ hn.le
        apply sum_le_sum
        intro t _
        exact projectionError_le_of_mem (shiftedSpan W t) (shiftedProduct s s t) (shiftedProduct p p t)
          (Submodule.subset_span ⟨(⟨p,hpn⟩,⟨p,hpn⟩),rfl⟩)
      _ = _ := by
        have hmean (f g h : G → ℝ) :
            uniformMean (fun z => f z - 2*g z + h z) = uniformMean f - 2*uniformMean g + uniformMean h := by
          simp only [uniformMean, sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div, mul_div_assoc]
        have hpoly (t z : G) :
            (s z * s (z+t) - p z * p (z+t))^2 =
              s z ^ 2 * s (z+t) ^ 2 - 2 * ((s z*p z)*(s (z+t)*p (z+t))) +
                p z ^ 2 * p (z+t) ^ 2 := by ring
        have hsplit : uniformMean (fun t : G => uniformMean
            (fun z : G => (s z * s (z+t) - p z * p (z+t))^2)) =
            uniformMean (fun t : G => uniformMean (fun z => s z^2 * s (z+t)^2) -
              2*uniformMean (fun z => (s z*p z)*(s (z+t)*p (z+t))) +
              uniformMean (fun z => p z^2 * p (z+t)^2)) := by
          congr 1
          funext t
          simp only [hpoly]
          exact hmean _ _ _
        rw [hsplit, hmean,
          mean_mul_shift (fun z => s z^2) (fun z => s z^2),
          mean_mul_shift (fun z => s z*p z) (fun z => s z*p z),
          mean_mul_shift (fun z => p z^2) (fun z => p z^2),
          mean_sign_sq s hs, hp, hsp]
        ring
  · nlinarith [sq_nonneg e]

/-- Lemma 2 on binary-cube rows, with degree represented by square-free
monomials and projection error normalized by the cube size. -/
theorem derivativeProjectionRecurrence {n d : ℕ} (g : Word n → ZMod 2)
    (hg : g ∈ booleanDegreeSpace n d) (W : Submodule ℝ (Rows (Word n))) (hW : rowOne ∈ W) :
    let s : Rows (Word n) := WithLp.toLp 2 (fun z => binarySign (g z))
    let e := projectionError W s
    (∀ t : Word n, rowOne ∈ shiftedSpan W t ∧
      Module.finrank ℝ (shiftedSpan W t) ≤ (Module.finrank ℝ W)^2 ∧
      booleanDerivative t g ∈ booleanDegreeSpace n (d-1) ∧
      shiftedProduct s s t = WithLp.toLp 2 (fun z => binarySign (booleanDerivative t g z))) ∧
    (d = 0 → ∀ t : Word n, booleanDerivative t g = 0) ∧
    (e = 0 → ∀ t : Word n, projectionError (shiftedSpan W t) (shiftedProduct s s t) = 0) ∧
    uniformMean (fun t : Word n => projectionError (shiftedSpan W t) (shiftedProduct s s t)) ≤
      1 - (1-e)^2 ∧ 1 - (1-e)^2 ≤ 2*e := by
  dsimp only
  refine ⟨?_, ?_, fun he t => shifted_projectionError_zero _ W he t,
    shifted_projectionError_mean _ (fun z => binarySign_sq (g z)) W⟩
  · intro t
    refine ⟨shiftedSpan_one W hW t, shiftedSpan_finrank W t, booleanDerivative_maps_degree t hg, ?_⟩
    ext z
    exact (booleanDerivative_sign g t z).symm
  · rintro rfl t
    exact booleanDerivative_degree_zero t hg

end InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank
