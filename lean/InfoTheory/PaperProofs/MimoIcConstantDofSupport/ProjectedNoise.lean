import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinNoise
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- A real coordinate unit in complex vector space: the two entries are 1 and i. -/
noncomputable def complexCoordinateUnit {N : ℕ} (u : Fin N × Bool) : Fin N → ℂ :=
  Pi.single u.1 (if u.2 then Complex.I else 1)

/-- Extracting one receiver retains independent noise in all of its quadratures. -/
theorem tinNoiseLaw_receiver {K N : ℕ} (j : Fin K) :
    (tinNoiseLaw K N).map (fun z (u : Fin N × Bool) => z (j,u.1,u.2)) =
      Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 (1/2)) := by
  let f : Fin N × Bool → TinNoiseIndex K N := fun u => (j,u.1,u.2)
  have hinj : Function.Injective f := by
    intro u v h
    cases u with | mk a b => cases v with | mk c d => simp [f] at h ⊢; exact h
  unfold tinNoiseLaw
  rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj hinj,
    Measure.infinitePi_eq_pi]

/-- Scaling each real quadrature by square root two yields an independent
standard Gaussian family. -/
theorem tinNoiseLaw_receiver_standard {K N : ℕ} (j : Fin K) :
    (tinNoiseLaw K N).map (fun z (u : Fin N × Bool) => Real.sqrt 2 * z (j,u.1,u.2)) =
      Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 1) := by
  have hm : Measurable (fun z : TinNoiseIndex K N → ℝ => fun u : Fin N × Bool => z (j,u.1,u.2)) := by fun_prop
  have hs : Measurable (fun z : (Fin N × Bool) → ℝ => fun u => Real.sqrt 2 * z u) := by fun_prop
  rw [show (fun z : TinNoiseIndex K N → ℝ => fun u : Fin N × Bool =>
      Real.sqrt 2 * z (j,u.1,u.2)) = (fun z : (Fin N × Bool) → ℝ => fun u => Real.sqrt 2 * z u) ∘
        (fun z => fun u : Fin N × Bool => z (j,u.1,u.2)) from rfl,
    ← Measure.map_map hs hm, tinNoiseLaw_receiver]
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun z : ℝ => Real.sqrt 2 * z)).aemeasurable)]
  congr 1
  funext u
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Realification expands in the real coordinate units. -/
theorem complex_realification_sum {N : ℕ} (z : Fin N × Bool → ℝ) :
    (fun b => (z (b,false) : ℂ) + (z (b,true) : ℂ) * Complex.I) =
      ∑ u : Fin N × Bool, z u • complexCoordinateUnit u := by
  classical
  ext b
  simp [complexCoordinateUnit, Fintype.sum_prod_type, Fintype.sum_bool, Pi.single_apply,
    Finset.sum_ite_eq, mul_comm, add_comm]

/-- The coordinates of a real-linear projection are the corresponding matrix-vector product. -/
theorem projected_realification_apply {N n : ℕ}
    (T : (Fin N → ℂ) →ₗ[ℝ] (Fin n → ℝ)) (z : Fin N × Bool → ℝ) (i : Fin n) :
    T (fun b => (z (b,false) : ℂ) + (z (b,true) : ℂ) * Complex.I) i =
      ∑ u : Fin N × Bool, z u * T (complexCoordinateUnit u) i := by
  rw [complex_realification_sum, map_sum]
  simp [Finset.sum_apply, smul_eq_mul]

/-- The projected receiver law is the pushforward of independent standard
quadratures by the real-coordinate matrix of the projection. -/
theorem tinNoiseLaw_projection_reduction {K N n : ℕ} (j : Fin K)
    (T : (Fin N → ℂ) →ₗ[ℝ] (Fin n → ℝ)) :
    (tinNoiseLaw K N).map (fun z => Real.sqrt 2 • T
      (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)) =
    (Measure.pi (fun _ : Fin N × Bool => gaussianReal 0 1)).map
      (fun z i => ∑ u : Fin N × Bool, z u * T (complexCoordinateUnit u) i) := by
  let q : (TinNoiseIndex K N → ℝ) → (Fin N × Bool → ℝ) :=
    fun z u => Real.sqrt 2 * z (j,u.1,u.2)
  let F : (Fin N × Bool → ℝ) → (Fin n → ℝ) :=
    fun z i => ∑ u, z u * T (complexCoordinateUnit u) i
  have hq : Measurable q := by unfold q; fun_prop
  have hF : Measurable F := by unfold F; fun_prop
  have hfun : (fun z : TinNoiseIndex K N → ℝ => Real.sqrt 2 • T
      (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)) = F ∘ q := by
    funext z i
    change Real.sqrt 2 * T (fun b => (z (j,b,false) : ℂ) +
      (z (j,b,true) : ℂ)*Complex.I) i = ∑ u, (Real.sqrt 2 * z (j,u.1,u.2)) * T (complexCoordinateUnit u) i
    rw [projected_realification_apply T (fun u => z (j,u.1,u.2)) i, Finset.mul_sum]
    simp only [mul_assoc]
  rw [hfun, ← Measure.map_map hF hq, show (tinNoiseLaw K N).map q = _ from
    tinNoiseLaw_receiver_standard j]

/-- Orthonormal rows preserve the squared Euclidean norm of every transposed linear combination. -/
theorem orthonormal_rows_dual_sq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : ι → κ → ℝ) (h : ∀ i j, ∑ u, a i u * a j u = if i = j then 1 else 0)
    (v : ι → ℝ) :
    ∑ u, (∑ i, v i * a i u)^2 = ∑ i, (v i)^2 := by
  classical
  calc
    _ = ∑ u, ∑ i, ∑ j, v i * v j * (a i u * a j u) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, v i * v j * (∑ u, a i u * a j u) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, (v i)^2 := by
      simp_rw [h]
      simp [pow_two]

/-- Characteristic functional of a standard Gaussian under a real linear functional. -/
theorem standardGaussian_charFunDual (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1 : ℝ) : ℂ)^2 / 2) := by
  have hL : (L : ℝ → ℝ) = (fun x => L 1 * x) := by
    funext x
    have h := L.map_smul x (1 : ℝ)
    simpa [smul_eq_mul, mul_comm] using h
  rw [charFunDual_eq_charFun_map_one, hL, gaussianReal_map_const_mul, charFun_gaussianReal]
  simp
  ring

/-- A real matrix with orthonormal rows maps independent standard Gaussians
to independent standard Gaussians. -/
theorem standardGaussian_map_orthonormal_rows {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : ι → κ → ℝ)
    (h : ∀ i j, ∑ u, a i u * a j u = if i = j then 1 else 0) :
    (Measure.pi (fun _ : κ => gaussianReal 0 1)).map
      (fun z i => ∑ u, z u * a i u) = Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  let A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' (Matrix.of a)
  let L : (κ → ℝ) →L[ℝ] (ι → ℝ) := A.toContinuousLinearMap
  have hA (z : κ → ℝ) (i : ι) : L z i = ∑ u, z u * a i u := by
    simp [L, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hfun : (fun z i => ∑ u, z u * a i u) = L := by funext z i; exact (hA z i).symm
  rw [hfun]
  apply (charFunDual_eq_pi_iff).mp
  intro φ
  rw [charFunDual_map, charFunDual_pi]
  simp_rw [standardGaussian_charFunDual, ← Complex.exp_sum]
  congr 1
  have heval (u : κ) : (φ.comp L |>.comp (ContinuousLinearMap.single ℝ (fun _ : κ => ℝ) u)) 1 =
      ∑ i, ((φ.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) 1) * a i u := by
    change φ (L (Pi.single u 1)) = _
    rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι => ℝ) φ (L (Pi.single u 1))]
    apply Finset.sum_congr rfl
    intro i _
    simp [hA, Pi.single_apply, mul_comm]
    have hs : Pi.single i (a i u) = (a i u) • Pi.single i (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    rw [hs, map_smul]
    simp [smul_eq_mul]
  simp_rw [heval]
  have hh := orthonormal_rows_dual_sq a h
    (fun i => ((φ.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)) 1))
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hh
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul] at hc
  simp only [← Finset.sum_div, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, hc]

/-- Orthonormal real-coordinate rows whiten the projected complex receiver noise. -/
theorem tinNoiseLaw_map_orthonormal_rows {K N n : ℕ} (j : Fin K)
    (T : (Fin N → ℂ) →ₗ[ℝ] (Fin n → ℝ))
    (hT : ∀ i k, ∑ u : Fin N × Bool, T (complexCoordinateUnit u) i *
      T (complexCoordinateUnit u) k = if i = k then (1 : ℝ) else 0) :
    (tinNoiseLaw K N).map (fun z => Real.sqrt 2 • T
      (fun b => (z (j,b,false) : ℂ) + (z (j,b,true) : ℂ)*Complex.I)) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  rw [tinNoiseLaw_projection_reduction]
  exact standardGaussian_map_orthonormal_rows (fun i u => T (complexCoordinateUnit u) i) hT

open Lean in
run_cmd do
  for decl in #[``tinNoiseLaw_receiver, ``tinNoiseLaw_receiver_standard, ``complex_realification_sum,
      ``projected_realification_apply, ``tinNoiseLaw_projection_reduction,
      ``orthonormal_rows_dual_sq, ``standardGaussian_charFunDual, ``standardGaussian_map_orthonormal_rows,
      ``tinNoiseLaw_map_orthonormal_rows] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
