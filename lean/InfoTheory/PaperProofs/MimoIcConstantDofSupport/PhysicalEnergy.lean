import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerPhysicalInput

/-! Physical-to-real-frame energy bounds. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped ENNReal NNReal BigOperators

/-- A real quadrature of frame analysis is bounded by the frame-row energy
and physical antenna energy. -/
theorem realFrame_coordinate_sq_le {d M : ℕ} (Φ : Fin d → Fin M → ℂ)
    (x : Fin M → ℂ) (k : Fin d) (q : Fin 2) :
    (realFrame Φ x (finProdFinEquiv (k,q)))^2 ≤
      (∑ b, ‖Φ k b‖^2) * (∑ b, ‖x b‖^2) := by
  let z := ∑ b, star (Φ k b) * x b
  have hz : ‖z‖^2 ≤ (∑ b, ‖Φ k b‖^2) * (∑ b, ‖x b‖^2) := by
    have hh := norm_sum_le Finset.univ (fun b : Fin M => star (Φ k b) * x b)
    simp only [norm_mul, norm_star] at hh
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hq : |realFrame Φ x (finProdFinEquiv (k,q))| ≤ ‖z‖ := by
    change |projectionRealVector (fun k => ∑ b, star (Φ k b) * x b) (finProdFinEquiv (k,q))| ≤ ‖z‖
    simp only [projectionRealVector, Equiv.symm_apply_apply]
    split_ifs
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  have hh := pow_le_pow_left₀ (abs_nonneg _) hq 2
  simpa only [sq_abs] using hh.trans hz

/-- Total quadrature energy is bounded by twice the total frame-row energy
times the physical antenna energy. -/
theorem realFrame_energy_le {d M : ℕ} (Φ : Fin d → Fin M → ℂ) (x : Fin M → ℂ) :
    (∑ a, (realFrame Φ x a)^2) ≤
      2 * (∑ k, ∑ b, ‖Φ k b‖^2) * (∑ b, ‖x b‖^2) := by
  rw [← (finProdFinEquiv (m := d) (n := 2)).sum_comp, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ k : Fin d, ∑ q : Fin 2,
        ((∑ b, ‖Φ k b‖^2) * (∑ b, ‖x b‖^2)) :=
      Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun q _ => realFrame_coordinate_sq_le Φ x k q))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring

/-- A complex linear channel has a finite quadratic energy gain, explicitly
controlled by the squared norms of its coordinate columns. -/
theorem complexLinearMap_energy_le {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    (A : (I → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (x : I → ℂ) :
    (∑ b, ‖A x b‖^2) ≤
      (∑ b, ∑ i, ‖A (Pi.single i 1) b‖^2) * (∑ i, ‖x i‖^2) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : I → ℂ) := by
    ext i
    simp [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have hrow (b : Fin N) : ‖A x b‖^2 ≤
      (∑ i, ‖A (Pi.single i 1) b‖^2) * (∑ i, ‖x i‖^2) := by
    have he : A x b = ∑ i, A (Pi.single i 1) b * x i := by
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [he]
    have hh := norm_sum_le Finset.univ (fun i : I => A (Pi.single i 1) b * x i)
    simp only [norm_mul] at hh
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  calc
    _ ≤ ∑ b : Fin N, (∑ i, ‖A (Pi.single i 1) b‖^2) * (∑ i, ‖x i‖^2) :=
      Finset.sum_le_sum (fun b _ => hrow b)
    _ = _ := by rw [Finset.sum_mul]

/-- Average block energy propagates through any fixed complex linear channel,
with a gain independent of block length and the input distribution. -/
theorem complexLinearMap_block_energy_le {I : Type*} [Fintype I] [DecidableEq I] {N n : ℕ}
    (A : (I → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (μ : Measure (Fin n → I → ℂ))
    (P : ℝ)
    (hmom : ∀ t i, Integrable (fun x => ‖x t i‖^2) μ)
    (henergy : (∫ x, ∑ t : Fin n, ∑ i : I, ‖x t i‖^2 ∂μ) ≤ (n : ℝ)*P) :
    (∫ x, ∑ t : Fin n, ∑ b : Fin N, ‖A (x t) b‖^2 ∂μ) ≤
      (∑ b, ∑ i, ‖A (Pi.single i 1) b‖^2) * ((n : ℝ)*P) := by
  let C : ℝ := ∑ b, ∑ i, ‖A (Pi.single i 1) b‖^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hv (t : Fin n) : MemLp (fun x : Fin n → I → ℂ => x t) 2 μ := by
    apply memLp_pi_iff.mpr
    intro i
    apply (memLp_two_iff_integrable_sq_norm ?_).mpr (hmom t i)
    have hm : Measurable (fun x : Fin n → I → ℂ => x t i) := by fun_prop
    exact hm.aestronglyMeasurable
  have ho (t : Fin n) (b : Fin N) : Integrable (fun x => ‖A (x t) b‖^2) μ := by
    have hh := (memLp_pi_iff.mp ((hv t).continuousLinearMap_comp A.toContinuousLinearMap)) b
    exact (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have hl : Integrable (fun x => ∑ t : Fin n, ∑ b : Fin N, ‖A (x t) b‖^2) μ :=
    integrable_finsetSum _ (fun t _ => integrable_finsetSum _ (fun b _ => ho t b))
  have hr0 : Integrable (fun x => ∑ t : Fin n, ∑ i : I, ‖x t i‖^2) μ :=
    integrable_finsetSum _ (fun t _ => integrable_finsetSum _ (fun i _ => hmom t i))
  have hr : Integrable (fun x => C * (∑ t : Fin n, ∑ i : I, ‖x t i‖^2)) μ := hr0.const_mul C
  have hp (x : Fin n → I → ℂ) : (∑ t : Fin n, ∑ b : Fin N, ‖A (x t) b‖^2) ≤
      C * (∑ t : Fin n, ∑ i : I, ‖x t i‖^2) := by
    calc
      _ ≤ ∑ t : Fin n, C * (∑ i : I, ‖x t i‖^2) :=
        Finset.sum_le_sum (fun t _ => complexLinearMap_energy_le A (x t))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h := integral_mono hl hr hp
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left henergy hC)

open Lean in
run_cmd do
  for decl in #[``realFrame_coordinate_sq_le, ``realFrame_energy_le, ``complexLinearMap_energy_le, ``complexLinearMap_block_energy_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
