import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockPowerEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockAjnCosts

/-! Energy transfer through independent Gaussian block smoothing. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped ENNReal NNReal ProbabilityTheory

/-- Each coordinate of a centered Gaussian block has second moment v. -/
theorem vectorGaussian_coordinate_sq_integral {r : ℕ} (v : ℝ≥0) (i : Fin r) :
    (∫ z, (z i)^2 ∂vectorGaussian (0 : Fin r → ℝ) v) = v := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [ProbabilityTheory.variance_eq_integral (X := fun z : ℝ => z) measurable_id.aemeasurable, integral_id_gaussianReal] at hv
  simp only [sub_zero] at hv
  have hm : (vectorGaussian (0 : Fin r → ℝ) v).map (fun z => z i) = gaussianReal 0 v := by
    unfold vectorGaussian
    rw [Measure.pi_map_eval]
    simp
  have hh := integral_map (μ := vectorGaussian (0 : Fin r → ℝ) v) (f := fun x : ℝ => x^2)
    (show AEMeasurable (fun z : Fin r → ℝ => z i) _ from (measurable_pi_apply i).aemeasurable)
    ((by fun_prop : Measurable (fun x : ℝ => x^2)).aestronglyMeasurable)
  rw [hm] at hh
  exact hh.symm.trans hv

/-- A smoothed block with clean total energy at most nP has total energy
at most n(2P+2rv). -/
theorem smoothedBlock_energy_le {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (R : Measure (Γ × (Fin n → Fin r → ℝ))) [IsProbabilityMeasure R]
    (v : ℝ≥0) (P : ℝ)
    (hmom : ∀ t i, Integrable (fun z => (z.2 t i)^2) R)
    (henergy : (∫ z, ∑ t : Fin n, ∑ i : Fin r, (z.2 t i)^2 ∂R) ≤ (n : ℝ)*P) :
    (∫ z, ∑ t : Fin n, ∑ i : Fin r, (z.2 t i)^2 ∂smoothedBlockJoint R v) ≤
      (n : ℝ) * (2*P + 2*r*(v : ℝ)) := by
  let G := Measure.pi (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) v)
  let f : ((Γ × (Fin n → Fin r → ℝ)) × (Fin n → Fin r → ℝ)) → Γ × (Fin n → Fin r → ℝ) :=
    fun z => (z.1.1,z.1.2+z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hX (t : Fin n) (i : Fin r) : Integrable (fun z => (z.1.2 t i)^2) (R.prod G) := (hmom t i).comp_fst G
  have hG (t : Fin n) (i : Fin r) : Integrable (fun z : Fin n → Fin r → ℝ => (z t i)^2) G :=
    (measurePreserving_eval (fun _ : Fin n => vectorGaussian (0 : Fin r → ℝ) v) t).integrable_comp_of_integrable
      (varianceGaussian_coordinate_sq_integrable v i)
  have hZ (t : Fin n) (i : Fin r) : Integrable (fun z => (z.2 t i)^2) (R.prod G) := (hG t i).comp_snd R
  have hs (t : Fin n) (i : Fin r) : Integrable (fun z => (z.1.2 t i + z.2 t i)^2) (R.prod G) := by
    apply (((hX t i).const_mul 2).add ((hZ t i).const_mul 2)).mono' (by fun_prop)
    filter_upwards [] with z
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (z.1.2 t i - z.2 t i)]
  have hzi (t : Fin n) (i : Fin r) : (∫ z, (z.2 t i)^2 ∂(R.prod G)) = v := by
    have ht : G.map (fun z => z t) = vectorGaussian (0 : Fin r → ℝ) v := by
      unfold G
      rw [Measure.pi_map_eval]
      simp
    have he := integral_map (μ := G) (f := fun x : Fin r → ℝ => (x i)^2)
      (show AEMeasurable (fun z : Fin n → Fin r → ℝ => z t) _ from (measurable_pi_apply t).aemeasurable)
      ((by fun_prop : Measurable (fun x : Fin r → ℝ => (x i)^2)).aestronglyMeasurable)
    rw [ht, vectorGaussian_coordinate_sq_integral] at he
    have hsnd := integral_fun_snd (μ := R) (ν := G) (fun x : Fin n → Fin r → ℝ => (x t i)^2)
    simp only [probReal_univ, one_smul] at hsnd
    exact hsnd.trans he.symm
  have hxi (t : Fin n) (i : Fin r) : (∫ z, (z.1.2 t i)^2 ∂(R.prod G)) = ∫ z, (z.2 t i)^2 ∂R := by
    have hh := integral_fun_fst (μ := R) (ν := G) (fun z : Γ × (Fin n → Fin r → ℝ) => (z.2 t i)^2)
    simpa only [probReal_univ, one_smul] using hh
  have hpoint (t : Fin n) (i : Fin r) : (∫ z, (z.1.2 t i + z.2 t i)^2 ∂(R.prod G)) ≤
      2*(∫ z, (z.2 t i)^2 ∂R) + 2*(v : ℝ) := by
    have hh := integral_mono (hs t i) (((hX t i).const_mul 2).add ((hZ t i).const_mul 2))
      (fun z => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (z.1.2 t i - z.2 t i)])
    simp only [Pi.add_apply] at hh
    rw [integral_add ((hX t i).const_mul 2) ((hZ t i).const_mul 2),
      integral_const_mul, integral_const_mul, hxi, hzi] at hh
    exact hh
  have hsum : Measurable (fun z : Γ × (Fin n → Fin r → ℝ) => ∑ t : Fin n, ∑ i : Fin r, (z.2 t i)^2) := by fun_prop
  unfold smoothedBlockJoint
  rw [integral_map hf.aemeasurable hsum.aestronglyMeasurable]
  change (∫ z, ∑ t : Fin n, ∑ i : Fin r, (z.1.2 t i + z.2 t i)^2 ∂(R.prod G)) ≤ _
  rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun i _ => hs t i))]
  simp_rw [integral_finsetSum _ (fun i _ => hs _ i)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint t i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hh
  have he : (∫ z, ∑ t : Fin n, ∑ i : Fin r, (z.2 t i)^2 ∂R) =
      ∑ t, ∑ i, ∫ z, (z.2 t i)^2 ∂R := by
    rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun i _ => hmom t i))]
    simp_rw [integral_finsetSum _ (fun i _ => hmom _ i)]
  rw [he] at henergy
  nlinarith

open Lean in
run_cmd do
  for decl in #[``vectorGaussian_coordinate_sq_integral, ``smoothedBlock_energy_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
