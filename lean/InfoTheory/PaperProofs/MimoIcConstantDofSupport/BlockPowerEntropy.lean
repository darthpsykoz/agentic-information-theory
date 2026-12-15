import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockVolume
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockScaledEntropy

/-! Scaled-Gaussian power bounds in block coordinates. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped ENNReal NNReal ProbabilityTheory

/-- A density transforms by composing with the inverse coordinate map. -/
theorem map_density_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (η μ : Measure X) [SigmaFinite η] [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Measurable g)
    (hμ : μ = η.withDensity (fun x => ENNReal.ofReal (g x))) (e : X ≃ᵐ Y) :
    μ.map e = (η.map e).withDensity (fun y => ENNReal.ofReal (g (e.symm y))) := by
  have hac : μ ≪ η := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have hmap : μ.map e ≪ η.map e := e.measurableEmbedding.absolutelyContinuous_map hac
  haveI : IsProbabilityMeasure (μ.map e) := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  haveI : SigmaFinite (η.map e) := e.measurableEmbedding.sigmaFinite_map
  have he := e.measurableEmbedding.rnDeriv_map μ η
  have hd := Measure.rnDeriv_withDensity η (show Measurable (fun x => ENNReal.ofReal (g x)) from ENNReal.measurable_ofReal.comp hg)
  have hh : (fun x => (μ.map e).rnDeriv (η.map e) (e x)) =ᵐ[η] fun x => ENNReal.ofReal (g x) := by
    filter_upwards [he,hd] with x hx hy
    rw [hx,hμ,hy]
  have hh' : (μ.map e).rnDeriv (η.map e) =ᵐ[η.map e] fun y => ENNReal.ofReal (g (e.symm y)) := by
    rw [Filter.EventuallyEq, e.measurableEmbedding.ae_map_iff]
    filter_upwards [hh] with x hx
    simpa using hx
  calc
    _ = (η.map e).withDensity ((μ.map e).rnDeriv (η.map e)) := (Measure.withDensity_rnDeriv_eq _ _ hmap).symm
    _ = _ := withDensity_congr_ae hh'

/-- The scaled-Gaussian entropy bound for an n-letter real r-vector block. -/
theorem block_scaled_gaussian_entropy {n r : ℕ}
    (μ : Measure (Fin n → Fin r → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin n → Fin r → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (b : ℝ) (hb : 0 < b) (hgb : ∀ x, g x ≤ b)
    (hμ : μ = (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))).withDensity
      (fun x => ENNReal.ofReal (g x)))
    (P B : ℝ) (hP : 1 ≤ P) (hB : 0 ≤ B)
    (hmom : ∀ t i, Integrable (fun x => (x t i)^2) μ)
    (henergy : (∫ x, ∑ t : Fin n, ∑ i : Fin r, (x t i)^2 ∂μ) ≤ B * n * P) :
    canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))) μ ≤
      (n : ℝ) * (((r : ℝ)/2) * Real.log P + ((r : ℝ)/2) * Real.log (2*Real.pi) + B/2) := by
  let e := blockUnflatten n r
  let η := Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))
  let μf := μ.map e.symm
  let gf := g ∘ e
  haveI : IsProbabilityMeasure μf := (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have hv : η.map e.symm = (volume : Measure (Fin (n*r) → ℝ)) := by
    rw [show η = (volume : Measure (Fin (n*r) → ℝ)).map e from (blockUnflatten_volume n r).symm,
      Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hf : μf = volume.withDensity (fun x => ENNReal.ofReal (gf x)) := by
    have h := map_density_equiv η μ g hg hμ e.symm
    rw [hv] at h
    simpa [μf,gf] using h
  have hm (k : Fin (n*r)) : Integrable (fun x : Fin (n*r) → ℝ => (x k)^2) μf := by
    have hm0 : Measurable (fun x : Fin (n*r) → ℝ => (x k)^2) := by fun_prop
    apply (integrable_map_measure hm0.aestronglyMeasurable e.symm.measurable.aemeasurable).2
    let hp : Fin n × Fin r := (finProdFinEquiv (m := n) (n := r)).symm k
    have he : ∀ x : Fin n → Fin r → ℝ, e.symm x k = x hp.1 hp.2 := by
      intro x
      have ht := congrFun (congrFun (e.apply_symm_apply x) hp.1) hp.2
      have hk : finProdFinEquiv hp = k := Equiv.apply_symm_apply _ k
      simp only [e,blockUnflatten_apply,hk] at ht
      exact ht
    simpa [Function.comp_def,he] using hmom hp.1 hp.2
  have hsum (x : Fin n → Fin r → ℝ) :
      (∑ k, (e.symm x k)^2) = ∑ t, ∑ i, (x t i)^2 := by
    rw [← (finProdFinEquiv (m := n) (n := r)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro i _
    have ht := congrFun (congrFun (e.apply_symm_apply x) t) i
    simpa [e,blockUnflatten_apply] using congrArg (fun z : ℝ => z^2) ht
  have hEf : (∫ x, ∑ k, (x k)^2 ∂μf) ≤ (B * n) * P := by
    have hms : Measurable (fun x : Fin (n*r) → ℝ => ∑ k, (x k)^2) := by fun_prop
    rw [show μf = μ.map e.symm from rfl,
      integral_map e.symm.measurable.aemeasurable hms.aestronglyMeasurable]
    simpa only [hsum, mul_assoc] using henergy
  have hh := canonical_scaled_gaussian_entropy μf gf (hg.comp e.measurable) (fun x => hg0 (e x))
    b hb (fun x => hgb (e x)) hf P (B*n) hP (by positivity) hm hEf
  have hc := canonicalDensityEntropy_map_equiv (volume : Measure (Fin (n*r) → ℝ)) μf e
  rw [blockUnflatten_volume, show μf = μ.map e.symm from rfl,
    Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id] at hc
  change canonicalDensityEntropy η μ = canonicalDensityEntropy volume μf at hc
  rw [← hc] at hh
  exact hh.trans_eq (by push_cast; ring)

open Lean in
run_cmd do
  for decl in #[``map_density_equiv, ``block_scaled_gaussian_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
