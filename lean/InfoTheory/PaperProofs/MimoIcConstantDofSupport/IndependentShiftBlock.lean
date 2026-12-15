import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftCanonical
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockPowerEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SmoothedBlockKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedTin

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Independent shift of an arbitrary finite block. -/
def blockIndependentShift {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (μ : Measure Γ) (ν : Measure (Fin n → Fin r → ℝ)) (b : Γ → Fin n → Fin r → ℝ) :=
  (μ.prod ν).map (fun z => (z.1,z.2+b z.1))

theorem blockIndependentShift_flatten {Γ : Type*} [MeasurableSpace Γ] {n r : ℕ}
    (μ : Measure Γ) (ν : Measure (Fin n → Fin r → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : Γ → Fin n → Fin r → ℝ) (hb : Measurable b) :
    (blockIndependentShift μ ν b).map (Prod.map id (blockUnflatten n r).symm) =
      conditionalTranslate (μ.prod (ν.map (blockUnflatten n r).symm))
        (fun γ => (blockUnflatten n r).symm (b γ)) := by
  let e := blockUnflatten n r
  have hf : Measurable (fun z : Γ × (Fin n → Fin r → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  have hb' : Measurable (fun γ => e.symm (b γ)) := e.symm.measurable.comp hb
  have hprod := Measure.map_prod_map μ ν measurable_id e.symm.measurable
  rw [Measure.map_id] at hprod
  unfold blockIndependentShift conditionalTranslate
  rw [Measure.map_map (measurable_id.prodMap e.symm.measurable) hf,
    hprod, Measure.map_map (by fun_prop) (measurable_id.prodMap e.symm.measurable)]
  congr 1

/-- Independent block shifts obey the entropy difference identity. The
hypotheses are expressed in flattened coordinates for the Gaussian reference. -/
theorem blockIndependentShift_information_entropy {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {n r : ℕ} (μ : Measure Γ) (ν : Measure (Fin n → Fin r → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : Γ → Fin n → Fin r → ℝ) (hb : Measurable b)
    (hν : ∀ i, Integrable (fun x => (x i)^2) (ν.map (blockUnflatten n r).symm))
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      ((blockIndependentShift μ ν b).map (Prod.map id (blockUnflatten n r).symm)))
    (hKν : klDiv (ν.map (blockUnflatten n r).symm) (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL
      ((blockIndependentShift μ ν b).map (Prod.map id (blockUnflatten n r).symm))
      (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤) :
    let T := blockIndependentShift μ ν b
    (jointMutualInformation T).toReal =
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))) T.snd -
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin r → ℝ)))) ν := by
  let e := blockUnflatten n r
  let T := blockIndependentShift μ ν b
  let V := ν.map e.symm
  let U := T.map (Prod.map id e.symm)
  have hf : Measurable (fun z : Γ × (Fin n → Fin r → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure U := (Measure.isProbabilityMeasure_map_iff
    (measurable_id.prodMap e.symm.measurable).aemeasurable).mpr inferInstance
  have hU : U = conditionalTranslate (μ.prod V) (fun γ => e.symm (b γ)) :=
    blockIndependentShift_flatten μ ν b hb
  have hi := independent_shift_information_canonical μ V (fun γ => e.symm (b γ))
    (e.symm.measurable.comp hb) hν (by rw [← hU]; exact hT) hKν (by rw [← hU]; exact hKT)
  rw [← hU] at hi
  have hm1 := jointMutualInformation_map_le T measurable_id e.symm.measurable
  have hm2 := jointMutualInformation_map_le U measurable_id e.measurable
  have hre : U.map (Prod.map id e) = T := by
    dsimp [U]
    rw [Measure.map_map (measurable_id.prodMap e.measurable) (measurable_id.prodMap e.symm.measurable)]
    have he : (Prod.map id e ∘ Prod.map id e.symm : Γ × (Fin n → Fin r → ℝ) → _) = id := by
      funext z
      cases z with | mk a x => simp [Prod.map]
    rw [he, Measure.map_id]
  rw [hre] at hm2
  have hmi : jointMutualInformation T = jointMutualInformation U := le_antisymm hm2 hm1
  have hsnd : U.snd.map e = T.snd := by
    have hs := congrArg Measure.snd hre
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap e.measurable)] at hs
    rw [Measure.snd, Measure.map_map e.measurable measurable_snd]
    exact hs
  have hv : V.map e = ν := by
    dsimp [V]; rw [Measure.map_map e.measurable e.symm.measurable]; simp
  have hc1 := canonicalDensityEntropy_map_equiv (volume : Measure (Fin (n*r) → ℝ)) U.snd e
  have hc2 := canonicalDensityEntropy_map_equiv (volume : Measure (Fin (n*r) → ℝ)) V e
  rw [blockUnflatten_volume,hsnd] at hc1
  rw [blockUnflatten_volume,hv] at hc2
  change (jointMutualInformation T).toReal = _
  rw [hmi, hc1, hc2]
  exact hi

open Lean in
run_cmd do
  for decl in #[``blockIndependentShift_flatten, ``blockIndependentShift_information_entropy] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
