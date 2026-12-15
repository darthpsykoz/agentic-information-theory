import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AdditiveObservation
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ExactDimension

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- An information-dimension gap yields a strict logarithmic mutual-information rate. -/
theorem projectionRate_of_dimensions {X : Type*} [MeasurableSpace X] {n : ℕ}
    (g : X → Fin n → ℝ) (hg : Measurable g)
    (μ : Measure X) (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B C : ℝ) (hJ : ∀ᵐ j ∂ν, ∀ i, |j i| ≤ B)
    (hV : ∀ᵐ t ∂μ.prod ν, ∀ i, |(g t.1 + t.2) i| ≤ C)
    (β γ c d : ℝ) (hcompact : IsCompact ν.support) (hdim : IsExactDimensional ν β)
    (hγ : γ ≤ liminf (fun s : ℝ => floorQuantizedEntropy s
      ((μ.prod ν).map (fun t => g t.1 + t.2)) / Real.log s) atTop)
    (hc : 0 < c) (hd : 0 ≤ d) (hgap : 2*d < γ - β) :
    ∀ᶠ P : ℝ in atTop, ENNReal.ofReal (d * Real.log P) <
      jointMutualInformation (additiveObservation (Real.sqrt (2*P/c)) g μ ν) := by
  let σ := (μ.prod ν).map (fun t => g t.1 + t.2)
  have hf : Measurable (fun t : X × (Fin n → ℝ) => g t.1 + t.2) := by fun_prop
  haveI : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let η := (γ - β - 2*d)/4
  have hη : 0 < η := by dsimp [η]; linarith
  have hlow : γ - η < γ := by linarith
  have hhigh : β < β + η := by linarith
  have hδ : 0 < (γ - η) - (β + η) - 2*d := by dsimp [η]; linarith
  have hbounded : atTop.IsBoundedUnder (· ≥ ·)
      (fun s : ℝ => floorQuantizedEntropy s σ / Real.log s) := by
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact div_nonneg (floorQuantizedEntropy_nonneg σ s) (Real.log_nonneg hs)
  have hlo : ∀ᶠ s : ℝ in atTop, γ - η < floorQuantizedEntropy s σ / Real.log s :=
    eventually_lt_of_lt_liminf (hlow.trans_le hγ) hbounded
  have hhi : ∀ᶠ s : ℝ in atTop, floorQuantizedEntropy s ν / Real.log s < β + η :=
    (floorQuantizedEntropy_tendsto_exactDimension ν hcompact hdim).eventually (gt_mem_nhds hhigh)
  have hscale : Tendsto (fun P : ℝ => Real.sqrt (2*P/c)) atTop atTop := by
    have h : Tendsto (fun P : ℝ => (2/c)*P) atTop atTop :=
      (tendsto_id.const_mul_atTop (show 0 < 2/c by positivity))
    convert Real.tendsto_sqrt_atTop.comp h using 1 <;> ext P <;> congr 1 <;> ring
  let δ := (γ - η) - (β + η) - 2*d
  let C₀ := 2 * gaussianQuantizationConstant n
  have hlogscale : Tendsto (fun P : ℝ => Real.log (Real.sqrt (2*P/c))) atTop atTop :=
    Real.tendsto_log_atTop.comp hscale
  filter_upwards [hscale.eventually hlo, hscale.eventually hhi,
    hlogscale.eventually_gt_atTop ((d*(Real.log c - Real.log 2) + C₀)/δ),
    hlogscale.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ)] with P hL hU hbig hlog hP
  let s := Real.sqrt (2*P/c)
  have hp : 0 < P := by linarith
  have hsarg : 0 < 2*P/c := by positivity
  have hslog : 2 * Real.log s = Real.log P + Real.log 2 - Real.log c := by
    dsimp [s]
    rw [Real.log_sqrt hsarg.le, Real.log_div (by positivity) hc.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne']
    ring
  have hmulL := (lt_div_iff₀ hlog).mp hL
  have hmulU := (div_lt_iff₀ hlog).mp hU
  have hbig' := (div_lt_iff₀ hδ).mp hbig
  have hstrict : d * Real.log P < floorQuantizedEntropy s σ - floorQuantizedEntropy s ν - C₀ := by
    nlinarith
  have hnon : 0 ≤ d * Real.log P := mul_nonneg hd (Real.log_nonneg (by linarith))
  have hlt : ENNReal.ofReal (d * Real.log P) <
      ENNReal.ofReal (floorQuantizedEntropy s σ - floorQuantizedEntropy s ν - C₀) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnon).mpr hstrict
  exact hlt.trans_le (additiveObservation_lowerBound s g hg μ ν B C hJ hV)

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``projectionRate_of_dimensions).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "projectionRate_of_dimensions depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
