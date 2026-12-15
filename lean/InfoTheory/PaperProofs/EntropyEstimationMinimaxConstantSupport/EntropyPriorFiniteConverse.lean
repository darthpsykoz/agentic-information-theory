import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EntropyPriorWordTV

/-! The actual fixed-size finite lower bound, with errors expressed in the count experiment. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Fixed-size minimax separation from actual normalized priors, expressed
using their count TV and the two shortage and entropy-concentration errors. -/
theorem entropyNormalizedPrior_minimax_sq_from_counts {d n : ℕ} {L w : ℝ≥0} (hL : 0 < L) (hw : 0 < w)
    {scale : ℝ} (hs : 0 < scale) (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θp θq ε : ℝ) :
    let μd := Measure.pi (fun _ : Fin d => μ)
    let νd := Measure.pi (fun _ : Fin d => ν)
    let tailp := μd.real {x | ε < |entropyPriorTarget hw scale x-θp|}
    let tailq := νd.real {x | ε < |entropyPriorTarget hw scale x-θq|}
    let tv := discreteMassTV (entropyPriorMixedCountMass (d := d) L w μ) (entropyPriorMixedCountMass L w ν)
    let sp := entropyPriorPoissonShortfall (d := d) L w n μ
    let sq := entropyPriorPoissonShortfall (d := d) L w n ν
    (max 0 (|θp-θq|-2*ε))^2/4 * (1-tv-sp-sq-tailp-tailq) ≤
      scale^2 * entropyFixedSizeMinimaxRisk n (d+1) := by
  intro μd νd tailp tailq tv sp sq
  let p := entropyPriorFixedWordMass (d := d) (n := n) hw μ
  let q := entropyPriorFixedWordMass (d := d) (n := n) hw ν
  have h := entropyNormalizedPrior_minimax_sq_lower (n := n) hw hs μd νd θp θq ε
  change (max 0 (|θp-θq|-2*ε))^2/4 * (1-discreteMassTV p q-tailp-tailq) ≤ _ at h
  have htv : discreteMassTV p q ≤ tv+sp+sq :=
    entropyPriorFixedWordMass_tv_le hL hw μ ν (fun _ => 0)
  exact (mul_le_mul_of_nonneg_left (by linarith only [htv]) (by positivity)).trans h

/-- The actual finite lower bound with both shortage and entropy tails
replaced by their quantitative product-prior bounds. -/
theorem entropyNormalizedPrior_minimax_sq_with_moments {d n : ℕ} {L w : ℝ≥0}
    (hL : 0 < L) (hw : 0 < w) (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun y : ℝ≥0 => (y : ℝ)) 2 μ) (hν : MemLp (fun y : ℝ≥0 => (y : ℝ)) 2 ν)
    (hμf : MemLp (fun y : ℝ≥0 => (y : ℝ)*Real.log y) 2 μ)
    (hνf : MemLp (fun y : ℝ≥0 => (y : ℝ)*Real.log y) 2 ν)
    {g M bW bF : ℝ} (hg : 0 < g) (hM : 0 < M) (hbW : 0 < bW) (hbF : 0 < bF) (hb : bW ≤ M/2)
    (hclock : M = ((n : ℝ)+g)*(L : ℝ))
    (hcenterp : (w : ℝ)+(d : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂μ) = M)
    (hcenterq : (w : ℝ)+(d : ℝ)*(∫ y : ℝ≥0, (y : ℝ) ∂ν) = M) :
    let S := ((d+1 : ℕ) : ℝ)
    let f (y : ℝ≥0) := (y : ℝ)*Real.log y
    let meanP := ∫ y, f y ∂μ
    let meanQ := ∫ y, f y ∂ν
    let θp := entropyNormalizedPriorCenter d w M meanP
    let θq := entropyNormalizedPriorCenter d w M meanQ
    let ε := bW/S * (2+|Real.log w|+2*(d : ℝ)*max |meanP| |meanQ|/M) + 2*bF/S
    let V := variance (fun y : ℝ≥0 => (y : ℝ)) μ + variance (fun y : ℝ≥0 => (y : ℝ)) ν
    let Vf := variance f μ + variance f ν
    let sp := (d : ℝ)*V/((L : ℝ)*(g/2))^2 + 2*(1/(g/2)+(n : ℝ)/(g/2)^2)
    let ep := (d : ℝ)*V/bW^2 + (d : ℝ)*Vf/bF^2
    let tv := discreteMassTV (entropyPriorMixedCountMass (d := d) L w μ) (entropyPriorMixedCountMass L w ν)
    (max 0 (|θp-θq|-2*ε))^2/4 * (1-tv-sp-ep) ≤
      (M/S)^2 * entropyFixedSizeMinimaxRisk n (d+1) := by
  intro S f meanP meanQ θp θq ε V Vf sp ep tv
  have hS : 0 < S := by unfold S; positivity
  let δ (ξ : Measure ℝ≥0) := bW/S*(2+|Real.log w|+2*(d : ℝ)*|∫ y, f y ∂ξ|/M)+2*bF/S
  have hpδ : δ μ ≤ ε := by
    unfold δ ε meanP meanQ
    gcongr
    exact le_max_left ..
  have hqδ : δ ν ≤ ε := by
    unfold δ ε meanP meanQ
    gcongr
    exact le_max_right ..
  have hp := entropyNormalizedAugmentedShannon_target_tail hw μ hμ hμf hM hbW hbF hb hcenterp
  have hq := entropyNormalizedAugmentedShannon_target_tail hw ν hν hνf hM hbW hbF hb hcenterq
  have hp' : (Measure.pi (fun _ : Fin d => μ)).real {x | ε < |entropyPriorTarget hw (M/S) x-θp|} ≤
      (d : ℝ)*variance (fun y : ℝ≥0 => (y : ℝ)) μ/bW^2 + (d : ℝ)*variance f μ/bF^2 :=
    (measureReal_mono (fun _ hx => hpδ.trans_lt hx)).trans hp
  have hq' : (Measure.pi (fun _ : Fin d => ν)).real {x | ε < |entropyPriorTarget hw (M/S) x-θq|} ≤
      (d : ℝ)*variance (fun y : ℝ≥0 => (y : ℝ)) ν/bW^2 + (d : ℝ)*variance f ν/bF^2 :=
    (measureReal_mono (fun _ hx => hqδ.trans_lt hx)).trans hq
  have hsp := entropyPriorPoissonClock_shortage_le (d := d) (n := n) hL hg μ hμ (hcenterp.trans hclock)
  have hsq := entropyPriorPoissonClock_shortage_le (d := d) (n := n) hL hg ν hν (hcenterq.trans hclock)
  have h := entropyNormalizedPrior_minimax_sq_from_counts (d := d) (n := n) hL hw (div_pos hM hS) μ ν θp θq ε
  dsimp only at h
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans h
  unfold sp ep V Vf tv entropyPriorPoissonShortfall
  simp only [mul_add, add_div]
  linarith only [hp', hq', hsp, hsq]

run_cmd do
  for declaration in #[``entropyNormalizedPrior_minimax_sq_from_counts,
      ``entropyNormalizedPrior_minimax_sq_with_moments] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
