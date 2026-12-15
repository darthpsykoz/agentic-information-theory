import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinNoise
import Mathlib.MeasureTheory.Integral.Prod

/-! Selection of a single deterministic codebook tuple and the link
between single-use observations and the operational block decoder. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory

/-- A single codebook satisfying the almost sure constraints achieves
small average error over the uniform messages and independent noise. -/
theorem exists_good_book {B Z W : Type} [MeasurableSpace B] [MeasurableSpace Z]
    [Fintype W] [Nonempty W] (μ : Measure B) (ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (good : B → Prop) (hg : ∀ᵐ b ∂μ, good b)
    (E : W → Set (B × Z)) (hm : ∀ w, MeasurableSet (E w))
    (ε : ℝ) (he : ∀ w, (μ.prod ν).real (E w) < ε) :
    ∃ b, good b ∧ (∑ w, ν.real (Prod.mk b ⁻¹' E w)) / (Fintype.card W : ℝ) < ε := by
  let f := fun w b => ν.real (Prod.mk b ⁻¹' E w)
  have hfi (w : W) : Integrable (f w) μ :=
    Measure.integrable_measure_prodMk_left (hm w) (measure_ne_top _ _)
  have hf (w : W) : (∫ b, f w b ∂μ) < ε := by
    have h := he w
    rw [measureReal_def, Measure.prod_apply (hm w)] at h
    unfold f
    simp only [measureReal_def]
    rw [integral_toReal (measurable_measure_prodMk_left (hm w)).aemeasurable
      (ae_of_all _ (fun _ => measure_lt_top _ _))]
    exact h
  have hsum : (∫ b, ∑ w, f w b ∂μ) < ε * Fintype.card W := by
    rw [integral_finsetSum _ (fun w _ => hfi w)]
    calc
      _ < ∑ _ : W, ε := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ => hf w
      _ = _ := by simp [mul_comm]
  by_contra! h
  have hle : ∀ᵐ b ∂μ, ε * Fintype.card W ≤ ∑ w, f w b := by
    filter_upwards [hg] with b hb
    exact (le_div_iff₀ (by positivity : 0 < (Fintype.card W : ℝ))).mp (h b hb)
  apply hsum.not_ge
  simpa using integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun w _ => hfi w)) hle

/-- Receiver `j`'s observation in one channel use, with the noise
quadratures indexed by receiver, antenna and real/imaginary component. -/
def tinOutput {K M N : ℕ} (H : ConstantMimoChannel K M N) (j : Fin K)
    (v : (Fin K → Fin M → ℂ) × (TinNoiseIndex K N → ℝ)) : Fin N → ℂ :=
  fun b => (∑ i, ∑ a, H (j,i,b,a) * v.1 i a) +
    ((v.2 (j,b,false) : ℂ) + (v.2 (j,b,true) : ℂ) * Complex.I)

@[fun_prop]
theorem measurable_tinOutput {K M N : ℕ} (H : ConstantMimoChannel K M N) (j : Fin K) :
    Measurable (tinOutput H j) := by
  unfold tinOutput
  fun_prop

/-- The complex block received by the operational decoder is the sequence
of single-use observations for the transmitted symbols. -/
theorem tinOutput_block {K M N n : ℕ} (H : ConstantMimoChannel K M N)
    (code : ConstantMimoCode K M N n) (w : ∀ i, Fin (code.messages i))
    (z : Fin n → TinNoiseIndex K N → ℝ) (j : Fin K) (t : Fin n) :
    complexReceiveBlock j (fun i : MimoRealOutputIndex K N n =>
      coherentMean code w H i + z i.2.1 (i.1,i.2.2)) t =
    tinOutput H j (fun i => code.encode i (w i) t, z t) := by
  funext b
  simp only [complexReceiveBlock, coherentMean, tinOutput, Bool.false_eq_true, ↓reduceIte,
    Complex.ofReal_add, add_mul]
  rw [add_add_add_comm, Complex.re_add_im]

open Lean in
run_cmd do
  for decl in #[``exists_good_book, ``measurable_tinOutput, ``tinOutput_block] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
