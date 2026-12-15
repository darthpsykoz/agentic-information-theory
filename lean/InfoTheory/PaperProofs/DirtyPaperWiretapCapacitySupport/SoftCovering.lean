import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Likelihood-ratio soft covering for iid random codebooks on general alphabets. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {m : ℕ} {K : ℝ}

/-- The independent codeword ensemble. A single U may itself be a whole block. -/
noncomputable def books (μ : Measure U) (m : ℕ) : Measure (Fin m → U) :=
  Measure.pi (fun _ => μ)

instance (μ : Measure U) [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (books μ m) := by unfold books; infer_instance

noncomputable def sampleMean (f : U → ℝ) (w : Fin m → U) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, f (w i)

private theorem sample_integrable {f : U → ℝ} (hf : Integrable f μ) :
    Integrable (sampleMean f) (books μ m) := by
  apply Integrable.const_mul
  exact integrable_finsetSum _ fun i _ =>
    integrable_comp_eval (X := fun _ : Fin m => U) (μ := fun _ => μ) (i := i) hf

private theorem sample_expectation (hm : 0 < m) {f : U → ℝ} (hf : Integrable f μ) :
    (∫ w, sampleMean f w ∂books μ m) = ∫ x, f x ∂μ := by
  have h (i : Fin m) := integral_comp_eval (X := fun _ : Fin m => U)
    (μ := fun _ => μ) (i := i) hf.aestronglyMeasurable
  unfold sampleMean books
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_comp_eval (X := fun _ : Fin m => U) (μ := fun _ => μ) (i := i) hf)]
  simp [h, inv_mul_cancel_left₀ (show (m : ℝ) ≠ 0 by positivity)]

private theorem sample_deviation (hm : 0 < m) {f : U → ℝ} (hf : MemLp f 2 μ)
    (hv : variance f μ ≤ K) :
    (∫ w, |sampleMean f w - ∫ x, f x ∂μ| ∂books μ m) ≤ Real.sqrt (K / m) := by
  have hs : MemLp (sampleMean f) 2 (books μ m) :=
    (memLp_finsetSum (f := fun i (w : Fin m → U) => f (w i)) Finset.univ
      fun i _ => hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => μ) i)).const_mul _
  have hvar : variance (sampleMean f) (books μ m) ≤ K / m := by
    have h := variance_sum_pi (μ := fun _ : Fin m => μ) (X := fun _ => f) (fun _ => hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    unfold books sampleMean
    rw [variance_const_mul, show (fun w : Fin m → U => ∑ i, f (w i)) =
      (∑ i, fun w : Fin m → U => f (w i)) by ext; simp, h]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    field_simp
    exact hv
  rw [← sample_expectation hm (hf.integrable (by norm_num))]
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ hvar
  rw [variance_eq_integral hs.aemeasurable]
  have ha := variance_nonneg (X := fun w =>
    |sampleMean f w - ∫ x, sampleMean f x ∂books μ m|) (μ := books μ m)
  have ha2 : MemLp (fun w => |sampleMean f w - ∫ x, sampleMean f x ∂books μ m|)
      2 (books μ m) :=
    (hs.sub (memLp_const (∫ x, sampleMean f x ∂books μ m))).abs
  rw [variance_eq_sub ha2] at ha
  simp only [Pi.pow_apply, sq_abs] at ha
  exact sub_nonneg.mp ha


/-- At a fixed output, L is the density ratio and Z any truncation below it.
Only a finite first moment is required of the original likelihood ratio. -/
theorem truncated_ratio_bound (hm : 0 < m) {L Z : U → ℝ}
    (hi : Integrable L μ) (he : (∫ x, L x ∂μ) = 1)
    (hz : Measurable Z) (h0 : ∀ x, 0 ≤ Z x) (hk : ∀ x, Z x ≤ K)
    (hle : ∀ x, Z x ≤ L x) (hK : 0 ≤ K) :
    (∫ w, |sampleMean L w - 1| ∂books μ m) ≤
      2 * (∫ x, L x - Z x ∂μ) + Real.sqrt (K / m) := by
  have h2 : MemLp Z 2 μ := memLp_of_bounded
    (Filter.Eventually.of_forall (fun x => show Z x ∈ Set.Icc 0 K from ⟨h0 x, hk x⟩))
    hz.aestronglyMeasurable 2
  have hzi := h2.integrable (by norm_num)
  have hmean := (integral_mono hzi hi hle).trans he.le
  have hv : variance Z μ ≤ K := by
    refine (variance_le_expectation_sq h2.aestronglyMeasurable).trans ?_
    calc
      _ ≤ ∫ x, K * Z x ∂μ := integral_mono h2.integrable_sq (hzi.const_mul K)
        fun x => by rw [sq]; exact mul_le_mul_of_nonneg_right (hk x) (h0 x)
      _ ≤ K := by rw [integral_const_mul]; exact mul_le_of_le_one_right hK hmean
  have hlw := sample_integrable (m := m) hi
  have hzw := sample_integrable (m := m) hzi
  let a := ∫ x, Z x ∂μ
  have hh : Integrable (fun w => sampleMean L w - sampleMean Z w) (books μ m) := hlw.sub hzw
  have hd : Integrable (fun w => |sampleMean Z w - a|) (books μ m) :=
    (hzw.sub (integrable_const a)).abs
  calc
    _ ≤ ∫ w, (sampleMean L w - sampleMean Z w) + |sampleMean Z w - a| + (1-a) ∂books μ m := by
      apply integral_mono (hlw.sub (integrable_const 1)).abs
        ((hh.add hd).add (integrable_const (1-a)))
      intro w
      have hw : sampleMean Z w ≤ sampleMean L w := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hle (w i)) (by positivity)
      change a ≤ 1 at hmean
      simp only [Pi.add_apply, Pi.sub_apply]
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (sampleMean Z w - a), neg_le_abs (sampleMean Z w - a)]
    _ ≤ _ := by
      have hadd : Integrable (fun w => sampleMean L w - sampleMean Z w +
          |sampleMean Z w - a|) (books μ m) := hh.add hd
      rw [integral_add hadd (integrable_const _), integral_add hh hd, integral_sub hlw hzw,
        integral_sub hi hzi, sample_expectation hm hi, sample_expectation hm hzi, integral_const]
      simp only [probReal_univ, one_smul, a]
      linarith [sample_deviation hm h2 hv]


private theorem integrable_ratio {L : V × U → ℝ} (hl : Measurable L)
    (h0 : ∀ y x, 0 ≤ L (y,x)) (hi : ∀ y, Integrable (fun x => L (y,x)) μ)
    (he : ∀ y, (∫ x, L (y,x) ∂μ) = 1) :
    Integrable L (ν.prod μ) := by
  apply (integrable_prod_iff hl.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall hi, ?_⟩
  simp_rw [Real.norm_of_nonneg (h0 _ _), he]
  exact integrable_const _

/-- Half the integrated absolute density difference relative to the target
output measure. L(y,x) is the conditional density relative to that measure. -/
noncomputable def expectedTV (μ : Measure U) (ν : Measure V) (m : ℕ)
    (L : V × U → ℝ) : ℝ :=
  (∫ w, ∫ y, |sampleMean (fun x => L (y,x)) w - 1| ∂ν ∂books μ m) / 2

set_option maxHeartbeats 320000 in
/-- One-shot soft covering in total variation. Any measurable truncation
bounded by K suffices, including cutting at a block information threshold. -/
theorem soft_covering_bound (hm : 0 < m) {L Z : V × U → ℝ}
    (hl : Measurable L) (hi : ∀ y, Integrable (fun x => L (y,x)) μ)
    (he : ∀ y, (∫ x, L (y,x) ∂μ) = 1)
    (hz : Measurable Z) (h0 : ∀ p, 0 ≤ Z p) (hk : ∀ p, Z p ≤ K)
    (hle : ∀ p, Z p ≤ L p) (hK : 0 ≤ K) :
    expectedTV μ ν m L ≤ (∫ p, L p - Z p ∂ν.prod μ) + Real.sqrt (K / m) / 2 := by
  have hL : Integrable L (ν.prod μ) := integrable_ratio hl
    (fun y x => (h0 _).trans (hle _)) hi he
  have hZ : Integrable Z (ν.prod μ) := hL.mono' hz.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (h0 p)]; exact hle p)
  have htail : Integrable (fun p => L p - Z p) (ν.prod μ) := hL.sub hZ
  let R := fun p : V × (Fin m → U) => sampleMean (fun x => L (p.1,x)) p.2
  have hr : Integrable R (ν.prod (books μ m)) := by
    refine integrable_ratio (L := R) (by unfold R sampleMean; fun_prop) ?_ ?_ ?_
    · intro y w
      unfold R sampleMean
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => (h0 (y,w i)).trans (hle _))
    · intro y
      change Integrable (sampleMean (fun x => L (y,x))) (books μ m)
      exact sample_integrable (μ := μ) (f := fun x => L (y,x)) (m := m) (hi y)
    · intro y
      change (∫ w, sampleMean (fun x => L (y,x)) w ∂books μ m) = 1
      exact (sample_expectation (μ := μ) (f := fun x => L (y,x)) hm (hi y)).trans (he y)
  have ha : Integrable (fun p => |R p - 1|) (ν.prod (books μ m)) :=
    (hr.sub (integrable_const 1)).abs
  change (∫ w, ∫ y, |R (y,w) - 1| ∂ν ∂books μ m) / 2 ≤ _
  rw [← integral_prod_symm _ ha, integral_prod _ ha, integral_prod _ htail]
  have hbound := integral_mono ha.integral_prod_left
    ((htail.integral_prod_left.const_mul 2).add (integrable_const (Real.sqrt (K / m))))
    (fun y => truncated_ratio_bound (L := fun x => L (y,x)) (Z := fun x => Z (y,x)) hm (hi y) (he y)
      (hz.comp (measurable_const.prodMk measurable_id)) (fun x => h0 (y,x))
      (fun x => hk (y,x)) (fun x => hle (y,x)) hK)
  simp only [Pi.add_apply, integral_add (htail.integral_prod_left.const_mul 2)
    (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at hbound
  linarith


run_cmd do
  for result in #[``truncated_ratio_bound, ``soft_covering_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
