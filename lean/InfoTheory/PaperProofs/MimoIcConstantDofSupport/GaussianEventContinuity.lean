import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Continuity of measurable event probabilities for finite products
of Gaussian coordinates with shifting means. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

private theorem normalizedDensity_setIntegral_continuous
    {A X : Type*} [MeasurableSpace A] [TopologicalSpace X] [FirstCountableTopology X]
    (μ : Measure A) (f : X → A → ℝ)
    (hInt : ∀ x, Integrable (f x) μ) (hNonneg : ∀ x a, 0 ≤ f x a)
    (hMass : ∀ x, ∫ a, f x a ∂μ = 1)
    (hCont : ∀ a, Continuous (fun x => f x a)) (s : Set A) :
    Continuous (fun x => ∫ a in s, f x a ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let fmin := fun y a => min (f y a) (f x a)
  have hfMin (y : X) : Integrable (fmin y) μ := by
    have hm : AEMeasurable (fmin y) μ := (hInt y).aemeasurable.min (hInt x).aemeasurable
    refine (hInt x).mono' hm.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ fmin y a from le_min (hNonneg y a) (hNonneg x a))]
    exact min_le_right _ _
  have ht : Tendsto (fun y => ∫ a, fmin y a ∂μ) (𝓝 x) (𝓝 1) := by
    rw [← hMass x]
    apply tendsto_integral_filter_of_dominated_convergence (bound := f x)
    · exact Eventually.of_forall (fun y => (hfMin y).aestronglyMeasurable)
    · exact Eventually.of_forall fun y => Eventually.of_forall fun a => by
        have hn : 0 ≤ fmin y a := le_min (hNonneg y a) (hNonneg x a)
        rw [Real.norm_eq_abs,abs_of_nonneg hn]
        exact min_le_right _ _
    · exact hInt x
    · exact Eventually.of_forall fun a => by
        have hAt : Tendsto (fun y => f y a) (𝓝 x) (𝓝 (f x a)) := (hCont a).continuousAt
        have hc : Tendsto (fun _ : X => f x a) (𝓝 x) (𝓝 (f x a)) := tendsto_const_nhds
        simpa only [min_self,fmin] using hAt.min hc
  have hdiff (y z : X) (hmin : ∀ a, fmin y a ≤ f z a) :
      ∫ a in s, f z a ∂μ ≤ (∫ a in s, fmin y a ∂μ) + (1-∫ a, fmin y a ∂μ) := by
    have hi : Integrable (fun a => f z a - fmin y a) μ := (hInt z).sub (hfMin y)
    have hn : 0 ≤ᵐ[μ] fun a => f z a-fmin y a :=
      Eventually.of_forall fun a => sub_nonneg.mpr (hmin a)
    have hI := integral_mono_measure (μ := μ.restrict s) Measure.restrict_le_self hn hi
    rw [integral_sub (hInt z) (hfMin y),hMass z,integral_sub (hInt z).integrableOn
      (hfMin y).integrableOn] at hI
    linarith only [hI]
  have hup (y : X) : ∫ a in s, f y a ∂μ ≤ (∫ a in s, f x a ∂μ) + (1-∫ a, fmin y a ∂μ) := by
    have hM := integral_mono_ae (μ := μ.restrict s) (hfMin y).integrableOn (hInt x).integrableOn
      (Eventually.of_forall (fun _ => min_le_right _ _))
    exact (hdiff y y (fun _ => min_le_left _ _)).trans (add_le_add hM le_rfl)
  have hlo (y : X) : ∫ a in s, f x a ∂μ ≤ (∫ a in s, f y a ∂μ) + (1-∫ a, fmin y a ∂μ) := by
    have hM := integral_mono_ae (μ := μ.restrict s) (hfMin y).integrableOn (hInt y).integrableOn
      (Eventually.of_forall (fun _ => min_le_left _ _))
    exact (hdiff y x (fun _ => min_le_right _ _)).trans (add_le_add hM le_rfl)
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have ht' : Tendsto (fun y => 1-∫ a, fmin y a ∂μ) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  filter_upwards [ht'.eventually_lt_const hε] with y hy
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [hy,hlo y]
  · linarith only [hy,hup y]

/-- The real coordinate density of a complex Gaussian noise vector
whose real and imaginary coordinates independently have variance 1/2. -/
noncomputable def coherentGaussianDensity {ι : Type*} [Fintype ι] (m x : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (m i) (1/2) (x i)

theorem coherentGaussianDensity_integrable {ι : Type*} [Fintype ι] (m : ι → ℝ) :
    Integrable (coherentGaussianDensity m) volume := by
  rw [volume_pi]
  exact Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (m i) (1/2))

theorem coherentGaussianDensity_integral {ι : Type*} [Fintype ι] (m : ι → ℝ) :
    (∫ x, coherentGaussianDensity m x) = 1 := by
  unfold coherentGaussianDensity
  rw [volume_pi,integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one (fun i _ =>
    integral_gaussianPDFReal_eq_one (m i) (by norm_num : (1/2 : ℝ≥0) ≠ 0))

theorem coherentGaussianDensity_nonneg {ι : Type*} [Fintype ι] (m x : ι → ℝ) :
    0 ≤ coherentGaussianDensity m x :=
  Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg (m i) (1/2) (x i))

/-- The probability of any measurable decoding region is continuous
in the mean of the actual coherent Gaussian observation. -/
theorem coherentGaussianDensity_setIntegral_continuous {ι : Type*} [Fintype ι]
    (s : Set (ι → ℝ)) : Continuous (fun m : ι → ℝ => ∫ y in s, coherentGaussianDensity m y) := by
  apply normalizedDensity_setIntegral_continuous volume coherentGaussianDensity
    coherentGaussianDensity_integrable coherentGaussianDensity_nonneg coherentGaussianDensity_integral _ s
  intro a
  unfold coherentGaussianDensity gaussianPDFReal
  fun_prop

/-- Product rectangles have the product of the actual one-dimensional
Gaussian probabilities. This identifies the density with independent
variance-`1/2` real coordinates. -/
theorem coherentGaussianDensity_rectangle {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    (∫ x in Set.univ.pi B, coherentGaussianDensity m x) =
      ∏ i, ∫ x in B i, gaussianPDFReal (m i) (1/2) x := by
  classical
  have hm : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
  rw [← integral_indicator hm]
  have he : (Set.univ.pi B).indicator (coherentGaussianDensity m) =
      (fun x : ι → ℝ => ∏ i, (B i).indicator (gaussianPDFReal (m i) (1/2)) (x i)) := by
    funext x
    by_cases h : ∀ i, x i ∈ B i
    · have hx : x ∈ Set.univ.pi B := by simpa using h
      rw [indicator_of_mem hx,coherentGaussianDensity]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (h i) _).symm)
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have hx : x ∉ Set.univ.pi B := by simpa using h
      rw [indicator_of_notMem hx]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [he,volume_pi,integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact integral_indicator (hB i)

open Lean in
run_cmd do
  for decl in #[``coherentGaussianDensity_integrable, ``coherentGaussianDensity_integral,
      ``coherentGaussianDensity_nonneg, ``coherentGaussianDensity_setIntegral_continuous,
      ``coherentGaussianDensity_rectangle] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
