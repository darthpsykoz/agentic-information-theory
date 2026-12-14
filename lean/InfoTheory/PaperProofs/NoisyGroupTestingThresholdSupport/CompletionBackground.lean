import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ExchangeableCompletion
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ReadBoundVariance
import Mathlib.Probability.Distributions.Bernoulli

/-! The Bernoulli-cube law underlying the completion coupling. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

theorem completion_memLp_two {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsFiniteMeasure P] (f : Ω → ℝ) : MemLp f 2 P := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (∑ x, ‖f x‖)
  exact Filter.Eventually.of_forall fun x => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)

private noncomputable def backgroundBitMeasure (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) : Measure Bool :=
  bernoulliMeasure true false ⟨ρ,hρ⟩

private instance backgroundBitMeasure_probability (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (backgroundBitMeasure ρ hρ) := by
  unfold backgroundBitMeasure
  infer_instance

/-- Product distribution of the actual independent item bits used in the
Bernoulli background. -/
noncomputable def backgroundCubeMeasure (V : Type*) [Fintype V] (ρ : ℝ)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : Measure (V → Bool) :=
  Measure.pi (fun _ : V => backgroundBitMeasure ρ hρ)

instance backgroundCubeMeasure_probability {V : Type*} [Fintype V] (ρ : ℝ)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (backgroundCubeMeasure V ρ hρ) := by
  unfold backgroundCubeMeasure
  infer_instance

private theorem backgroundBitMeasure_point (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) (x : Bool) :
    (backgroundBitMeasure ρ hρ).real {x} = if x then ρ else 1-ρ := by
  unfold backgroundBitMeasure
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases x <;> simp [unitInterval.symm]

theorem backgroundCubeMeasure_point {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) (x : V → Bool) :
    (backgroundCubeMeasure V ρ hρ).real {x} = bernoulliCubeMass (fun _ => ρ) x := by
  rw [measureReal_def, backgroundCubeMeasure, Measure.pi_singleton, ENNReal.toReal_prod,
    bernoulliCubeMass]
  exact Finset.prod_congr rfl fun i _ => backgroundBitMeasure_point ρ hρ (x i)

/-- Finite expectations on the cube agree with the actual product measure. -/
theorem backgroundCubeMeasure_integral {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) (f : (V → Bool) → ℝ) :
    (∫ x, f x ∂backgroundCubeMeasure V ρ hρ) = bernoulliCubeExpect (fun _ => ρ) f := by
  rw [integral_fintype Integrable.of_finite]
  simp only [backgroundCubeMeasure_point, smul_eq_mul, bernoulliCubeExpect]

theorem backgroundCubeMeasure_variance {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) (f : (V → Bool) → ℝ) :
    variance f (backgroundCubeMeasure V ρ hρ) = bernoulliCubeVariance (fun _ => ρ) f := by
  rw [variance_eq_sub (completion_memLp_two f), bernoulliCubeVariance, backgroundCubeMeasure_integral,
    backgroundCubeMeasure_integral]
  rfl

/-- The subset represented by the success bits in the background. -/
def backgroundItems {V : Type*} [Fintype V] (a : V → Bool) : Finset V :=
  Finset.univ.filter fun i => a i

theorem backgroundItems_card {V : Type*} [Fintype V] (a : V → Bool) :
    (backgroundItems a).card = ∑ i, if a i then (1 : ℕ) else 0 := by
  unfold backgroundItems
  rw [← Finset.sum_filter]
  simp

private def backgroundItemEquiv (V : Type*) [Fintype V] [DecidableEq V] :
    (V → Bool) ≃ Finset V where
  toFun := backgroundItems
  invFun A i := decide (i ∈ A)
  left_inv a := by
    ext i
    cases h : a i <;> simp [backgroundItems, h]
  right_inv A := by ext i; simp [backgroundItems]

/-- The exact marginal from the Bernoulli cube followed by the conditional
completion is the uniform law on supports of size (k). -/
theorem backgroundCube_completion_uniform {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {k : ℕ} (hk : k ≤ Fintype.card V)
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (∑ a : V → Bool, backgroundCubeMeasure V ρ hρ {a} •
      completionGiven (Finset.univ : Finset V) k (backgroundItems a)) =
      completionSample (Finset.univ : Finset V) k := by
  have heq (a : V → Bool) :
      backgroundCubeMeasure V ρ hρ {a} = ENNReal.ofReal (ρ^(backgroundItems a).card *
        (1-ρ)^((Fintype.card V)-(backgroundItems a).card)) := by
    rw [← ofReal_measureReal, backgroundCubeMeasure_point, bernoulliCubeMass]
    congr 1
    let A := backgroundItems a
    have htrue (i : V) (hi : i ∈ A) : a i = true := (Finset.mem_filter.mp hi).2
    have hfalse (i : V) (hi : i ∈ Aᶜ) : a i = false := by
      have h := Finset.mem_compl.mp hi
      simpa [A, backgroundItems, Bool.not_eq_true] using h
    rw [← Finset.prod_mul_prod_compl A]
    have ht : (∏ i ∈ A, if a i then ρ else 1-ρ) = ρ^A.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by simp [htrue i hi]
    have hf : (∏ i ∈ Aᶜ, if a i then ρ else 1-ρ) = (1-ρ)^Aᶜ.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by simp [hfalse i hi]
    rw [ht, hf, Finset.card_compl]
  simp_rw [heq]
  have hc := completedMarginal_uniform (Finset.univ : Finset V) (k := k) (by simpa using hk) hρ
  rw [← hc, completedMarginal]
  simp only [Finset.powerset_univ]
  exact Equiv.sum_comp (backgroundItemEquiv V) (fun A : Finset V =>
    ENNReal.ofReal (ρ^A.card * (1-ρ)^(Fintype.card V-A.card)) • completionGiven Finset.univ k A)

private def boolIndicator (x : Bool) : ℝ := if x then 1 else 0

private theorem backgroundBitMeasure_stats (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (∫ x, boolIndicator x ∂backgroundBitMeasure ρ hρ) = ρ ∧
      variance boolIndicator (backgroundBitMeasure ρ hρ) = ρ*(1-ρ) := by
  constructor
  · simp [integral_fintype Integrable.of_finite, backgroundBitMeasure_point, boolIndicator,
      Fintype.sum_bool]
  · simp [variance_eq_sub (completion_memLp_two boolIndicator), integral_fintype Integrable.of_finite,
      backgroundBitMeasure_point, boolIndicator, Fintype.sum_bool]
    ring

/-- The size of the Bernoulli background has the exact printed mean and variance. -/
theorem backgroundCubeMeasure_count_stats {V : Type*} [Fintype V] (ρ : ℝ)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    let P := backgroundCubeMeasure V ρ hρ
    let count (x : V → Bool) : ℝ := (backgroundItems x).card
    (∫ x, count x ∂P) = Fintype.card V * ρ ∧
      variance count P = Fintype.card V * ρ*(1-ρ) := by
  intro P count
  have hs : count = ∑ i : V, fun x => boolIndicator (x i) := by
    funext x
    simp only [count, backgroundItems_card, Nat.cast_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp [boolIndicator]
  rw [hs]
  constructor
  · simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have hm (i : V) : (∫ x, boolIndicator (x i) ∂P) = ρ := by
      have h := (measurePreserving_eval (fun _ : V => backgroundBitMeasure ρ hρ) i)
      change (∫ x, boolIndicator (x i) ∂Measure.pi (fun _ : V => backgroundBitMeasure ρ hρ)) = ρ
      rw [← integral_map h.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
        h.map_eq]
      exact (backgroundBitMeasure_stats ρ hρ).1
    simp [hm, nsmul_eq_mul]
  · change variance (∑ i : V, fun x => boolIndicator (x i))
      (Measure.pi (fun _ : V => backgroundBitMeasure ρ hρ)) = _
    rw [variance_sum_pi (X := fun _ => boolIndicator) fun _ => completion_memLp_two _]
    simp [backgroundBitMeasure_stats ρ hρ, nsmul_eq_mul]
    ring

open Lean in
run_cmd do
  for decl in #[``completion_memLp_two, ``backgroundCubeMeasure, ``backgroundCubeMeasure_probability, ``backgroundCubeMeasure_point,
      ``backgroundCubeMeasure_integral, ``backgroundCubeMeasure_variance, ``backgroundItems_card,
      ``backgroundCube_completion_uniform, ``backgroundCubeMeasure_count_stats] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
