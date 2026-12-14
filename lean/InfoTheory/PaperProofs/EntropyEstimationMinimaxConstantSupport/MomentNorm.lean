import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The moment-constrained norm on continuous functions vanishing at infinity. -/

open Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A probability law on the nonnegative half-line with the stated finite first moment. -/
structure MomentBudget (a : ℝ) where
  law : Measure ℝ≥0
  probability : IsProbabilityMeasure law
  integrable : Integrable (fun y : ℝ≥0 => (y : ℝ)) law
  mean_le : (∫ y : ℝ≥0, (y : ℝ) ∂law) ≤ a

private noncomputable def zeroMomentBudget {a : ℝ} (ha : 0 ≤ a) : MomentBudget a where
  law := Measure.dirac 0
  probability := inferInstance
  integrable := integrable_dirac (by simp)
  mean_le := by simpa using ha

private noncomputable def momentNormValues (a : ℝ) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) : Set ℝ :=
  Set.range fun P : MomentBudget a => ∫ y, |g y| ∂P.law

/-- The actual moment-constrained supremum of the expected absolute error. -/
noncomputable def momentNorm (a : ℝ) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) : ℝ :=
  sSup (momentNormValues a g)

private theorem integrable_abs_c0 (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Integrable (fun y => |g y|) μ := by
  exact (BoundedContinuousFunction.integrable μ g.toBCF).abs

private theorem momentNormValues_nonempty {a : ℝ} (ha : 0 ≤ a) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    (momentNormValues a g).Nonempty := ⟨_, ⟨zeroMomentBudget ha, rfl⟩⟩

private theorem integral_abs_c0_le_norm (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    (∫ y, |g y| ∂μ) ≤ ‖g.toBCF‖ := by
  calc
    _ ≤ ∫ _ : ℝ≥0, ‖g.toBCF‖ ∂μ := by
      apply integral_mono (integrable_abs_c0 _ _) (integrable_const _)
      intro y
      exact BoundedContinuousFunction.norm_coe_le_norm g.toBCF y
    _ = _ := by simp

private theorem momentNormValues_bdd (a : ℝ) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    BddAbove (momentNormValues a g) := by
  refine ⟨‖g.toBCF‖, ?_⟩
  rintro _ ⟨P, rfl⟩
  letI := P.probability
  exact integral_abs_c0_le_norm g P.law

/-- Any admissible expectation is bounded by the moment norm. -/
theorem integral_abs_le_momentNorm {a : ℝ} (P : MomentBudget a) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    (∫ y, |g y| ∂P.law) ≤ momentNorm a g :=
  le_csSup (momentNormValues_bdd a g) ⟨P, rfl⟩

theorem momentNorm_nonneg {a : ℝ} (ha : 0 ≤ a) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) : 0 ≤ momentNorm a g :=
  (integral_nonneg (fun y => abs_nonneg (g y))).trans (integral_abs_le_momentNorm (zeroMomentBudget ha) g)

theorem momentNorm_le_uniform {a : ℝ} (ha : 0 ≤ a) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    momentNorm a g ≤ ‖g.toBCF‖ := by
  apply csSup_le (momentNormValues_nonempty ha g)
  rintro _ ⟨P,rfl⟩
  letI := P.probability
  exact integral_abs_c0_le_norm g P.law

/-- A pointwise affine bound has the exact expected bound on every budgeted norm. -/
theorem momentNorm_le_of_affine {a b m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) (h : ∀ y : ℝ≥0, |g y| ≤ b + m * y) :
    momentNorm a g ≤ b + m*a := by
  apply csSup_le (momentNormValues_nonempty ha g)
  rintro _ ⟨P, rfl⟩
  letI := P.probability
  have hb := (integrable_const b).add (P.integrable.const_mul m)
  have hbound := integral_mono (integrable_abs_c0 g P.law) hb h
  change (∫ y, |g y| ∂P.law) ≤ ∫ y, b + m * (y : ℝ) ∂P.law at hbound
  rw [integral_add (integrable_const b) (P.integrable.const_mul m), integral_const,
    integral_const_mul] at hbound
  simp only [probReal_univ, one_smul] at hbound
  linarith [mul_le_mul_of_nonneg_left P.mean_le hm]

/-- Moment norms increase with the first-moment budget. -/
theorem momentNorm_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    momentNorm a g ≤ momentNorm b g := by
  apply csSup_le (momentNormValues_nonempty ha g)
  rintro _ ⟨P, rfl⟩
  exact integral_abs_le_momentNorm ⟨P.law, P.probability, P.integrable, P.mean_le.trans hab⟩ g

private noncomputable def mixWithZero (μ : Measure ℝ≥0) (u : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal u • μ + ENNReal.ofReal (1-u) • Measure.dirac 0

/-- An upper bound valid on each budgeted law is an upper bound on the moment norm. -/
theorem momentNorm_le_of_integrals {a b : ℝ} (ha : 0 ≤ a) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (h : ∀ P : MomentBudget a, (∫ y, |g y| ∂P.law) ≤ b) : momentNorm a g ≤ b := by
  apply csSup_le (momentNormValues_nonempty ha g)
  rintro _ ⟨P,rfl⟩
  exact h P

theorem momentNorm_add_le {a : ℝ} (ha : 0 ≤ a)
    (f g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    momentNorm a (f + g) ≤ momentNorm a f + momentNorm a g := by
  apply momentNorm_le_of_integrals ha
  intro P
  letI := P.probability
  calc
    (∫ y, |(f + g) y| ∂P.law) ≤ ∫ y, |f y| + |g y| ∂P.law := by
      apply integral_mono (integrable_abs_c0 _ _)
        ((integrable_abs_c0 f _).add (integrable_abs_c0 g _))
      intro y
      change |f y + g y| ≤ |f y| + |g y|
      exact abs_add_le _ _
    _ = (∫ y, |f y| ∂P.law) + (∫ y, |g y| ∂P.law) :=
      integral_add (integrable_abs_c0 f _) (integrable_abs_c0 g _)
    _ ≤ _ := add_le_add (integral_abs_le_momentNorm P f) (integral_abs_le_momentNorm P g)

theorem momentNorm_smul {a : ℝ} (ha : 0 ≤ a) (c : ℝ)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    momentNorm a (c • g) = |c| * momentNorm a g := by
  have hintegral (P : MomentBudget a) :
      (∫ y, |(c • g) y| ∂P.law) = |c| * (∫ y, |g y| ∂P.law) := by
    change (∫ y, |c * g y| ∂P.law) = _
    simp only [abs_mul, integral_const_mul]
  apply le_antisymm
  · apply momentNorm_le_of_integrals ha
    intro P
    rw [hintegral P]
    exact mul_le_mul_of_nonneg_left (integral_abs_le_momentNorm P g) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simpa only [abs_zero, zero_mul] using momentNorm_nonneg ha (0 • g)
    · rw [mul_comm, ← le_div_iff₀ (abs_pos.mpr hc)]
      apply momentNorm_le_of_integrals ha
      intro P
      apply (le_div_iff₀ (abs_pos.mpr hc)).2
      rw [mul_comm, ← hintegral P]
      exact integral_abs_le_momentNorm P _

/-- The budgeted expectation norm is a seminorm, including at zero budget. -/
noncomputable def momentSeminorm {a : ℝ} (ha : 0 ≤ a) :
    Seminorm ℝ (ZeroAtInftyContinuousMap ℝ≥0 ℝ) :=
  Seminorm.of (momentNorm a) (momentNorm_add_le ha)
    (fun c g => by simpa only [Real.norm_eq_abs] using momentNorm_smul ha c g)

private theorem integrable_mixWithZero {f : ℝ≥0 → ℝ} (_hf : Measurable f) (μ : Measure ℝ≥0)
    (hμ : Integrable f μ) (u : ℝ) : Integrable f (mixWithZero μ u) := by
  exact (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private theorem integral_mixWithZero {f : ℝ≥0 → ℝ} (_hf : Measurable f) (μ : Measure ℝ≥0)
    (hμ : Integrable f μ) (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    (∫ y, f y ∂mixWithZero μ u) = u * (∫ y, f y ∂μ) + (1-u) * f 0 := by
  unfold mixWithZero
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal, hu, sub_nonneg.mpr hu₁]

private theorem mixWithZero_prob (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) : IsProbabilityMeasure (mixWithZero μ u) := by
  refine ⟨?_⟩
  unfold mixWithZero
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hu (sub_nonneg.mpr hu₁)]
  ring_nf
  simp

/-- Adding mass at zero proves the exact finite-budget rescaling inequality. -/
theorem momentNorm_budget_scale {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    (a/b) * momentNorm b g ≤ momentNorm a g := by
  let u := a/b
  have hb : 0 < b := ha.trans_le hab
  have hu : 0 < u := div_pos ha hb
  have hu₁ : u ≤ 1 := (div_le_one hb).2 hab
  rw [mul_comm, ← le_div_iff₀ hu]
  apply csSup_le (momentNormValues_nonempty hb.le g)
  rintro _ ⟨P, rfl⟩
  letI := P.probability
  have hm : Measurable (fun y : ℝ≥0 => (y : ℝ)) := NNReal.continuous_coe.measurable
  have hmean : (∫ y : ℝ≥0, (y : ℝ) ∂mixWithZero P.law u) ≤ a := by
    rw [integral_mixWithZero hm _ P.integrable u hu.le hu₁]
    simp only [NNReal.coe_zero, mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left P.mean_le hu.le).trans_eq (div_mul_cancel₀ _ hb.ne')
  let Q : MomentBudget a := ⟨mixWithZero P.law u, mixWithZero_prob _ _ hu.le hu₁,
    integrable_mixWithZero hm _ P.integrable u, hmean⟩
  apply (le_div_iff₀ hu).2
  have h := integral_abs_le_momentNorm Q g
  change (∫ y, |g y| ∂mixWithZero P.law u) ≤ _ at h
  rw [integral_mixWithZero (f := fun y => |g y|) (g.continuous.abs.measurable) _ (integrable_abs_c0 _ _) u hu.le hu₁] at h
  linarith [mul_nonneg (sub_nonneg.mpr hu₁) (abs_nonneg (g 0))]

/-- The cost of a bounded continuous error that vanishes at zero tends to zero with the budget. -/
theorem momentNorm_tendsto_zero_of_eval_zero (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (hg₀ : g 0 = 0) : Tendsto (fun a : ℝ => momentNorm a g) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : ContinuousAt (fun y : ℝ≥0 => g y) 0 := g.continuous.continuousAt
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.1 hc (ε/2) (half_pos hε)
  let m := ‖g.toBCF‖ / δ
  have hm : 0 ≤ m := div_nonneg (norm_nonneg _) hδ.le
  have hmajor (y : ℝ≥0) : |g y| ≤ ε/2 + m * (y : ℝ) := by
    have hy : (0 : ℝ) ≤ (y : ℝ) := y.property
    by_cases h : (y : ℝ) < δ
    · have hd : dist y 0 < δ := by
        change dist (y : ℝ) (0 : ℝ) < δ
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hy] using h
      have hloc := hsmall hd
      rw [hg₀, Real.dist_eq, sub_zero] at hloc
      exact hloc.le.trans (le_add_of_nonneg_right (mul_nonneg hm hy))
    · have hyδ : δ ≤ (y : ℝ) := le_of_not_gt h
      have huv : |g y| ≤ ‖g.toBCF‖ := BoundedContinuousFunction.norm_coe_le_norm g.toBCF y
      have hfix : ‖g.toBCF‖ = m*δ := (div_mul_cancel₀ _ hδ.ne').symm
      rw [hfix] at huv
      exact (huv.trans (mul_le_mul_of_nonneg_left hyδ hm)).trans (le_add_of_nonneg_left (half_pos hε).le)
  have hz : Tendsto (fun a : ℝ => ε/2 + m*a) (𝓝[Set.Ici 0] 0) (𝓝 (ε/2)) := by
    have hid : Tendsto (fun a : ℝ => a) (𝓝[Set.Ici 0] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero] using (hid.const_mul m).const_add (ε/2)
  have hupper := (tendsto_order.1 hz).2 ε (half_lt_self hε)
  have hnonneg : ∀ᶠ a in 𝓝[Set.Ici (0 : ℝ)] 0, 0 ≤ a := self_mem_nhdsWithin
  filter_upwards [hnonneg, hupper] with a ha hsmallA
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (momentNorm_nonneg ha g)]
  exact (momentNorm_le_of_affine ha hm g hmajor).trans_lt hsmallA

open Lean in
run_cmd do
  for result in #[``momentNorm, ``integral_abs_le_momentNorm, ``momentNorm_nonneg,
      ``momentNorm_le_uniform, ``momentNorm_le_of_affine, ``momentNorm_mono,
      ``momentNorm_le_of_integrals, ``momentNorm_add_le, ``momentNorm_smul, ``momentSeminorm,
      ``momentNorm_budget_scale, ``momentNorm_tendsto_zero_of_eval_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
