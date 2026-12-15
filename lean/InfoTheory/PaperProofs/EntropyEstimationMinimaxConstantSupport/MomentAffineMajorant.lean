import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.MomentNorm
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Tactic

/-! Exact affine majorants for the norm under a first-moment constraint. -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private noncomputable def twoPointMomentLaw (x y : ℝ≥0) (t : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal t • Measure.dirac x + ENNReal.ofReal (1-t) • Measure.dirac y

private theorem twoPointMomentLaw_integrable (x y : ℝ≥0) (t : ℝ) (f : ℝ≥0 → ℝ) :
    Integrable f (twoPointMomentLaw x y t) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private theorem twoPointMomentLaw_integral (x y : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (f : ℝ≥0 → ℝ) (_hf : Measurable f) :
    (∫ z, f z ∂twoPointMomentLaw x y t) = t*f x + (1-t)*f y := by
  unfold twoPointMomentLaw
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal, ht, sub_nonneg.mpr ht']

private theorem twoPointMomentLaw_prob (x y : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsProbabilityMeasure (twoPointMomentLaw x y t) := by
  constructor
  unfold twoPointMomentLaw
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht (sub_nonneg.mpr ht'), add_sub_cancel]
  norm_num

private theorem abs_eval_le_momentNorm {a : ℝ} (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (x : ℝ≥0) (hx : (x : ℝ) ≤ a) : |g x| ≤ momentNorm a g := by
  let P : MomentBudget a := ⟨Measure.dirac x, inferInstance, integrable_dirac (by simp), by simpa using hx⟩
  simpa [P] using integral_abs_le_momentNorm P g

private theorem secants_straddle_budget {a : ℝ} (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ)
    (x y : ℝ≥0) (hx : (x : ℝ) < a) (hy : a < (y : ℝ)) :
    (|g y|-momentNorm a g)/((y : ℝ)-a) ≤ (momentNorm a g-|g x|)/(a-(x : ℝ)) := by
  let t := ((y : ℝ)-a)/((y : ℝ)-(x : ℝ))
  have hden : 0 < (y : ℝ)-(x : ℝ) := sub_pos.mpr (hx.trans hy)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.le) hden.le
  have ht' : t ≤ 1 := (div_le_one hden).2 (by linarith)
  have hmean : (∫ z : ℝ≥0, (z : ℝ) ∂twoPointMomentLaw x y t) = a := by
    rw [twoPointMomentLaw_integral x y ht ht' _ NNReal.continuous_coe.measurable]
    unfold t
    field_simp
    <;> ring
  let P : MomentBudget a := ⟨twoPointMomentLaw x y t, twoPointMomentLaw_prob x y ht ht',
    twoPointMomentLaw_integrable x y t _, hmean.le⟩
  have h := integral_abs_le_momentNorm P g
  change (∫ z, |g z| ∂twoPointMomentLaw x y t) ≤ _ at h
  rw [twoPointMomentLaw_integral x y ht ht' (fun z => |g z|) g.continuous.abs.measurable] at h
  have ht₂ : 1-t = (a-(x : ℝ))/((y : ℝ)-(x : ℝ)) := by
    unfold t
    field_simp
    <;> ring
  rw [ht₂, show t = ((y : ℝ)-a)/((y : ℝ)-(x : ℝ)) from rfl,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hden] at h
  apply (div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx)).2
  nlinarith only [h]

/-- The norm has an exact nonnegative affine majorant attaining its optimal value. -/
theorem exists_momentNorm_affine_majorant {a : ℝ} (ha : 0 < a)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ (∀ y : ℝ≥0, |g y| ≤ u+v*y) ∧
      momentNorm a g = u+a*v := by
  let m := momentNorm a g
  let s : Set ℝ := insert 0 (range (fun y : {y : ℝ≥0 // a < (y : ℝ)} => (|g y.val|-m)/((y.val : ℝ)-a)))
  have hs : s.Nonempty := ⟨0, mem_insert _ _⟩
  have hupper (x : ℝ≥0) (hx : (x : ℝ) < a) :
      ∀ r ∈ s, r ≤ (m-|g x|)/(a-(x : ℝ)) := by
    intro r hr
    rcases mem_insert_iff.mp hr with rfl | ⟨y,rfl⟩
    · exact div_nonneg (sub_nonneg.mpr (abs_eval_le_momentNorm g x hx.le)) (sub_pos.mpr hx).le
    · exact secants_straddle_budget g x y.val hx y.property
  have hs' : BddAbove s := ⟨(m-|g 0|)/a, by intro r hr; simpa using hupper 0 (by simpa using ha) r hr⟩
  let v := sSup s
  have hv : 0 ≤ v := le_csSup hs' (mem_insert _ _)
  have hvlow (y : ℝ≥0) (hy : a < (y : ℝ)) : (|g y|-m)/((y : ℝ)-a) ≤ v :=
    le_csSup hs' (mem_insert_of_mem _ ⟨⟨y,hy⟩,rfl⟩)
  have hvup (y : ℝ≥0) (hy : (y : ℝ) < a) : v ≤ (m-|g y|)/(a-(y : ℝ)) :=
    csSup_le hs (hupper y hy)
  let u := m-a*v
  have hmajor (y : ℝ≥0) : |g y| ≤ u+v*y := by
    rcases lt_trichotomy (y : ℝ) a with h | h | h
    · have := (le_div_iff₀ (sub_pos.mpr h)).1 (hvup y h)
      dsimp only [u]
      nlinarith only [this]
    · have := abs_eval_le_momentNorm g y h.le
      change |g y| ≤ m at this
      rw [show u+v*(y : ℝ) = m by rw [h]; unfold u; ring]
      exact this
    · have := (div_le_iff₀ (sub_pos.mpr h)).1 (hvlow y h)
      dsimp only [u]
      nlinarith only [this]
  have hu : 0 ≤ u := by
    have h := hmajor 0
    simpa using (abs_nonneg (g 0)).trans h
  exact ⟨u, v, hu, hv, hmajor, by dsimp [u,m]; ring⟩

/-- The affine-majorant formula in the computability proposition, with attainment. -/
theorem momentNorm_eq_affine_majorant {a : ℝ} (ha : 0 < a)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    IsLeast {z : ℝ | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      (∀ y : ℝ≥0, |g y| ≤ u+v*y) ∧ z = u+a*v} (momentNorm a g) := by
  refine ⟨exists_momentNorm_affine_majorant ha g, ?_⟩
  intro z hz
  rcases hz with ⟨u,v,_,hv,hg,rfl⟩
  simpa only [mul_comm a v] using momentNorm_le_of_affine ha.le hv g hg

/-- Positive rational strict majorants approach the true moment norm from above. -/
theorem exists_rational_strict_momentNorm_majorant {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (g : ZeroAtInftyContinuousMap ℝ≥0 ℝ) :
    ∃ u v : ℚ, 0 < u ∧ 0 < v ∧ (∀ y : ℝ≥0, |g y| < (u : ℝ)+(v : ℝ)*y) ∧
      (u : ℝ)+a*(v : ℝ) < momentNorm a g+ε := by
  obtain ⟨U,V,hU,hV,hM,he⟩ := exists_momentNorm_affine_majorant ha g
  obtain ⟨u,hul,huu⟩ := exists_rat_btwn (show U < U+ε/2 by linarith)
  obtain ⟨v,hvl,hvu⟩ := exists_rat_btwn
    (lt_add_of_pos_right V (div_pos hε (by positivity : 0 < 2*a)))
  refine ⟨u,v,by exact_mod_cast hU.trans_lt hul,by exact_mod_cast hV.trans_lt hvl,?_,?_⟩
  · intro y
    exact (hM y).trans_lt (add_lt_add_of_lt_of_le hul (mul_le_mul_of_nonneg_right hvl.le y.property))
  · have hv' := (lt_div_iff₀ (by positivity : 0 < 2*a)).mp
      (show (v : ℝ)-V < ε/(2*a) by linarith)
    rw [he]
    linarith only [huu, hv']

run_cmd do
  for declaration in #[``exists_momentNorm_affine_majorant, ``momentNorm_eq_affine_majorant,
      ``exists_rational_strict_momentNorm_majorant] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
