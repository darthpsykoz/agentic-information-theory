import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Scalar
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Benchmark

/-! Comparison parameters for Gaussian binning. -/

open Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable def costaParameter (A : ℝ) (p : ℝ × ℝ) := p.2 / (1 + residual p / A)

noncomputable def equalityParameter (B : ℝ) (p : ℝ × ℝ) :=
  tradeoff B p / (Real.sqrt (p.1+B) - p.2)

noncomputable def binningParameter (A B : ℝ) (p : ℝ × ℝ) :=
  min (costaParameter A p) (max (equalityParameter B p) 0)

variable {A B P Q : ℝ} {p : ℝ × ℝ}

/-- Lemma 3(1), including zero residual. -/
theorem comparison_denominator (hB : 0 < B) (hp : p ∈ feasible P Q) :
    B - 2*tradeoff B p = (Real.sqrt (p.1+B) - p.2)^2 + residual p ∧
    (Real.sqrt (p.1+B) - Real.sqrt p.1)^2 ≤ B - 2*tradeoff B p ∧
    0 < (Real.sqrt (p.1+B) - Real.sqrt p.1)^2 ∧ 0 ≤ penalty B p := by
  have hv := hp.1
  have hpos := Real.sqrt_lt_sqrt hv (show p.1 < p.1+B by linarith)
  have he : B - 2*tradeoff B p = (Real.sqrt (p.1+B) - p.2)^2 + residual p := by
    unfold tradeoff residual
    nlinarith [Real.sq_sqrt (show 0 ≤ p.1+B by positivity)]
  refine ⟨he, ?_, pow_pos (sub_pos.mpr hpos) _, div_nonneg (sq_nonneg _) (denominator_pos hB hp).le⟩
  rw [he]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hpos.le)
    (sub_le_sub_left hp.2.2.1 _) 2).trans (le_add_of_nonneg_right (residual_nonneg hp))

/-- Lemma 3(3). The strict residual hypothesis is essential here. -/
theorem comparison_threshold (hA : 0 < A) (hAB : A < B)
    (hp : p ∈ feasible P Q) (hr : 0 < residual p) :
    (costaParameter A p ≤ equalityParameter B p ↔ A ≤ tradeoff B p) ∧
    (equalityParameter B p = costaParameter A p ↔ tradeoff B p = A) := by
  have hd : 0 < Real.sqrt (p.1+B) - p.2 := sub_pos.mpr
    (hp.2.2.1.trans_lt (Real.sqrt_lt_sqrt hp.1 (by linarith)))
  have he : 0 < 1 + residual p / A := by positivity
  have hh : (tradeoff B p * (1 + residual p / A) -
      p.2 * (Real.sqrt (p.1+B) - p.2)) * A = residual p * (tradeoff B p - A) := by
    unfold residual tradeoff
    field_simp
    ring
  unfold costaParameter equalityParameter
  rw [div_le_div_iff₀ he hd, div_eq_div_iff hd.ne' he.ne']
  constructor
  · rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hA, hh, mul_nonneg_iff_of_pos_left hr,
      sub_nonneg]
  · rw [← sub_eq_zero, ← mul_eq_zero_iff_right hA.ne', hh, mul_eq_zero_iff_left hr.ne', sub_eq_zero]


/-- The four six-decimal approximations of Theorem 3, each enclosed
strictly within half a unit in the final place. -/
theorem benchmark_parameters {x : ℝ} (hx : x ∈ Ioo 0 (1/5)) (hf : benchmarkF x = 0) :
    let v := benchmarkV x
    let k := v / 2
    |v - 2.671632| < 0.0000005 ∧ |k - 1.335816| < 0.0000005 ∧
    |(k - 1) - 0.335816| < 0.0000005 ∧
    |binningParameter 1 2 (v,k) - 0.261144| < 0.0000005 := by
  intro v k
  obtain ⟨hl,hu⟩ := benchmark_root_bracket hx hf
  have hx₀ : 0.1613959071 < x := by linarith
  have hx₁ : x < 0.1613959072 := by linarith
  have hv₀ : 2.67163226 < v := by
    unfold v benchmarkV
    nlinarith only [hx₀, hx.1]
  have hv₁ : v < 2.67163228 := by
    unfold v benchmarkV
    nlinarith only [hx₁, hx.1]
  have hk₀ : 1.33581613 < k := by unfold k; linarith
  have hk₁ : k < 1.33581614 := by unfold k; linarith
  have hs : Real.sqrt (v+2) = x+2 := by
    rw [show v+2 = (x+2)^2 by unfold v benchmarkV; ring, Real.sqrt_sq (by linarith)]
  have hw : tradeoff 2 (v,k) = k*x := by
    change k * Real.sqrt (v+2) - v = _
    rw [hs]; unfold k; ring
  have hbin : equalityParameter 2 (v,k) ∈ Ioo 0.2611435 0.2611445 := by
    have hd : 0 < x+2-k := by linarith
    unfold equalityParameter
    rw [hw]
    change k*x / (Real.sqrt (v+2)-k) ∈ _
    rw [hs, mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
    have h₀ : 1.33581613 * 0.1613959071 < k*x :=
      (mul_lt_mul_of_pos_right hk₀ (by norm_num : (0:ℝ) < 0.1613959071)).trans
        (mul_lt_mul_of_pos_left hx₀ (by linarith))
    have h₁ : k*x < 1.33581614 * 0.1613959072 :=
      (mul_lt_mul_of_pos_right hk₁ hx.1).trans (mul_lt_mul_of_pos_left hx₁ (by norm_num))
    constructor <;> linarith
  have hc : 0.3 < costaParameter 1 (v,k) := by
    change 0.3 < k/(1+(v-k^2)/1)
    rw [div_one, lt_div_iff₀ (by nlinarith : 0 < 1+(v-k^2))]
    nlinarith [sq_nonneg k]
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  unfold binningParameter
  rw [max_eq_left (by linarith [hbin.1]), min_eq_right (by linarith [hbin.2])]
  exact abs_lt.mpr ⟨by linarith [hbin.1],by linarith [hbin.2]⟩


run_cmd do
  for result in #[``benchmark_root_bracket, ``benchmark_parameters, ``comparison_denominator, ``comparison_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
