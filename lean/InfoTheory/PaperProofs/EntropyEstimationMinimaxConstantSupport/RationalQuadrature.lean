import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Finite rational-grid estimates used to certify a strict majorant from sample values. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The stated error bound for left Riemann sums of a function with a known Lipschitz modulus. -/
theorem lipschitz_intervalIntegral_left_sum_error {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ K*|x-y|) :
    |(∫ x in a..b, f x)-((b-a)/(N : ℝ))*∑ i ∈ Finset.range N, f (a+(i : ℝ)*((b-a)/(N : ℝ)))| ≤
      K*(b-a)^2/(N : ℝ) := by
  let Δ := (b-a)/(N : ℝ)
  let x (i : ℕ) := a+(i : ℝ)*Δ
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hΔ : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hab) hN'.le
  have hstep (i : ℕ) : x (i+1)-x i = Δ := by unfold x; push_cast; ring
  have hxb (i : ℕ) (hi : i ≤ N) : x i ∈ Icc a b := by
    have hprod : (i : ℝ)*Δ ≤ (N : ℝ)*Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hΔ
    have he : (N : ℝ)*Δ = b-a := by unfold Δ; field_simp
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hΔ), by unfold x; linarith⟩
  have hle (i : ℕ) : x i ≤ x (i+1) := by linarith [hstep i]
  have hfi (i : ℕ) (hi : i < N) : IntervalIntegrable f volume (x i) (x (i+1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hle i)
    apply hf.mono
    intro z hz
    exact ⟨(hxb i hi.le).1.trans hz.1, hz.2.trans (hxb (i+1) hi).2⟩
  have hsum : (∫ z in a..b, f z) = ∑ i ∈ Finset.range N, ∫ z in x i..x (i+1), f z := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hfi]
    have h₀ : x 0 = a := by simp [x]
    have h₁ : x N = b := by unfold x Δ; field_simp; ring
    rw [h₀,h₁]
  have hcell (i : ℕ) (hi : i < N) :
      |(∫ z in x i..x (i+1), f z)-Δ*f (x i)| ≤ K*Δ^2 := by
    have hf' := hfi i hi
    have hc : IntervalIntegrable (fun _ : ℝ => f (x i)) volume (x i) (x (i+1)) :=
      continuous_const.intervalIntegrable _ _
    have hs : (∫ z in x i..x (i+1), f z-f (x i)) =
        (∫ z in x i..x (i+1), f z)-Δ*f (x i) := by
      rw [intervalIntegral.integral_sub hf' hc,intervalIntegral.integral_const,smul_eq_mul,hstep]
    rw [← hs]
    refine (intervalIntegral.abs_integral_le_integral_abs (hle i)).trans ?_
    have hBound : (∫ z in x i..x (i+1), |f z-f (x i)|) ≤ ∫ z in x i..x (i+1), K*Δ := by
      apply intervalIntegral.integral_mono_on (hle i) (hf'.sub hc).abs (continuous_const.intervalIntegrable _ _)
      intro z hz
      have hza : z ∈ Icc a b := ⟨(hxb i hi.le).1.trans hz.1, hz.2.trans (hxb (i+1) hi).2⟩
      have hh := hLip z hza (x i) (hxb i hi.le)
      have hdist : |z-x i| ≤ Δ := by rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2,hstep i]
      exact hh.trans (mul_le_mul_of_nonneg_left hdist hK)
    rw [intervalIntegral.integral_const,smul_eq_mul,hstep] at hBound
    exact hBound.trans_eq (by ring)
  change |(∫ z in a..b, f z)-Δ*∑ i ∈ Finset.range N, f (x i)| ≤ _
  rw [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range N, |(∫ z in x i..x (i+1), f z)-Δ*f (x i)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ Finset.range N, K*Δ^2 := Finset.sum_le_sum fun i hi => hcell i (Finset.mem_range.mp hi)
    _ = _ := by simp [Δ]; field_simp

/-- A finite set of samples with a certified covering radius proves the affine inequality. -/
theorem affine_majorant_of_finite_cover
    {ι : Type*} [Fintype ι] {Y K δ u v : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v)
    (f : ℝ → ℝ) (node upper : ι → ℚ)
    (hn : ∀ i, (node i : ℝ) ∈ Icc 0 Y)
    (hLip : ∀ x ∈ Icc 0 Y, ∀ y ∈ Icc 0 Y, |f x-f y| ≤ K*|x-y|)
    (hcover : ∀ y ∈ Icc 0 Y, ∃ i, |y-(node i : ℝ)| ≤ δ)
    (heval : ∀ i, |f (node i)| ≤ (upper i : ℝ))
    (hcheck : ∀ i, (upper i : ℝ)+(K+v)*δ ≤ u+v*(node i : ℝ)) :
    ∀ y ∈ Icc 0 Y, |f y| ≤ u+v*y := by
  intro y hy
  obtain ⟨i,hi⟩ := hcover y hy
  have h1 := (hLip y hy (node i) (hn i)).trans (mul_le_mul_of_nonneg_left hi hK)
  have h2 := heval i
  have h3 := mul_le_mul_of_nonneg_left ((abs_le.mp hi).1) hv
  have h4 := abs_add_le (f y-f (node i)) (f (node i))
  rw [sub_add_cancel] at h4
  linarith [hcheck i]

run_cmd do
  for declaration in #[``lipschitz_intervalIntegral_left_sum_error, ``affine_majorant_of_finite_cover] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
