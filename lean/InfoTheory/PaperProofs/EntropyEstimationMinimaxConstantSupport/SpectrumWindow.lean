import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableSpectrum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Appendix B. The rational polynomial window and the smooth quotient
used to approximate a lower certificate in six derivatives. -/

open Filter Set Polynomial
open scoped Topology ContDiff

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

noncomputable def spectrumWindow (l u : ℚ) (x : ℝ) : ℝ :=
  (x-l)^6 * (x-u)^6

theorem spectrumWindow_smooth (l u : ℚ) : ContDiff ℝ ∞ (spectrumWindow l u) := by
  unfold spectrumWindow
  fun_prop

theorem spectrumWindow_eval (l u : ℚ) (q : ℚ[X]) :
    (fun x => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval x) =
      spectrumWindow l u * (fun x => (q.map (Rat.castHom ℝ)).eval x) := by
  funext x
  simp [computableSpectrumPolynomial, spectrumWindow]

/-- Choose rational endpoints in the gap and outside the support. Division
by the window is smooth because the target vanishes near both zeros. -/
theorem spectrumWindow_quotient {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {L U : ℝ} (hL : 1 < L) (_hU : L < U)
    (hgap : ∀ x, |x| ≤ L → f x = 0) (hsup : ∀ x, U < |x| → f x = 0) :
    ∃ l u : ℚ, 1 < (l:ℝ) ∧ (l:ℝ) < L ∧ U < (u:ℝ) ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (l:ℝ)] 0 ∧ g =ᶠ[𝓝 (u:ℝ)] 0 ∧
        spectrumWindow l u * g = f := by
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn hL
  obtain ⟨u,hu,_⟩ := exists_rat_btwn (show U < U+1 by linarith)
  let W := spectrumWindow l u
  let g := f / W
  have hz : ∀ x, W x = 0 → f =ᶠ[𝓝 x] 0 := by
    intro x hx
    simp [W, spectrumWindow, sub_eq_zero] at hx
    rcases hx with rfl | rfl
    · have h : |(l:ℝ)| < L := by rwa [abs_of_pos (by linarith : 0 < (l:ℝ))]
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact hgap y (le_of_lt hy)
    · filter_upwards [lt_mem_nhds hu] with y hy
      exact hsup y (lt_of_lt_of_le hy (le_abs_self y))
  have hg : ∀ x, W x = 0 → g =ᶠ[𝓝 x] 0 := by
    intro x hx
    filter_upwards [hz x hx] with y hy
    simp [g, hy]
  refine ⟨l,u,hl,hl',hu,g,?_,hg _ (by simp [W,spectrumWindow]),
    hg _ (by simp [W,spectrumWindow]),?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : W x = 0
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hg x hx)
    · exact hf.contDiffAt.div (spectrumWindow_smooth l u).contDiffAt hx
  · funext x
    by_cases hx : W x = 0
    · have hfx : f x = 0 := (hz x hx).eq_of_nhds
      change W x * g x = _
      simp [hx,hfx]
    · exact mul_div_cancel₀ _ hx


/-- A uniform bound on multiplication by the fixed polynomial in the
six-derivative norm. -/
theorem spectrumWindow_bound (l u : ℚ) :
    ∃ C > 0, ∀ (f g : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∀ ε : ℝ, 0 < ε →
        (∀ j : ℕ, j ≤ 6 → ∀ x ∈ Set.Icc (l:ℝ) u,
          |iteratedDeriv j f x - iteratedDeriv j g x| < ε) →
        ∀ j : ℕ, j ≤ 6 → ∀ x ∈ Set.Icc (l:ℝ) u,
          |iteratedDeriv j (spectrumWindow l u * f) x -
            iteratedDeriv j (spectrumWindow l u * g) x| < C * ε := by
  let W := spectrumWindow l u
  let b (j : ℕ) (x : ℝ) := ∑ i ∈ Finset.range (j+1),
    |(j.choose i : ℝ) * iteratedDeriv i W x|
  have hb (j : ℕ) : Continuous (b j) := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_const.mul
      ((spectrumWindow_smooth l u).continuous_iteratedDeriv i (by simp))).abs
  have hsum := continuous_finsetSum (Finset.range 7) (fun i _ => hb i)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (l:ℝ)) (b := (u:ℝ))).exists_bound_of_continuousOn
    hsum.continuousOn
  refine ⟨|M|+1,by positivity,?_⟩
  intro f g hf hg ε hε he j hj x hx
  have hbj : b j x < |M| + 1 := by
    apply lt_of_le_of_lt (Finset.single_le_sum (f := fun i => b i x)
      (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (show j < 7 by omega)))
    have h := hM x hx
    rw [Real.norm_eq_abs] at h
    exact ((le_abs_self _).trans h).trans_lt (by linarith [le_abs_self M])
  have hd : ContDiffAt ℝ j W x :=
    (spectrumWindow_smooth l u).contDiffAt.of_le (by simp)
  rw [iteratedDeriv_mul hd (hf.of_le (by simp)).contDiffAt,
    iteratedDeriv_mul hd (hg.of_le (by simp)).contDiffAt, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hbj hε)
  unfold b
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (he _ (by omega) x hx).le (abs_nonneg _)


run_cmd do
  for result in #[``spectrumWindow, ``spectrumWindow_smooth, ``spectrumWindow_eval, ``spectrumWindow_quotient, ``spectrumWindow_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
