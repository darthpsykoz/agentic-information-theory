import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SpectrumWindow
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalDerivatives
import Mathlib.Analysis.Analytic.Polynomial

open Filter Set Polynomial
open scoped Topology ContDiff

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Fixed rational endpoints, simultaneous accuracy through six derivatives. -/
theorem exists_computableSpectrum_Csix {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {L U : ℝ} (hL : 1 < L) (hU : L < U)
    (hgap : ∀ x, |x| ≤ L → f x = 0) (hsup : ∀ x, U < |x| → f x = 0) :
    ∃ l u : ℚ, 1 < (l:ℝ) ∧ (l:ℝ) < L ∧ U < (u:ℝ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ q : ℚ[X], ∀ j : ℕ, j ≤ 6 → ∀ x ∈ Icc (l:ℝ) u,
        |iteratedDeriv j (fun t => ((computableSpectrumPolynomial l u q).map
          (Rat.castHom ℝ)).eval t) x - iteratedDeriv j f x| < ε := by
  obtain ⟨l,u,hl,hl',hu,g,hg,hgl,_,he⟩ := spectrumWindow_quotient hf hL hU hgap hsup
  have hlu : l < u := by exact_mod_cast (hl'.trans (hU.trans hu))
  obtain ⟨C,hC,hb⟩ := spectrumWindow_bound l u
  refine ⟨l,u,hl,hl',hu,?_⟩
  intro ε hε
  obtain ⟨q,hq⟩ := exists_rat_polynomial_iteratedDeriv_Icc hlu g hg hgl 6 (div_pos hε hC)
  let p := q.map (Rat.castHom ℝ)
  have hp : ContDiff ℝ ∞ (fun x => p.eval x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p x (mem_univ _)).contDiffAt
  have h := hb _ _ hp hg _ (div_pos hε hC) hq
  rw [mul_div_cancel₀ _ hC.ne',he] at h
  refine ⟨q,?_⟩
  rw [spectrumWindow_eval]
  exact h


run_cmd do
  for result in #[``exists_computableSpectrum_Csix] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
