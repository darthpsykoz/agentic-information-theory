import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Scalar
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The tradeoff parameter is strictly positive at every scalar maximizer. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem gaussianRate_hasDerivAt {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) :
    HasDerivAt (gaussianRate A) (1 / (2 * (A + x))) x := by
  unfold gaussianRate
  convert (((hasDerivAt_id x).div_const A).const_add 1 |>.log
    (by positivity : 1 + x / A ≠ 0)).div_const 2 using 1
  · funext y
    simp
  · have hAx : 0 < A + x := by positivity
    simp only [id_eq]
    field_simp [hA.ne', hAx.ne'] <;> ring

private theorem wiretapRate_hasDerivAt {A B x : ℝ} (hA : 0 < A) (hAB : A < B) (hx : 0 ≤ x) :
    HasDerivAt (wiretapRate A B) ((B - A) / (2 * (A + x) * (B + x))) x := by
  have hB := hA.trans hAB
  have hAx : 0 < A + x := by positivity
  have hBx : 0 < B + x := by positivity
  unfold wiretapRate
  convert (gaussianRate_hasDerivAt hA hx).sub (gaussianRate_hasDerivAt hB hx) using 1
  field_simp [hAx.ne', hBx.ne'] <;> ring

private theorem eventually_gt_at_right_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have hs := hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  filter_upwards [hs.eventually (lt_mem_nhds hd), self_mem_nhdsWithin (s := Ioi x)] with y hy hyx
  exact (slope_pos_iff_of_le (mem_Ioi.mp hyx).le).mp hy

private theorem tradeoff_at_right_pos {P Q B : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hB : 0 < B) :
    let x := (Real.sqrt Q + Real.sqrt P) ^ 2
    0 < tradeoff B (x, minCorrelation P Q x) := by
  dsimp only
  let u := Real.sqrt Q + Real.sqrt P
  have hu : 0 < u := add_pos (Real.sqrt_pos.2 hQ) (Real.sqrt_pos.2 hP)
  have hq : 0 < 2 * Real.sqrt Q := by positivity
  have hx : u ^ 2 + Q - P = (2 * Real.sqrt Q) * u := by
    dsimp [u]
    nlinarith [Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le]
  have hk : minCorrelation P Q (u ^ 2) = u := by
    rw [minCorrelation, hx, max_eq_left (mul_nonneg hq.le hu.le), mul_comm, mul_div_cancel_right₀ _ hq.ne']
  have hs := Real.sqrt_lt_sqrt (sq_nonneg u) (show u ^ 2 < u ^ 2 + B by linarith)
  rw [Real.sqrt_sq hu.le] at hs
  change 0 < minCorrelation P Q (u ^ 2) * Real.sqrt (u ^ 2 + B) - u ^ 2
  rw [hk]
  have h := mul_lt_mul_of_pos_left hs hu
  nlinarith

private theorem clipped_tradeoff {B P Q x : ℝ} (hQ : 0 < Q) :
    tradeoff B (x, minCorrelation P Q x) =
      max ((x + Q - P) / (2 * Real.sqrt Q) * Real.sqrt (x + B) - x) (-x) := by
  have hd : 0 < 2 * Real.sqrt Q := by positivity
  unfold tradeoff minCorrelation
  dsimp only
  by_cases h : 0 ≤ x + Q - P
  · rw [max_eq_left h, max_eq_left]
    linarith [mul_nonneg (div_nonneg h hd.le) (Real.sqrt_nonneg (x + B))]
  · have hn := le_of_not_ge h
    rw [max_eq_right hn, zero_div, zero_mul, zero_sub, max_eq_right]
    linarith [mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hn hd.le)
      (Real.sqrt_nonneg (x + B))]

/-- Corollary 1. The tradeoff parameter `w` is strictly positive at every
global maximizer of the manuscript's exact scalar objective. -/
theorem tradeoff_pos_of_maximizer {P Q A B x : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hAB : A < B)
    (hx : x ∈ momentInterval P Q)
    (hmax : IsMaxOn (fun y => phi A B (y, minCorrelation P Q y)) (momentInterval P Q) x) :
    0 < tradeoff B (x, minCorrelation P Q x) := by
  let w := fun y => tradeoff B (y, minCorrelation P Q y)
  let g := fun y : ℝ => (y + Q - P) / (2 * Real.sqrt Q) * Real.sqrt (y + B) - y
  let H := wiretapRate A B
  let ψ := fun y => phi A B (y, minCorrelation P Q y)
  let d := fun y => g y ^ 2 / (B / 2)
  change 0 < w x
  by_contra! hw
  have hB := hA.trans hAB
  have hx₀ : 0 ≤ x := (sq_nonneg _).trans hx.1
  have hgt : x < (Real.sqrt Q + Real.sqrt P) ^ 2 := by
    apply lt_of_le_of_ne hx.2
    intro he
    rw [he] at hw
    exact (not_lt_of_ge hw) (tradeoff_at_right_pos hP hQ hB)
  have hclip {y : ℝ} (hy : 0 ≤ y) : max (w y) 0 = max (g y) 0 := by
    change max (tradeoff B (y, minCorrelation P Q y)) 0 = _
    rw [clipped_tradeoff hQ, max_assoc, max_eq_right (neg_nonpos.mpr hy)]
  have hgx : g x ≤ 0 := by
    have h := hclip hx₀
    rw [max_eq_right hw] at h
    exact (le_max_left (g x) 0).trans_eq h.symm
  have hH₀ : H 0 = 0 := by simp [H, wiretapRate, gaussianRate]
  have hψx : ψ x = H x := by
    change (if w x ≤ A then H x - H (max (w x) 0 ^ 2 / (B - 2 * w x))
      else gaussianRate A (residual (x, minCorrelation P Q x))) = H x
    simp [hw.trans hA.le, max_eq_right hw, hH₀]
  have hwcont : Continuous w := by
    unfold w tradeoff minCorrelation
    fun_prop
  have hgcont : Continuous g := by
    unfold g
    fun_prop
  have hnear : ∀ᶠ y in 𝓝[>] x, y ∈ momentInterval P Q ∧ 0 ≤ y ∧ w y < A ∧ B / 2 ≤ B - 2 * w y := by
    have hwa := hwcont.continuousAt.eventually_lt (continuousAt_const (y := A)) (hw.trans_lt hA)
    have hwb := hwcont.continuousAt.eventually_lt (continuousAt_const (y := B / 4))
      (hw.trans_lt (by positivity))
    have ht : ∀ᶠ y in 𝓝[>] x, y < (Real.sqrt Q + Real.sqrt P) ^ 2 :=
      (gt_mem_nhds hgt).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (s := Ioi x), ht,
      hwa.filter_mono nhdsWithin_le_nhds, hwb.filter_mono nhdsWithin_le_nhds] with y hy hy' ha hb
    have hxy := (mem_Ioi.mp hy).le
    exact ⟨⟨hx.1.trans hxy, hy'.le⟩, hx₀.trans hxy, ha, by linarith⟩
  have hH' := wiretapRate_hasDerivAt hA hAB hx₀
  have hHpos : 0 < (B - A) / (2 * (A + x) * (B + x)) :=
    div_pos (sub_pos.mpr hAB) (by positivity)
  rcases hgx.lt_or_eq with hgneg | hgz
  · have hgn : ∀ᶠ y in 𝓝 x, g y < 0 :=
      hgcont.continuousAt.eventually_lt (continuousAt_const (y := (0 : ℝ))) hgneg
    have hgnear := hgn.filter_mono (nhdsWithin_le_nhds (s := Ioi x))
    obtain ⟨y, ⟨hy, hHy⟩, hgy⟩ := ((hnear.and (eventually_gt_at_right_of_hasDerivAt hH' hHpos)).and
      hgnear).exists
    have hy_eq : ψ y = H y := by
      change (if w y ≤ A then H y - H (max (w y) 0 ^ 2 / (B - 2 * w y))
        else gaussianRate A (residual (y, minCorrelation P Q y))) = H y
      simp [hy.2.2.1.le, hclip hy.2.1, max_eq_right hgy.le, hH₀]
    have hlt : ψ x < ψ y := by
      rw [hψx, hy_eq]
      exact hHy
    exact (not_lt_of_ge (hmax hy.1)) hlt
  · have hgdiff : DifferentiableAt ℝ g x := by
      have hs : DifferentiableAt ℝ (fun y : ℝ => Real.sqrt (y + B)) x :=
        ((differentiableAt_id (x := x)).add_const B).sqrt (by positivity : x + B ≠ 0)
      unfold g
      fun_prop
    have hdz : d x = 0 := by simp [d, hgz]
    have hd' : HasDerivAt d 0 x := by
      simpa [d, hgz] using (hgdiff.hasDerivAt.pow 2).div_const (B / 2)
    have hcomp : HasDerivAt (fun y => H (d y)) 0 x := by
      have hdiff := wiretapRate_hasDerivAt hA hAB (show 0 ≤ d x by rw [hdz])
      simpa only [Function.comp_def, mul_zero] using hdiff.comp x hd'
    let f := fun y => H y - H (d y)
    have hf' : HasDerivAt f ((B - A) / (2 * (A + x) * (B + x))) x := by
      change HasDerivAt (H - fun y => H (d y)) _ x
      simpa only [sub_zero] using hH'.sub hcomp
    obtain ⟨y, hy, hfy⟩ := (hnear.and (eventually_gt_at_right_of_hasDerivAt hf' hHpos)).exists
    have hdy : penalty B (y, minCorrelation P Q y) ≤ d y := by
      change max (w y) 0 ^ 2 / (B - 2 * w y) ≤ _
      rw [hclip hy.2.1]
      calc
        _ ≤ (max (g y) 0) ^ 2 / (B / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hy.2.2.2
        _ ≤ d y := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          by_cases h : 0 ≤ g y
          · rw [max_eq_left h]
          · rw [max_eq_right (le_of_not_ge h), zero_pow (by norm_num)]
            exact sq_nonneg _
    have hdyn : 0 ≤ penalty B (y, minCorrelation P Q y) :=
      div_nonneg (sq_nonneg _) ((by positivity : 0 ≤ B / 2).trans hy.2.2.2)
    have hφ : f y ≤ ψ y := by
      dsimp only [f, ψ]
      rw [phi, ite_eq_left (hy.2.2.1.le : w y ≤ A)]
      exact sub_le_sub_left (wiretapRate_mono hA hAB hdyn hdy) _
    have hfx : f x = ψ x := by simp [f, hdz, hH₀, hψx]
    rw [hfx] at hfy
    exact (not_lt_of_ge (hmax hy.1)) (hfy.trans_le hφ)

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
