import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BernsteinWeights
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! The cosine expansion for the shifted entropy polynomial approximation problem. -/

open Filter Real
open scoped Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The Bernstein approximation variable, written in cosine coordinates. -/
noncomputable def bernsteinCosinePoint (θ : ℝ) : ℝ := (1-cos θ)/2

private noncomputable def cosineLogRegularized (r θ : ℝ) : ℝ :=
  Real.log ‖1-(r : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)‖

private theorem hasSum_cosineLogRegularized {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => r^(n+1)*cos (((n : ℝ)+1)*θ)/((n : ℝ)+1))
      (-cosineLogRegularized r θ) := by
  let z := (r : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr] using hr₁
  have h := (Complex.hasSum_taylorSeries_neg_log' hz).mapL Complex.reCLM
  rw [show -cosineLogRegularized r θ = Complex.reCLM (-Complex.log (1-z)) by
    simp [cosineLogRegularized,z,Complex.log_re]]
  apply HasSum.congr_fun h
  intro n
  symm
  change Complex.re (z^(n+1)/(↑n+1)) = _
  unfold z
  rw [mul_pow, ← Complex.exp_nat_mul]
  have he : (↑(n+1) : ℂ)*((θ : ℂ)*Complex.I) =
      (((((n : ℝ)+1)*θ : ℝ) : ℂ))*Complex.I := by push_cast; ring
  rw [he, ← Complex.ofReal_pow]
  have hn : (↑n+1 : ℂ) = (((n : ℝ)+1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hn]
  calc
    _ = ((((r^(n+1)/((n : ℝ)+1) : ℝ) : ℂ)) *
        Complex.exp ((((n : ℝ)+1)*θ : ℝ)*Complex.I)).re := by
      push_cast
      congr 1
      rw [div_mul_eq_mul_div, mul_comm _ (Complex.exp _), mul_comm (Complex.exp _)]
    _ = _ := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, div_mul_eq_mul_div]

/-- The cosine-coordinate entropy target is the pointwise limit of Abel regularization. -/
theorem bernsteinCosineEntropy_regularization (θ : ℝ) :
    Tendsto (fun r : ℝ => (1-cos θ)*(cosineLogRegularized r θ-Real.log 2)) (𝓝 1)
      (𝓝 (bernsteinCosinePoint θ * Real.log (bernsteinCosinePoint θ))) := by
  let x := bernsteinCosinePoint θ
  have hcos : 1-cos θ = 2*x := by unfold x bernsteinCosinePoint; ring
  have hx0 : 0 ≤ x := by unfold x bernsteinCosinePoint; linarith [cos_le_one θ]
  by_cases hx : x = 0
  · simp [hcos, hx, x]
  let A := Complex.exp ((θ : ℂ)*Complex.I)
  have hnorm : ‖1-A‖^2 = 4*x := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [A, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
    dsimp [x,bernsteinCosinePoint]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hn : 0 < ‖1-A‖ := by
    have hp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    exact lt_of_le_of_ne (norm_nonneg _) (by intro hz; simp [← hz] at hnorm; linarith)
  have hlog : 2*(Real.log ‖1-A‖-Real.log 2) = Real.log x := by
    have he : x = (‖1-A‖/2)^2 := by nlinarith only [hnorm]
    rw [he, Real.log_pow, Real.log_div hn.ne' (by norm_num)]
    norm_num
  have hc : ContinuousAt (fun r : ℝ => ‖1-(r : ℂ)*A‖) 1 := by fun_prop
  have h := (hc.tendsto.log (by simpa using hn.ne')).sub_const (Real.log 2)
  change Tendsto (fun r : ℝ => (1-cos θ)*(Real.log ‖1-(r : ℂ)*A‖-Real.log 2)) (𝓝 1)
    (𝓝 (x*Real.log x))
  rw [hcos, ← hlog, show x*(2*(Real.log ‖1-A‖-Real.log 2)) =
      (2*x)*(Real.log ‖1-A‖-Real.log 2) by ring]
  simpa using h.const_mul (2*x)

private noncomputable def bernsteinAbelCoeff (r : ℝ) (j : ℕ) : ℝ :=
  r^(j+1)/(2*((j : ℝ)+1)) + r^(j+3)/(2*((j : ℝ)+3)) - r^(j+2)/((j : ℝ)+2)

private theorem summable_cosineGeom {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (θ q : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun j : ℕ => r^(j+m)*cos (((j : ℝ)+q)*θ)/((j : ℝ)+m)) := by
  have hs : Summable (fun j : ℕ => r^j) := summable_geometric_of_lt_one hr hr₁
  apply hs.of_norm_bounded
  intro j
  have hn : 1 ≤ (j : ℝ)+m := by
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hr, abs_of_nonneg (by linarith : 0 ≤ (j : ℝ)+m)]
  apply (div_le_iff₀ (by linarith : 0 < (j : ℝ)+m)).2
  calc
    _ ≤ r^(j+m) := mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    _ ≤ r^j := by
      rw [pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr hr₁.le)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hn

private theorem bernsteinEntropy_regularized_expand {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (θ : ℝ) :
    (1-cos θ)*(cosineLogRegularized r θ-Real.log 2) =
      (r/2-Real.log 2) + (Real.log 2-r+r^2/4)*cos θ +
        ∑' j : ℕ, bernsteinAbelCoeff r j*cos (((j : ℝ)+2)*θ) := by
  let S (j : ℕ) := r^(j+1)*cos (((j : ℝ)+1)*θ)/((j : ℝ)+1)
  let P (j : ℕ) := r^(j+1)*cos (((j : ℝ)+2)*θ)/((j : ℝ)+1)
  let M (j : ℕ) := r^(j+1)*cos ((j : ℝ)*θ)/((j : ℝ)+1)
  have hS : Summable S := (hasSum_cosineLogRegularized hr hr₁ θ).summable
  have hP : Summable P := by simpa [P] using summable_cosineGeom hr hr₁ θ 2 1 le_rfl
  have hM : Summable M := by simpa [M] using summable_cosineGeom hr hr₁ θ 0 1 le_rfl
  have hSM (j : ℕ) : cos θ*S j = (P j+M j)/2 := by
    have he : cos θ*cos (((j : ℝ)+1)*θ) =
        (cos (((j : ℝ)+2)*θ)+cos ((j : ℝ)*θ))/2 := by
      rw [show ((j : ℝ)+2)*θ = θ+((j : ℝ)+1)*θ by ring,
        show (j : ℝ)*θ = ((j : ℝ)+1)*θ-θ by ring, cos_add, cos_sub]
      ring
    dsimp [S,P,M]
    calc
      _ = r^(j+1)*(cos θ*cos (((j : ℝ)+1)*θ))/((j : ℝ)+1) := by ring
      _ = _ := by rw [he]; ring
  have hProd : cos θ*(∑' j, S j) = ((∑' j, P j)+(∑' j, M j))/2 := by
    rw [← tsum_mul_left, ← hP.tsum_add hM]
    simp_rw [hSM, div_eq_mul_inv]
    rw [tsum_mul_right]
  have hLS : cosineLogRegularized r θ = -(∑' j, S j) := by
    rw [(hasSum_cosineLogRegularized hr hr₁ θ).tsum_eq, neg_neg]
  have hSshift : (∑' j, S j) = r*cos θ + ∑' j : ℕ, S (j+1) := by
    rw [← hS.sum_add_tsum_nat_add 1]
    simp [S]
  have hMshift : (∑' j, M j) = r+r^2*cos θ/2 + ∑' j : ℕ, M (j+2) := by
    rw [← hM.sum_add_tsum_nat_add 2]
    norm_num [M, Finset.sum_range_succ]
  have hS₁ : Summable (fun j : ℕ => S (j+1)) := (summable_nat_add_iff 1).2 hS
  have hM₂ : Summable (fun j : ℕ => M (j+2)) := (summable_nat_add_iff 2).2 hM
  have hcoef (j : ℕ) :
      bernsteinAbelCoeff r j*cos (((j : ℝ)+2)*θ) = (P j+M (j+2))/2-S (j+1) := by
    dsimp [bernsteinAbelCoeff,P,M,S]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [hcoef, div_eq_mul_inv]
  rw [((hP.add hM₂).mul_right (2⁻¹ : ℝ)).tsum_sub hS₁, tsum_mul_right, hP.tsum_add hM₂]
  rw [hLS]
  calc
    _ = -(∑' j, S j) - Real.log 2 + cos θ*(∑' j, S j) + cos θ*Real.log 2 := by ring
    _ = _ := by rw [hProd, hSshift, hMshift]; ring

private theorem bernsteinAbelCoeff_eq (r : ℝ) (j : ℕ) :
    bernsteinAbelCoeff r j =
      let k : ℝ := (j : ℝ)+2
      r^(j+1)*((1-r)^2/(2*k)+(1-r^2)/(2*k*(k+1))+1/(k*(k^2-1))) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hk : 0 < ((j : ℝ)+2)^2-1 := by nlinarith
  dsimp [bernsteinAbelCoeff]
  rw [show j+3 = j+1+2 by omega, show j+2 = j+1+1 by omega, pow_add, pow_add, pow_one]
  field_simp [hk.ne']
  ring

private theorem geom_damped_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) :
    r^(j+1)*(1-r) ≤ 1/((j : ℝ)+2) := by
  have hle : ((j : ℝ)+2)*r^(j+1) ≤ ∑ i ∈ Finset.range (j+2), r^i := by
    rw [show ((j : ℝ)+2)*r^(j+1) = ∑ _i ∈ Finset.range (j+2), r^(j+1) by simp]
    apply Finset.sum_le_sum
    intro i hi
    have hle : i ≤ j+1 := by have := Finset.mem_range.mp hi; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    rw [hm, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hr _) (pow_le_one₀ hr hr')
  have h := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hr')
  rw [geom_sum_mul_neg] at h
  apply (le_div_iff₀ (by positivity : 0 < (j : ℝ)+2)).2
  nlinarith only [h, pow_nonneg hr (j+2)]

private theorem bernsteinAbelCoeff_abs_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) :
    |bernsteinAbelCoeff r j| ≤ 2/((j : ℝ)+2)^2 := by
  let k : ℝ := (j : ℝ)+2
  let R := r^(j+1)
  have hk : 2 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hk0 : 0 < k := by linarith
  have hk' : 0 < k^2-1 := by nlinarith
  have hR : 0 ≤ R := pow_nonneg hr _
  have hR' : R ≤ 1 := pow_le_one₀ hr hr'
  have hdamp : R*(1-r) ≤ 1/k := geom_damped_bound hr hr' j
  have hr2 : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hr hr')
  rw [bernsteinAbelCoeff_eq]
  change |R*((1-r)^2/(2*k)+(1-r^2)/(2*k*(k+1))+1/(k*(k^2-1)))| ≤ 2/k^2
  rw [abs_of_nonneg (by positivity)]
  have h₁ : R*(1-r)^2/(2*k) ≤ 1/(2*k^2) := by
    have hRr : 0 ≤ R*(1-r) := mul_nonneg hR (sub_nonneg.mpr hr')
    have h := mul_le_of_le_one_right hRr (show 1-r ≤ 1 by linarith)
    have hb : R*(1-r)^2 ≤ 1/k := by nlinarith only [h,hdamp]
    calc
      _ ≤ (1/k)/(2*k) := div_le_div_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  have h₂ : R*(1-r^2)/(2*k*(k+1)) ≤ 1/(2*k^2) := by
    have hb : R*(1-r^2) ≤ 1 := (mul_le_of_le_one_left hr2 hR').trans (by linarith [sq_nonneg r])
    calc
      _ ≤ 1/(2*k*(k+1)) := div_le_div_of_nonneg_right hb (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hk0.le])
  have h₃ : R/(k*(k^2-1)) ≤ 1/k^2 := by
    calc
      _ ≤ 1/(k*(k^2-1)) := div_le_div_of_nonneg_right hR' (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by have := mul_nonneg hk0.le (show 0 ≤ k^2-1-k by nlinarith); nlinarith only [this])
  calc
    _ = R*(1-r)^2/(2*k) + R*(1-r^2)/(2*k*(k+1)) + R/(k*(k^2-1)) := by ring
    _ ≤ 1/(2*k^2) + 1/(2*k^2) + 1/k^2 := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

private theorem bernsteinSeries_summable_majorant : Summable (fun j : ℕ => 2/((j : ℝ)+2)^2) := by
  have hp := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
  simpa [div_eq_mul_inv] using (((summable_nat_add_iff 2).2 hp).mul_left (2 : ℝ))

/-- Uniform absolute convergence of the actual high-frequency entropy cosine coefficients. -/
theorem bernsteinCosineEntropy_uniform_absolute :
    TendstoUniformly
      (fun N θ => ∑ j ∈ Finset.range N,
        cos (((j : ℝ)+2)*θ)/(((j : ℝ)+2)*(((j : ℝ)+2)^2-1)))
      (fun θ => ∑' j : ℕ, cos (((j : ℝ)+2)*θ)/(((j : ℝ)+2)*(((j : ℝ)+2)^2-1))) atTop ∧
    ∀ θ : ℝ, Summable (fun j : ℕ =>
      ‖cos (((j : ℝ)+2)*θ)/(((j : ℝ)+2)*(((j : ℝ)+2)^2-1))‖) := by
  have hb (j : ℕ) (θ : ℝ) :
      ‖cos (((j : ℝ)+2)*θ)/(((j : ℝ)+2)*(((j : ℝ)+2)^2-1))‖ ≤ 2/((j : ℝ)+2)^2 := by
    have hc := bernsteinAbelCoeff_abs_le (r := 1) zero_le_one le_rfl j
    have he : bernsteinAbelCoeff 1 j = 1/(((j : ℝ)+2)*(((j : ℝ)+2)^2-1)) := by
      rw [bernsteinAbelCoeff_eq]
      simp
    rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul]
    rw [he, one_div] at hc
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hc
  exact ⟨tendstoUniformly_tsum_nat bernsteinSeries_summable_majorant hb, fun θ =>
    bernsteinSeries_summable_majorant.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb j θ)⟩

/-- The exact cosine expansion of `x log x` under `x = (1 - cos θ)/2`. -/
theorem bernsteinCosineEntropy_expansion (θ : ℝ) :
    bernsteinCosinePoint θ * Real.log (bernsteinCosinePoint θ) =
      (1/2-Real.log 2)+(Real.log 2-3/4)*cos θ +
      ∑' j : ℕ, cos (((j : ℝ)+2)*θ)/(((j : ℝ)+2)*(((j : ℝ)+2)^2-1)) := by
  let F : Filter ℝ := 𝓝[<] 1
  let L := (1/2-Real.log 2)+(Real.log 2-3/4)*cos θ
  let g (j : ℕ) : ℝ := cos (((j : ℝ)+2)*θ)/(((j : ℝ)+2)*(((j : ℝ)+2)^2-1))
  have hcoef' (j : ℕ) : bernsteinAbelCoeff 1 j * cos (((j : ℝ)+2)*θ) = g j := by
    rw [bernsteinAbelCoeff_eq]
    simp [g, div_eq_mul_inv, mul_comm]
  have hterm (j : ℕ) : Tendsto (fun r => bernsteinAbelCoeff r j*cos (((j : ℝ)+2)*θ)) F (𝓝 (g j)) := by
    rw [← hcoef' j]
    have hc : Continuous (fun r => bernsteinAbelCoeff r j*cos (((j : ℝ)+2)*θ)) := by
      unfold bernsteinAbelCoeff
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun r => ∑' j : ℕ, bernsteinAbelCoeff r j*cos (((j : ℝ)+2)*θ))
      F (𝓝 (∑' j, g j)) := by
    apply tendsto_tsum_of_dominated_convergence bernsteinSeries_summable_majorant hterm
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr j
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (bernsteinAbelCoeff_abs_le hr.1.le hr.2.le j)
  have hL : Tendsto (fun r : ℝ => (r/2-Real.log 2)+(Real.log 2-r+r^2/4)*cos θ) F (𝓝 L) := by
    have hc : Continuous (fun r : ℝ => (r/2-Real.log 2)+(Real.log 2-r+r^2/4)*cos θ) := by fun_prop
    have h := hc.continuousAt (x := 1) |>.tendsto.mono_left (show F ≤ 𝓝 1 from nhdsWithin_le_nhds)
    convert h using 1
    congr 1
    dsimp [L]
    ring
  have hreg := (bernsteinCosineEntropy_regularization θ).mono_left (show F ≤ 𝓝 1 from nhdsWithin_le_nhds)
  apply tendsto_nhds_unique hreg
  apply (hL.add hsum).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
  exact (bernsteinEntropy_regularized_expand hr.1.le hr.2 θ).symm

run_cmd do
  for declaration in #[``bernsteinCosinePoint, ``bernsteinCosineEntropy_regularization,
      ``bernsteinCosineEntropy_expansion, ``bernsteinCosineEntropy_uniform_absolute] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
