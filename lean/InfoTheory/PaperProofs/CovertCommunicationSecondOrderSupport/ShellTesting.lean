import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.BinaryApproximation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceCDF

/-! The uniform shell testing estimates for the permutation key in Theorem 2(1). -/

open InfoTheory InfoTheory.Bridge Real Finset Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder (stdNormalCDF gaussQinv)

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u

variable {Ω : Type*} [Fintype Ω] {Z : Type u} [Fintype Z]

/-- Changing the alternative changes the total variation by at most its own TV cost. -/
theorem finiteTV_change_alternative (N F G : ProbDist Ω) :
    |finiteTV F.pmf N.pmf - finiteTV G.pmf N.pmf| ≤ finiteTV F.pmf G.pmf := by
  unfold finiteTV
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  simpa only [sub_sub_sub_cancel_right] using
    abs_abs_sub_abs_le_abs_sub (F.pmf z - N.pmf z) (G.pmf z - N.pmf z)

private theorem beta_transfer (N F G : ProbDist Ω) {α : ℝ} (hα : 0 ≤ α) :
    randomizedBeta α N G - finiteTV F.pmf G.pmf ≤ randomizedBeta α N F := by
  apply le_csInf
  · exact ⟨1, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using hα,
      by simp [F.sum_one]⟩
  rintro _ ⟨ψ, hψ, hsize, rfl⟩
  have hG : randomizedBeta α N G ≤ ∑ z, (1 - ψ z) * G.pmf z := by
    unfold randomizedBeta
    refine csInf_le ?_ ?_
    swap
    · exact ⟨ψ, hψ, hsize, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨φ, hφ, _, rfl⟩
    exact sum_nonneg fun z _ => mul_nonneg (sub_nonneg.mpr (hφ z).2) (G.nonneg z)
  have h := randomizedTest_power_excess_le F G ψ (fun z => (hψ z).1) (fun z => (hψ z).2)
    zero_le_one (le_refl _)
  simp only [one_mul, sub_self, mul_zero, zero_add, ← finiteTV_eq_null_shortfall] at h
  simp only [sub_mul, one_mul, sum_sub_distrib, F.sum_one, G.sum_one] at hG ⊢
  linarith only [h, hG]

/-- The optimal randomized missed-detection probability is 1-Lipschitz in the
alternative, since the false-alarm constraint uses only the fixed null law. -/
theorem randomizedBeta_change_alternative (N F G : ProbDist Ω) {α : ℝ} (hα : 0 ≤ α) :
    |randomizedBeta α N F - randomizedBeta α N G| ≤ finiteTV F.pmf G.pmf := by
  have hsym : finiteTV G.pmf F.pmf = finiteTV F.pmf G.pmf := by
    unfold finiteTV
    congr 1
    exact sum_congr rfl fun z _ => abs_sub_comm _ _
  have h := beta_transfer N G F hα
  rw [hsym] at h
  exact abs_le.mpr ⟨by linarith only [beta_transfer N F G hα], by linarith only [h]⟩

theorem shell_reference_tv (Q₀ Q₁ : ProbDist Z) (h₀ : ∀ z, 0 < Q₀.pmf z)
    {C : ℝ} {n w : ℕ} (hn : 0 < n) (hw : w ≤ n) (hc : (w : ℝ) ≤ C * √n)
    (hs : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1/2) :
    let F := binaryShell Q₀ Q₁ hw
    let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) h₀ n (fun _ => w) hs) n
    let χ := chiSqDivergence Q₁ Q₀
    finiteTV F.pmf G.pmf ≤ (√(4 * χ^2 * exp (4*χ*C^2)) * C / 2) / √n := by
  intro F G χ
  obtain ⟨h₂, _, htv⟩ := binary_shell_l2 Q₀ Q₁ h₀ hn hw hc hs
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt := Real.sqrt_pos.mpr hn'
  have h := Real.sqrt_le_sqrt h₂
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h
  have hq : (w : ℝ) / n ≤ C / √n := by
    refine (div_le_div_of_nonneg_right hc hn'.le).trans_eq ?_
    rw [div_eq_div_iff hn'.ne' hsqrt.ne', mul_assoc, Real.mul_self_sqrt hn'.le]
  refine htv.trans ((div_le_div_of_nonneg_right ((le_abs_self _).trans h)
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
  rw [div_right_comm _ 2 (√n), mul_div_assoc _ C (√n)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 2)

/-- Two-sided Gaussian approximation for the actual constant-weight output.
The error is uniform even when the positive binary radius tends to zero. -/
theorem binaryShell_testing_error (hBE : PetrovBerryEsseenFiniteIID.{u})
    (Q₀ Q₁ : ProbDist Z) (h₀ : ∀ z, 0 < Q₀.pmf z) (hχ : 0 < chiSqDivergence Q₁ Q₀)
    {C α : ℝ} (hC : 0 < C) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, ∀ hw : w ≤ n, 0 < w → (w : ℝ) ≤ C * √n →
      let r := (w : ℝ) * √(chiSqDivergence Q₁ Q₀ / n)
      let N := iidDist Q₀ n
      let F := binaryShell Q₀ Q₁ hw
      |finiteTV F.pmf N.pmf - (2 * stdNormalCDF (r/2) - 1)| ≤ L / √n ∧
      |randomizedBeta α N F - stdNormalCDF (gaussQinv α - r)| ≤ L / √n := by
  let χ := chiSqDivergence Q₁ Q₀
  let B := √(4 * χ^2 * exp (4*χ*C^2)) * C / 2
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨K, hK, n₀, hn₀, htest⟩ := referenceTesting_uniform hBE Q₀ (fun _ : Unit => Q₁)
    h₀ (mul_pos hC (Real.sqrt_pos.mpr hχ)) hα₀ hα₁
  refine ⟨B + K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn w hw hw' hc
  intro r N F
  have hn' := hn₀.trans_le hn
  have hsqrt : 0 < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn')
  have hr : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) = r := by
    simpa [r, referenceRadius, Fin.sum_univ_one] using referenceRadius_binary Q₀ Q₁ h₀ n w
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ C * √χ := by
    unfold r
    rw [Real.sqrt_div hχ.le, ← mul_div_assoc, div_le_iff₀ hsqrt, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  have href := htest n hn (fun _ => w)
  dsimp only at href
  rw [hr] at href
  obtain ⟨hs, htv, hmd, _⟩ := href hr₀ hr₁
  let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) h₀ n (fun _ => w) hs) n
  have hfg : finiteTV F.pmf G.pmf ≤ B / √n := shell_reference_tv Q₀ Q₁ h₀ hn' hw hc hs
  rw [add_div]
  exact ⟨(abs_sub_le _ (finiteTV G.pmf N.pmf) _).trans
      (add_le_add ((finiteTV_change_alternative N F G).trans hfg) htv),
    (abs_sub_le _ (randomizedBeta α N G) _).trans
      (add_le_add ((randomizedBeta_change_alternative N F G hα₀.le).trans hfg) hmd)⟩

/-- The two directions needed for unrestricted-key TV and MD achievability. -/
theorem binaryShell_testing_uniform (hBE : PetrovBerryEsseenFiniteIID.{u})
    (Q₀ Q₁ : ProbDist Z) (h₀ : ∀ z, 0 < Q₀.pmf z) (hχ : 0 < chiSqDivergence Q₁ Q₀)
    {C α : ℝ} (hC : 0 < C) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, ∀ hw : w ≤ n, 0 < w → (w : ℝ) ≤ C * √n →
      let r := (w : ℝ) * √(chiSqDivergence Q₁ Q₀ / n)
      let N := iidDist Q₀ n
      let F := binaryShell Q₀ Q₁ hw
      finiteTV F.pmf N.pmf ≤ 2 * stdNormalCDF (r/2) - 1 + L / √n ∧
      stdNormalCDF (gaussQinv α - r) - L / √n ≤ randomizedBeta α N F := by
  obtain ⟨L, hL, h⟩ := binaryShell_testing_error hBE Q₀ Q₁ h₀ hχ hC hα₀ hα₁
  refine ⟨L, hL, ?_⟩
  filter_upwards [h] with n hn w hw hw' hc
  obtain ⟨htv, hmd⟩ := hn w hw hw' hc
  intro r N F
  exact ⟨by linarith only [(abs_le.mp htv).2], by linarith only [(abs_le.mp hmd).1]⟩

run_cmd do
  for result in #[``shell_reference_tv, ``finiteTV_change_alternative, ``randomizedBeta_change_alternative,
      ``binaryShell_testing_error, ``binaryShell_testing_uniform] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
