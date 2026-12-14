import InfoTheory.PaperProofs.StandardSimplexDecoupledSecantSupport.Pareto
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The trigonometric balance inequality on the actual normalized two-simplex. -/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Real Set

private theorem cosine_chord {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1/3) :
    1 - (3/2) * x ≤ cos (π * x) := by
  have hz : (0 : ℝ) ∈ Icc (-(π/2)) (π/2) := ⟨by linarith [pi_pos], by positivity⟩
  have ht : π/3 ∈ Icc (-(π/2)) (π/2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hc : ConcaveOn ℝ (Icc (-(π/2)) (π/2)) cos := strictConcaveOn_cos_Icc.concaveOn
  have h := hc.2 hz ht (show 0 ≤ 1 - 3*x by linarith) (show 0 ≤ 3*x by positivity)
    (show 1 - 3*x + 3*x = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, cos_zero, cos_pi_div_three] at h
  rw [show 3 * x * (π / 3) = π * x by ring] at h
  linarith

private theorem sinSq_three_of_small {x y z : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1/3)
    (hy₀ : 0 ≤ y) (hz₀ : 0 ≤ z) (hs : x + y + z = 1) :
    sin (π*x)^2 + sin (π*y)^2 + sin (π*z)^2 +
      (3/2)*((x-1/3)^2 + (y-1/3)^2 + (z-1/3)^2) ≤ 9/4 := by
  let u := (y-z)/2
  let c := cos (π*x)
  have hcu : (1/2 : ℝ) ≤ c := by
    rw [← cos_pi_div_three]
    exact antitoneOn_cos ⟨mul_nonneg pi_pos.le hx₀, by nlinarith [pi_pos]⟩
      ⟨by positivity, by linarith [pi_pos]⟩ (by nlinarith [mul_le_mul_of_nonneg_left hx₁ pi_pos.le])
  have hu : |u| ≤ 1/2 := by
    dsimp [u]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsin : 2 * |u| ≤ |sin (π*u)| := by
    have h := mul_abs_le_abs_sin (x := π*u) (by
      rw [abs_mul, abs_of_pos pi_pos]
      nlinarith only [mul_le_mul_of_nonneg_left hu pi_pos.le])
    rw [abs_mul, abs_of_pos pi_pos] at h
    have he : 2 / π * (π * |u|) = 2 * |u| := by field_simp [pi_ne_zero]
    rwa [he] at h
  have hsin₂ : 4 * u^2 ≤ sin (π*u)^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |u|) hsin 2
    rw [mul_pow, sq_abs, sq_abs] at hh
    norm_num at hh
    exact hh
  have ht : sin (π*y)^2 + sin (π*z)^2 = 1 + c * (1 - 2 * sin (π*u)^2) := by
    have h := cos_add_cos (2*(π*y)) (2*(π*z))
    have hyp : (2*(π*y)+2*(π*z))/2 = π-(π*x) := by linear_combination π * hs
    have hdiff : (2*(π*y)-2*(π*z))/2 = 2*(π*u) := by dsimp [u]; ring
    rw [hyp, hdiff, cos_pi_sub, cos_two_mul_eq_one_sub, cos_two_mul_eq_one_sub,
      cos_two_mul_eq_one_sub] at h
    dsimp [c]
    linarith only [h]
  have hnorm : (y-1/3)^2 + (z-1/3)^2 = (1/2)*(x-1/3)^2 + 2*u^2 := by
    dsimp [u]
    linear_combination ((y + z - x - 1/3)/2) * hs
  have htail : 3 * u^2 ≤ 2 * c * sin (π*u)^2 := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*c by linarith) (sq_nonneg (sin (π*u)))
    nlinarith only [h, hsin₂, sq_nonneg u]
  have hx : 0 ≤ (c - 1 + (3/2)*x) * (c - (3/2)*x) :=
    mul_nonneg (by dsimp [c]; linarith [cosine_chord hx₀ hx₁]) (by linarith)
  have hcore : 2 + c - c^2 + (9/4)*(x - 1/3)^2 ≤ 9/4 := by nlinarith only [hx]
  rw [add_assoc (sin (π*x)^2), ht, add_assoc ((x-1/3)^2), hnorm]
  have hcos : sin (π*x)^2 + c^2 = 1 := sin_sq_add_cos_sq _
  nlinarith only [hcore, hcos, htail]

/-- Lemma 4 in the trigonometric form, on normalized probability triples. -/
theorem trigonometric_balance (m : Fin 3 → ℝ) (hm : m ∈ stdSimplex ℝ (Fin 3)) :
    (∑ i, sin (π * m i)^2) + (3/2) * normSq (centered m) ≤ 9/4 := by
  have hn := hm.1
  have hsum := hm.2
  rw [Fin.sum_univ_three] at hsum
  unfold normSq centered
  simp only [Fin.sum_univ_three]
  by_cases h0 : m 0 ≤ 1/3
  · exact sinSq_three_of_small (hn 0) h0 (hn 1) (hn 2) hsum
  by_cases h1 : m 1 ≤ 1/3
  · have h := sinSq_three_of_small (hn 1) h1 (hn 0) (hn 2) (by linarith only [hsum])
    linarith only [h]
  · have h2 : m 2 ≤ 1/3 := by linarith only [hsum, lt_of_not_ge h0, lt_of_not_ge h1]
    have h := sinSq_three_of_small (hn 2) h2 (hn 0) (hn 1) (by linarith only [hsum])
    linarith only [h]

theorem triangleIntegral_cosine (s : ℝ) :
    triangleIntegral cosineKernel s = (1 - cos (π*s))/π^2 := by
  let c := fun w : ℝ => (s - w) * sin (π*w) / π - cos (π*w) / π^2
  have hd (w : ℝ) : HasDerivAt c ((s - w) * cosineKernel w) w := by
    have ha := (hasDerivAt_id w).const_mul π
    have hsin := (hasDerivAt_sin (π*w)).comp w ha
    have hcos := (hasDerivAt_cos (π*w)).comp w ha
    have h := ((((hasDerivAt_id w).const_sub s).mul hsin).div_const π).sub
      (hcos.div_const (π^2))
    convert h using 1
    · ext t
      rfl
    · simp only [cosineKernel, Function.comp_apply, id_eq]
      field_simp [pi_ne_zero]
      ring
  have hc : Continuous (fun w : ℝ => (s-w) * cosineKernel w) := by unfold cosineKernel; fun_prop
  rw [triangleIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hd w)
    (hc.intervalIntegrable _ _)]
  dsimp [c]
  simp only [sub_self, zero_mul, zero_div, mul_zero, cos_zero, sin_zero, sub_zero, zero_sub]
  ring

/-- The equivalent mean-functional form of Lemma 4. -/
theorem meanFunctional_cosine_le (m : Fin 3 → ℝ) (hm : m ∈ stdSimplex ℝ (Fin 3)) :
    meanFunctional cosineKernel m ≤ -(3 / (2 * π^2)) * normSq (centered m) := by
  have h := trigonometric_balance m hm
  have htri (t : ℝ) : triangleIntegral cosineKernel (2*t) = 2 * sin (π*t)^2 / π^2 := by
    rw [triangleIntegral_cosine, show π * (2 * t) = 2 * (π*t) by ring,
      cos_two_mul_eq_one_sub]
    ring
  unfold meanFunctional
  rw [show (2/3 : ℝ) = 2 * (1/3) by ring]
  simp_rw [htri]
  rw [show π * (1/3) = π / 3 by ring, sq_sin_pi_div_three]
  simp only [Fin.sum_univ_three, normSq, centered] at h ⊢
  field_simp [pi_ne_zero]
  nlinarith only [h, pi_pos]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.StandardSimplexDecoupledSecant
