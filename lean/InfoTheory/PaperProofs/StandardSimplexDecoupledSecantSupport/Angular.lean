import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Angular integrals and the additive mean–difference separation for three cells. -/

namespace InfoTheory.PaperProofs.StandardSimplexDecoupledSecant

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable def arcIntegral (r : ℝ → ℝ) (p q : ℝ) : ℝ :=
  (1 / 4) * ∫ u in -p..p, ∫ v in -q..q, r (u - v)

noncomputable def triangleIntegral (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..s, (s - w) * r w

noncomputable def midpoint (p q : Fin 3 → ℝ) (i : Fin 3) : ℝ := (p i + q i) / 2

noncomputable def halfDifference (p q : Fin 3 → ℝ) (i : Fin 3) : ℝ := (p i - q i) / 2

noncomputable def centered (p : Fin 3 → ℝ) (i : Fin 3) : ℝ := p i - 1 / 3

noncomputable def normSq (p : Fin 3 → ℝ) : ℝ := ∑ i, (p i)^2

noncomputable def dot (p q : Fin 3 → ℝ) : ℝ := ∑ i, p i * q i

noncomputable def arcExcess (r : ℝ → ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  (∑ i, arcIntegral r (p i) (q i)) - 3 * arcIntegral r (1/3) (1/3)

noncomputable def meanFunctional (r : ℝ → ℝ) (m : Fin 3 → ℝ) : ℝ :=
  (1/2) * (∑ i, triangleIntegral r (2 * m i)) - (3/2) * triangleIntegral r (2/3)

noncomputable def differenceFunctional (r : ℝ → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (1/2) * ∑ i, triangleIntegral r (2 * |v i|)

noncomputable def differenceCoefficient (r : ℝ → ℝ) : ℝ :=
  2 * ∫ w in (0 : ℝ)..1, (1 - w) * r w

private noncomputable def primitive (r : ℝ → ℝ) (s : ℝ) : ℝ := ∫ w in (0 : ℝ)..s, r w

@[simp] theorem triangleIntegral_zero (r : ℝ → ℝ) : triangleIntegral r 0 = 0 := by
  simp [triangleIntegral]

private theorem triangleIntegral_hasDerivAt_of_integrable {r : ℝ → ℝ}
    (hr : ∀ a b, IntervalIntegrable r volume a b) (s : ℝ) :
    HasDerivAt (triangleIntegral r) (primitive r s) s := by
  let rem := fun t : ℝ => ∫ w in s..t, (t - w) * r w
  have hcontinuous (t : ℝ) : Continuous (fun w : ℝ => t - w) :=
    continuous_const.sub continuous_id
  have hdiff (t : ℝ) : triangleIntegral r t - triangleIntegral r s =
      (t - s) * primitive r s + rem t := by
    rw [triangleIntegral, triangleIntegral]
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      ((hr 0 s).continuousOn_mul (hcontinuous t).continuousOn)
      ((hr s t).continuousOn_mul (hcontinuous t).continuousOn)
    rw [← h₁]
    have he (w : ℝ) : (t - w) * r w = (s - w) * r w + (t - s) * r w := by ring
    have hsplit : (∫ w in (0 : ℝ)..s, (t - w) * r w) =
        (∫ w in (0 : ℝ)..s, (s - w) * r w) + (t - s) * primitive r s := by
      calc
        _ = ∫ w in (0 : ℝ)..s, ((s - w) * r w + (t - s) * r w) :=
          intervalIntegral.integral_congr (fun w _ => he w)
        _ = _ := by
          rw [intervalIntegral.integral_add ((hr 0 s).continuousOn_mul (hcontinuous s).continuousOn)
            ((hr 0 s).const_mul (t-s)), intervalIntegral.integral_const_mul]
          rfl
    rw [hsplit]
    unfold primitive rem
    ring
  have hbound (t : ℝ) : |rem t| ≤ |t - s| * |(∫ w in s..t, |r w|)| := by
    let f := fun w : ℝ => |t - s| * |r w|
    have hf : IntervalIntegrable f volume s t := by
      simpa only [f, Real.norm_eq_abs] using (hr s t).norm.const_mul |t - s|
    have hle : ∀ᵐ w ∂(volume.restrict (uIoc s t)), ‖(t - w) * r w‖ ≤ f w := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with w hw
      simp only [Real.norm_eq_abs, abs_mul, f]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rcases le_total s t with hst | hts
      · rw [uIoc_of_le hst] at hw
        rw [abs_of_nonneg (sub_nonneg.mpr hw.2), abs_of_nonneg (sub_nonneg.mpr hst)]
        linarith [hw.1]
      · rw [uIoc_comm, uIoc_of_le hts] at hw
        rw [abs_of_nonpos (by linarith [hw.1]), abs_of_nonpos (sub_nonpos.mpr hts)]
        linarith [hw.2]
    have h := intervalIntegral.norm_integral_le_abs_of_norm_le hle hf
    simpa only [rem, f, Real.norm_eq_abs, intervalIntegral.integral_const_mul, abs_mul, abs_abs] using h
  have hlim : Tendsto (fun t => rem t / (t-s)) (𝓝[≠] s) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc := intervalIntegral.continuous_primitive
      (f := fun w : ℝ => |r w|) (μ := volume) (fun a b => by simpa only [Real.norm_eq_abs] using (hr a b).norm) s
    have hz : Tendsto (fun t => |(∫ w in s..t, |r w|)|) (𝓝[≠] s) (𝓝 0) := by
      simpa using (hc.continuousAt (x := s).tendsto.mono_left nhdsWithin_le_nhds).abs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t - s ≠ 0 := sub_ne_zero.mpr ht
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr ht')]
    simpa only [mul_comm] using hbound t
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  have h := hlim.const_add (primitive r s)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - s ≠ 0 := sub_ne_zero.mpr ht
  rw [hdiff, add_div, mul_comm (t-s), mul_div_cancel_right₀ _ ht']

private theorem triangleIntegral_even {r : ℝ → ℝ} (hr : Function.Even r) :
    Function.Even (triangleIntegral r) := by
  intro s
  unfold triangleIntegral
  have h := intervalIntegral.integral_comp_neg (f := fun w => (-s - w) * r w) (a := 0) (b := s)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-s)] at h
  calc
    _ = -(∫ w in (0 : ℝ)..s, (-s - -w) * r (-w)) := by linarith only [h]
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro w _
      change -((-s - -w) * r (-w)) = (s - w) * r w
      rw [hr w]
      ring

/-- The scalar aligned-arc identity of Lemma 1 for locally integrable even kernels. -/
theorem arcIntegral_decouple {r : ℝ → ℝ} (hr : ∀ a b, IntervalIntegrable r volume a b) (heven : Function.Even r)
    (p q : ℝ) :
    arcIntegral r p q = (1 / 2) * (triangleIntegral r (p + q) - triangleIntegral r |p - q|) := by
  have hinner (u : ℝ) : (∫ v in -q..q, r (u - v)) = primitive r (u + q) - primitive r (u - q) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]
    unfold primitive
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hr 0 (u - q))
      (hr (u - q) (u + q))
    linarith only [h]
  have cm : Continuous (primitive r) := intervalIntegral.continuous_primitive hr 0
  have ht := triangleIntegral_even heven
  unfold arcIntegral
  simp_rw [hinner]
  have h₁ : Continuous (fun u => primitive r (u + q)) := cm.comp (continuous_id.add_const q)
  have h₂ : Continuous (fun u => primitive r (u - q)) := cm.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => triangleIntegral_hasDerivAt_of_integrable hr t)
    (cm.intervalIntegrable _ _), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => triangleIntegral_hasDerivAt_of_integrable hr t) (cm.intervalIntegrable _ _)]
  rw [show -p - q = -(p + q) by ring, ht, show -p + q = -(p - q) by ring, ht]
  have ha : triangleIntegral r |p - q| = triangleIntegral r (p - q) := by
    rcases le_total (0 : ℝ) (p - q) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ht]
  rw [ha]
  ring

/-- The three-cell mean/difference decomposition of Lemma 1. -/
theorem arcExcess_decouple {r : ℝ → ℝ} (hr : ∀ a b, IntervalIntegrable r volume a b) (heven : Function.Even r)
    (p q : Fin 3 → ℝ) :
    arcExcess r p q = meanFunctional r (midpoint p q) - differenceFunctional r (halfDifference p q) := by
  unfold arcExcess meanFunctional differenceFunctional midpoint halfDifference
  simp_rw [arcIntegral_decouple hr heven]
  rw [show (1/3 : ℝ) + 1/3 = 2/3 by norm_num]
  simp only [sub_self, abs_zero, triangleIntegral_zero, sub_zero,
    abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [show ∀ x y : ℝ, 2 * ((x + y) / 2) = x + y by intros; ring,
    show ∀ x : ℝ, 2 * (x / 2) = x by intro; ring]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem mean_diff_polarization (p q : Fin 3 → ℝ) :
    normSq (centered (midpoint p q)) =
      (normSq (centered p) + normSq (centered q) + 2 * dot (centered p) (centered q)) / 4 ∧
    normSq (halfDifference p q) =
      (normSq (centered p) + normSq (centered q) - 2 * dot (centered p) (centered q)) / 4 := by
  unfold normSq centered midpoint halfDifference dot
  simp only [Fin.sum_univ_three]
  constructor <;> ring

private theorem triangleIntegral_scaled {r : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0) :
    triangleIntegral r t = t ^ 2 * ∫ w in (0 : ℝ)..1, (1 - w) * r (w * t) := by
  have h := intervalIntegral.integral_comp_mul_right (fun w => (t - w) * r w)
    (a := 0) (b := 1) ht
  simp only [zero_mul, one_mul, smul_eq_mul] at h
  have he : (fun w => (t - w * t) * r (w*t)) = fun w => t * ((1 - w) * r (w*t)) := by
    ext w
    ring
  rw [he, intervalIntegral.integral_const_mul] at h
  unfold triangleIntegral
  calc
    _ = t * (t⁻¹ * ∫ w in (0 : ℝ)..t, (t - w) * r w) := by rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
    _ = _ := by rw [← h]; ring

/-- Lemma 2: the sharp lower bound for the half-difference functional. -/
theorem differenceFunctional_ge {r : ℝ → ℝ} (hr : AntitoneOn r (Icc 0 1))
    (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ 1/2) :
    differenceCoefficient r * normSq v ≤ differenceFunctional r v := by
  unfold differenceCoefficient normSq differenceFunctional
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let t := 2 * |v i|
  have ht₀ : 0 ≤ t := mul_nonneg (by norm_num) (abs_nonneg _)
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith [hv i]
  by_cases hz : v i = 0
  · simp [hz]
  have ht : t ≠ 0 := mul_ne_zero (by norm_num) (abs_ne_zero.mpr hz)
  have hI : IntervalIntegrable r volume 0 1 :=
    (by rwa [uIcc_of_le zero_le_one] : AntitoneOn r (uIcc 0 1)).intervalIntegrable
  have hR : AntitoneOn (fun w => r (w*t)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx y hy hxy
    exact hr ⟨mul_nonneg hx.1 ht₀, by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) ht₀]⟩
      ⟨mul_nonneg hy.1 ht₀, by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) ht₀]⟩
      (mul_le_mul_of_nonneg_right hxy ht₀)
  have hC : Continuous (fun w : ℝ => 1 - w) := continuous_const.sub continuous_id
  have hle := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
    (hI.continuousOn_mul hC.continuousOn) (hR.intervalIntegrable.continuousOn_mul hC.continuousOn)
    (fun w hw => mul_le_mul_of_nonneg_left
      (hr ⟨mul_nonneg hw.1 ht₀, by nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) ht₀]⟩ hw
        (by nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr ht₁)])) (sub_nonneg.mpr hw.2))
  change _ ≤ (1/2) * triangleIntegral r t
  rw [triangleIntegral_scaled ht]
  have he : t^2 = 4 * (v i)^2 := by dsimp [t]; rw [mul_pow, sq_abs]; norm_num
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hle (sq_nonneg (v i))
  linarith only [hh]

/-- Equality in Lemma 2 at the listed endpoints. -/
theorem differenceFunctional_eq_of_endpoints (r : ℝ → ℝ) (v : Fin 3 → ℝ)
    (hv : ∀ i, |v i| = 0 ∨ |v i| = 1/2) :
    differenceFunctional r v = differenceCoefficient r * normSq v := by
  unfold differenceFunctional differenceCoefficient normSq
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hv i with h | h
  · simp [abs_eq_zero.mp h]
  · have hv₂ : (v i)^2 = (1/2)^2 := by rw [← sq_abs, h]
    rw [hv₂, h, show (2 : ℝ) * (1/2) = 1 by norm_num]
    unfold triangleIntegral
    ring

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
