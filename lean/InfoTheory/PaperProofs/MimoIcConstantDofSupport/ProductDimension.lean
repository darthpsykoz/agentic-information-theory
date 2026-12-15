import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LocalDimension
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Exact local dimension after combining independent Euclidean signals.
A Euclidean ball in the product lies between boxes of balls at radii
r/2 and r. The factor of two disappears in the logarithmic limit. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Filter MeasureTheory Set
open scoped Topology

variable {n m k : ℕ}

private theorem half_radius_limit (f : ℝ → ℝ) {a : ℝ}
    (h : Tendsto (fun r => f r / Real.log r) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r => f (r/2) / Real.log r) (𝓝[>] 0) (𝓝 a) := by
  have ht : Tendsto (fun r : ℝ => r/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (a := (0:ℝ)) (s := Ioi (0:ℝ)) (tendsto_id.div_const (2:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact half_pos (show 0 < r from hr)
  have hl := (tendsto_const_nhds (x := Real.log 2)).div_atBot Real.tendsto_log_nhdsGT_zero
  have hs := (h.comp ht).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hl)
  rw [sub_zero, mul_one] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hu
  change 0 < r at hr
  change r < 1 at hu
  have h₁ := (Real.log_neg hr hu).ne
  have h₂ := (Real.log_neg (half_pos hr) (show r / 2 < 1 by linarith)).ne
  change f (r / 2) / Real.log (r / 2) * (1 - Real.log 2 / Real.log r) = _
  field_simp
  rw [Real.log_div hr.ne' (by norm_num : (2:ℝ) ≠ 0)]


private theorem mass_positive (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (x : Fin n → ℝ) (hx : x ∈ μ.support) (r : ℝ) (hr : 0 < r) :
    0 < μ.real (dimensionBall x r) := by
  have h : dimensionBall x r ∈ 𝓝 x := by
    have hc : Continuous (fun y => realCoordinateDistance y x) := by
      unfold realCoordinateDistance
      fun_prop
    apply IsOpen.mem_nhds ((isOpen_Iio : IsOpen (Iio r)).preimage hc)
    change realCoordinateDistance x x < r
    simpa [realCoordinateDistance] using hr
  exact ENNReal.toReal_pos ((μ.mem_support_iff_forall x).mp hx _ h).ne' (measure_ne_top _ _)


private theorem distance_eq_zero_iff (x y : Fin n → ℝ) :
    realCoordinateDistance x y = 0 ↔ x = y := by
  unfold realCoordinateDistance
  rw [Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i)))
  · rintro rfl
    simp

private theorem product_mass_bounds (μ : Measure (Fin n → ℝ)) (ν : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) × (Fin m → ℝ) → Fin k → ℝ) (hf : Continuous f)
    (hd : ∀ p q, realCoordinateDistance (f p) (f q) ^ 2 =
      realCoordinateDistance p.1 q.1 ^ 2 + realCoordinateDistance p.2 q.2 ^ 2)
    (p : (Fin n → ℝ) × (Fin m → ℝ)) (r : ℝ) (hr : 0 < r) :
    let box := fun t => μ.real (dimensionBall p.1 t) * ν.real (dimensionBall p.2 t)
    let ball := ((μ.prod ν).map f).real (dimensionBall (f p) r)
    box (r/2) ≤ ball ∧ ball ≤ box r := by
  dsimp only
  rw [← measureReal_prod_prod, ← measureReal_prod_prod, measureReal_def (μ := Measure.map _ _),
    Measure.map_apply hf.measurable (dimensionBall_measurable _ _)]
  constructor
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro z ⟨h1,h2⟩
    change realCoordinateDistance z.1 p.1 < r/2 at h1
    change realCoordinateDistance z.2 p.2 < r/2 at h2
    change realCoordinateDistance (f z) (f p) < r
    have ha : 0 ≤ realCoordinateDistance z.1 p.1 := Real.sqrt_nonneg _
    have hb : 0 ≤ realCoordinateDistance z.2 p.2 := Real.sqrt_nonneg _
    nlinarith [hd z p]
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change realCoordinateDistance (f z) (f p) < r at hz
    have ha : 0 ≤ realCoordinateDistance (f z) (f p) := Real.sqrt_nonneg _
    change realCoordinateDistance z.1 p.1 < r ∧ realCoordinateDistance z.2 p.2 < r
    constructor <;> nlinarith [hd z p, sq_nonneg (realCoordinateDistance z.1 p.1),
      sq_nonneg (realCoordinateDistance z.2 p.2)]


theorem exact_dimension_pair (μ : Measure (Fin n → ℝ)) (ν : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) × (Fin m → ℝ) → Fin k → ℝ) (hf : Continuous f)
    (hd : ∀ p q, realCoordinateDistance (f p) (f q) ^ 2 =
      realCoordinateDistance p.1 q.1 ^ 2 + realCoordinateDistance p.2 q.2 ^ 2)
    {a b : ℝ} (hμ : IsExactDimensional μ a) (hν : IsExactDimensional ν b) :
    IsExactDimensional ((μ.prod ν).map f) (a+b) := by
  have hi : Function.Injective f := by
    intro p q he
    have hz := hd p q
    rw [he, (distance_eq_zero_iff _ _).mpr rfl] at hz
    exact Prod.ext ((distance_eq_zero_iff _ _).mp (by nlinarith [sq_nonneg (realCoordinateDistance p.2 q.2)]))
      ((distance_eq_zero_iff _ _).mp (by nlinarith [sq_nonneg (realCoordinateDistance p.1 q.1)]))
  unfold IsExactDimensional
  rw [(hf.measurableEmbedding hi).ae_map_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
    Measure.quasiMeasurePreserving_snd.ae hν, Measure.quasiMeasurePreserving_fst.ae μ.support_mem_ae,
    Measure.quasiMeasurePreserving_snd.ae ν.support_mem_ae] with p hx hy hs ht
  let box := fun t => μ.real (dimensionBall p.1 t) * ν.real (dimensionBall p.2 t)
  have hbox (r : ℝ) (hr : 0 < r) : 0 < box r :=
    mul_pos (mass_positive μ p.1 hs r hr) (mass_positive ν p.2 ht r hr)

  have hlim : Tendsto (fun r => Real.log (box r) / Real.log r) (𝓝[>] 0) (𝓝 (a+b)) := by
    apply (hx.add hy).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp only [box, Function.comp_apply]
    rw [Real.log_mul (mass_positive μ p.1 hs r hr).ne' (mass_positive ν p.2 ht r hr).ne', add_div]
    rfl
  have hw := half_radius_limit (fun r => Real.log (box r)) hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hw ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hu
    have h := product_mass_bounds μ ν f hf hd p r hr
    exact div_le_div_of_nonpos_of_le (Real.log_neg hr hu).le
      (Real.log_le_log (lt_of_lt_of_le (hbox _ (half_pos hr)) h.1) h.2)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hu
    have h := product_mass_bounds μ ν f hf hd p r hr
    exact div_le_div_of_nonpos_of_le (Real.log_neg hr hu).le
      (Real.log_le_log (hbox _ (half_pos hr)) h.1)


run_cmd do
  for result in #[``exact_dimension_pair] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
