import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.Truncations
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Increasing concave functions are tested by the gain truncations. The proof
uses finite, capped polygonal interpolants, then dominated convergence.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private noncomputable def gridSlope (f : ℝ → ℝ) (h : ℝ) (i : ℕ) : ℝ :=
  (f ((i + 1 : ℕ) * h) - f (i * h)) / h

private noncomputable def cappedLinear (f : ℝ → ℝ) (h : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, (gridSlope f h i - gridSlope f h (i+1)) *
    min s ((i+1 : ℕ) * h)) + gridSlope f h N * min s (N * h)

private theorem gridSlope_nonneg {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    {h : ℝ} (hh : 0 < h) (i : ℕ) :
    0 ≤ gridSlope f h i := by
  have hi : (i : ℝ) * h ≤ (i + 1 : ℕ) * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hh.le
  have h₀ : (i : ℝ) * h ∈ Ici 0 := mem_Ici.mpr (by positivity)
  have h₁ : ((i+1 : ℕ) : ℝ) * h ∈ Ici 0 := mem_Ici.mpr (by positivity)
  exact div_nonneg (sub_nonneg.mpr (hf h₀ h₁ hi)) hh.le

private theorem gridSlope_step_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    {h : ℝ} (hh : 0 < h) (i : ℕ) :
    gridSlope f h (i+1) ≤ gridSlope f h i := by
  have hxy : (i : ℝ) * h < (i + 1 : ℕ) * h :=
    mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hh
  have hyz : ((i+1 : ℕ) : ℝ) * h < ((i+1+1 : ℕ) : ℝ) * h :=
    mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self (i+1)) hh
  have h₁ : ((i+1 : ℕ) : ℝ) * h - (i : ℝ) * h = h := by push_cast; ring
  have h₂ : ((i+1+1 : ℕ) : ℝ) * h - ((i+1 : ℕ) : ℝ) * h = h := by push_cast; ring
  have he := hf.slope_anti_adjacent (by positivity : 0 ≤ (i : ℝ) * h)
    (by positivity : 0 ≤ ((i+1+1 : ℕ) : ℝ) * h) hxy hyz
  rw [h₁, h₂] at he
  simpa only [gridSlope, smul_eq_mul, div_eq_mul_inv, mul_comm] using he

private theorem measurable_cappedLinear (f : ℝ → ℝ) (h : ℝ) (N : ℕ) :
    Measurable (cappedLinear f h N) := by
  unfold cappedLinear
  fun_prop

private theorem cappedLinear_sum_differences (f : ℝ → ℝ) {h s : ℝ}
    (hs : 0 ≤ s) (N : ℕ) :
    cappedLinear f h N s = ∑ i ∈ Finset.range N, gridSlope f h i *
      (min s ((i+1 : ℕ) * h) - min s (i * h)) := by
  induction N with
  | zero => simp [cappedLinear, min_eq_right hs]
  | succ N ih =>
    unfold cappedLinear at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    ring

private theorem cappedLinear_monotone {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    (hconc : ConcaveOn ℝ (Ici 0) f) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    Monotone (cappedLinear f h N) := by
  intro s t hst
  unfold cappedLinear
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · exact mul_le_mul_of_nonneg_left (min_le_min_right _ hst)
      (sub_nonneg.mpr (gridSlope_step_le hconc hh i))
  · exact mul_le_mul_of_nonneg_left (min_le_min_right _ hst) (gridSlope_nonneg hf hh N)

private theorem cappedLinear_atGrid {f : ℝ → ℝ} (hf : f 0 = 0)
    {h : ℝ} (hh : 0 < h) {k N : ℕ} (hk : k ≤ N) :
    cappedLinear f h N ((k : ℝ) * h) = f (k * h) := by
  rw [cappedLinear_sum_differences f (by positivity)]
  let u (i : ℕ) := gridSlope f h i *
    (min ((k : ℝ) * h) ((i+1 : ℕ) * h) - min ((k : ℝ) * h) (i * h))
  have hu₀ (i : ℕ) (hi : k ≤ i) : u i = 0 := by
    have hi₀ : (k : ℝ) * h ≤ (i : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le
    have hi₁ : (k : ℝ) * h ≤ (i+1 : ℕ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hi.trans (Nat.le_succ i))) hh.le
    change gridSlope f h i * (min ((k : ℝ)*h) ((i+1 : ℕ)*h) - min ((k : ℝ)*h) (i*h)) = 0
    rw [min_eq_left hi₀, min_eq_left hi₁, sub_self, mul_zero]
  have hu₁ (i : ℕ) (hi : i < k) :
      u i = f ((i+1 : ℕ) * h) - f (i * h) := by
    have hi₁ : ((i+1 : ℕ) : ℝ) * h ≤ (k : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_iff.mpr hi)) hh.le
    have hi₀ : (i : ℝ) * h ≤ (k : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hh.le
    have he : ((i+1 : ℕ) : ℝ) * h - (i : ℝ) * h = h := by push_cast; ring
    change gridSlope f h i * (min ((k : ℝ)*h) ((i+1 : ℕ)*h) - min ((k : ℝ)*h) (i*h)) = _
    rw [min_eq_right hi₀, min_eq_right hi₁, he, gridSlope, div_mul_cancel₀ _ hh.ne']
  change (∑ i ∈ Finset.range N, u i) = _
  rw [← Finset.sum_subset (Finset.range_mono hk) (fun i _ hi => hu₀ i
    (Nat.le_of_not_gt (Finset.mem_range.not.mp hi)))]
  rw [Finset.sum_congr rfl (fun i hi => hu₁ i (Finset.mem_range.mp hi))]
  rw [Finset.sum_range_sub (fun i : ℕ => f (i * h))]
  simp [hf]

private theorem cappedLinear_bounds {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0))
    {C h s : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hLip : ∀ x y, 0 ≤ x → x ≤ y → f y - f x ≤ C * (y-x)) (hs : 0 ≤ s)
    (N : ℕ) : 0 ≤ cappedLinear f h N s ∧ cappedLinear f h N s ≤ C * s := by
  rw [cappedLinear_sum_differences f hs]
  have hd (i : ℕ) : 0 ≤ min s ((i+1 : ℕ) * h) - min s (i * h) :=
    sub_nonneg.mpr (min_le_min_left _ (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hh.le))
  have hS (i : ℕ) : gridSlope f h i ≤ C := by
    rw [gridSlope, div_le_iff₀ hh]
    have hx : (i : ℝ) * h ≤ (i+1 : ℕ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hh.le
    have he : ((i+1 : ℕ) : ℝ) * h - (i : ℝ) * h = h := by push_cast; ring
    simpa only [he] using hLip _ _ (by positivity) hx
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (gridSlope_nonneg hf hh i) (hd i)
  · refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hS i) (hd i))).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun i : ℕ => min s (i * h))]
    simp only [Nat.cast_zero, zero_mul, min_eq_right hs, sub_zero]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hC

private theorem cappedLinear_grid_tendsto {f : ℝ → ℝ} (hf₀ : f 0 = 0)
    (hf : MonotoneOn f (Ici 0)) (hconc : ConcaveOn ℝ (Ici 0) f)
    {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hLip : ∀ x y, 0 ≤ x → x ≤ y → f y - f x ≤ C * (y-x)) :
    Tendsto (fun n : ℕ => cappedLinear f (1 / ((n : ℝ)+1)) ((n+1)^2) s) atTop (𝓝 (f s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
    (eventually_gt_atTop s))] with n hn
  let h : ℝ := 1 / ((n : ℝ)+1)
  let N : ℕ := (n+1)^2
  have hh : 0 < h := by positivity
  let k := ⌊s / h⌋₊
  have hsh : 0 ≤ s / h := div_nonneg hs hh.le
  have hk₀ : (k : ℝ) * h ≤ s := (le_div_iff₀ hh).mp (Nat.floor_le hsh)
  have hk₁ : s < ((k+1 : ℕ) : ℝ) * h := by
    apply (div_lt_iff₀ hh).mp
    push_cast
    exact Nat.lt_floor_add_one _
  have hNh : (N : ℝ) * h = (n : ℝ) + 1 := by
    dsimp [N,h]
    push_cast
    field_simp <;> ring
  have hkN : k < N := (Nat.floor_lt hsh).mpr ((div_lt_iff₀ hh).mpr (by rw [hNh]; linarith))
  let x := (k : ℝ) * h
  let y := ((k+1 : ℕ) : ℝ) * h
  have hxy : y - x = h := by dsimp [x,y]; push_cast; ring
  have hstep := hLip x y (by positivity) (hk₀.trans hk₁.le)
  have hfs₀ := hf (show x ∈ Ici 0 from mem_Ici.mpr (by positivity)) hs hk₀
  have hfs₁ := hf hs (show y ∈ Ici 0 from mem_Ici.mpr (by positivity)) hk₁.le
  have hmon := cappedLinear_monotone hf hconc hh N
  have hr₀ : f x ≤ cappedLinear f h N s := by
    rw [← cappedLinear_atGrid hf₀ hh hkN.le]
    exact hmon hk₀
  have hr₁ : cappedLinear f h N s ≤ f y := by
    rw [← cappedLinear_atGrid hf₀ hh (Nat.succ_le_iff.mpr hkN)]
    exact hmon hk₁.le
  rw [Real.dist_eq, abs_le]
  change -(C*h) ≤ cappedLinear f h N s - f s ∧ cappedLinear f h N s - f s ≤ C*h
  rw [hxy] at hstep
  constructor <;> linarith

private theorem gainMin_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun s => min s a) μ := by
  refine (integrable_const a).mono' ((by fun_prop : Measurable (fun s : ℝ => min s a)).aestronglyMeasurable) ?_
  filter_upwards [hμ] with s hs
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_min hs ha), min_le_right]

private theorem integral_cappedLinear (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (f : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    (∫ s, cappedLinear f h N s ∂μ) =
      (∑ i ∈ Finset.range N, (gridSlope f h i - gridSlope f h (i+1)) *
        (∫ s, min s ((i+1 : ℕ) * h) ∂μ)) + gridSlope f h N * (∫ s, min s (N*h) ∂μ) := by
  have hi (i : ℕ) : Integrable (fun s => (gridSlope f h i - gridSlope f h (i+1)) *
      min s ((i+1 : ℕ) * h)) μ :=
    (gainMin_integrable μ hμ (by positivity)).const_mul _
  unfold cappedLinear
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i))
    ((gainMin_integrable μ hμ (by positivity)).const_mul _), integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul]

/-- The truncation order compares the expectations of every increasing,
concave Lipschitz function vanishing at zero, for gains with finite first moments. -/
theorem integral_le_of_gainTruncationOrder (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hμ₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hI₁ : Integrable id μ₁) (hI₂ : Integrable id μ₂)
    (hcmp : ∀ a > 0, (∫ s, min s a ∂μ₂) ≤ ∫ s, min s a ∂μ₁)
    {f : ℝ → ℝ} (hf₀ : f 0 = 0) (hf : MonotoneOn f (Ici 0))
    (hconc : ConcaveOn ℝ (Ici 0) f) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y, 0 ≤ x → x ≤ y → f y - f x ≤ C * (y-x)) :
    (∫ s, f s ∂μ₂) ≤ ∫ s, f s ∂μ₁ := by
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  let N (n : ℕ) : ℕ := (n+1)^2
  let G (n : ℕ) := cappedLinear f (h n) (N n)
  have hh (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hN (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  have hlim (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
      (hI : Integrable id μ) :
      Tendsto (fun n => ∫ s, G n s ∂μ) atTop (𝓝 (∫ s, f s ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => C*s)
      (fun n => (measurable_cappedLinear f (h n) (N n)).aestronglyMeasurable)
      (hI.const_mul C) (fun n => hμ.mono fun s hs => ?_)
      (hμ.mono fun s hs => cappedLinear_grid_tendsto hf₀ hf hconc hC hs hLip)
    obtain ⟨h₀,h₁⟩ := cappedLinear_bounds hf (hh n) hC hLip hs (N n)
    rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
  apply le_of_tendsto_of_tendsto' (hlim μ₂ hμ₂ hI₂) (hlim μ₁ hμ₁ hI₁)
  intro n
  dsimp only [G]
  rw [integral_cappedLinear μ₂ hμ₂ f (hh n).le, integral_cappedLinear μ₁ hμ₁ f (hh n).le]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · exact mul_le_mul_of_nonneg_left (hcmp _ (mul_pos (by positivity) (hh n)))
      (sub_nonneg.mpr (gridSlope_step_le hconc (hh n) i))
  · exact mul_le_mul_of_nonneg_left
      (hcmp _ (mul_pos (by exact_mod_cast hN n) (hh n))) (gridSlope_nonneg hf (hh n) (N n))

end InfoTheory.PaperProofs.FadingBcStochasticOrders
