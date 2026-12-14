import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.NormalMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The piecewise Gaussian–exponential dual objective in Theorem 4. -/

namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau

open Filter MeasureTheory Set
open scoped Topology

noncomputable def leftConstant (δ w : ℝ) : ℝ :=
  -Real.log (1 - w) + Real.log (normalCdf δ) + Real.log (2 * Real.pi) / 2

noncomputable def rightConstant (δ rate w : ℝ) : ℝ := -Real.log (w * rate) - rate * δ

noncomputable def normalEntropy : ℝ := Real.log (2 * Real.pi) / 2 + 1 / 2

/-- The objective after evaluating the truncated Gaussian moments in Theorem 4. -/
noncomputable def closedDualObjective (E δ rate w x : ℝ) : ℝ :=
  -normalEntropy + rightConstant δ rate w + rate * E +
    normalCdf (δ - x) * (leftConstant δ w - rightConstant δ rate w + 1 / 2 + x ^ 2 / 2 - rate * x) +
    normalPdf (δ - x) * (rate - (x + δ) / 2)

noncomputable def gaussianExponentialDensity (δ rate w y : ℝ) : ℝ :=
  if y < δ then (1 - w) * normalPdf y / normalCdf δ
  else w * rate * Real.exp (-rate * (y - δ))

noncomputable def densityJump (δ rate w : ℝ) : ℝ :=
  1 + Real.log ((w * rate) / ((1 - w) * normalPdf δ / normalCdf δ))

private theorem normalPdf_log (z : ℝ) :
    Real.log (normalPdf z) = -(Real.log (2 * Real.pi) / 2) - z ^ 2 / 2 := by
  rw [normalPdf_formula, Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
    (Real.exp_ne_zero _), Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

private theorem densityJump_eq (δ : ℝ) {rate w : ℝ} (hrate : 0 < rate) (hw : 0 < w) (hw₁ : w < 1) :
    densityJump δ rate w = leftConstant δ w - rightConstant δ rate w + 1 - rate * δ + δ ^ 2 / 2 := by
  have h₁ : 0 < 1 - w := sub_pos.mpr hw₁
  unfold densityJump leftConstant rightConstant
  rw [Real.log_div (mul_pos hw hrate).ne' (div_pos (mul_pos h₁ (normalPdf_pos δ))
      (normalCdf_pos δ)).ne',
    Real.log_div (mul_pos h₁ (normalPdf_pos δ)).ne' (normalCdf_pos δ).ne',
    Real.log_mul h₁.ne' (normalPdf_pos δ).ne', normalPdf_log]
  ring

/-- The exact derivative cancellation in the moment formula of Theorem 4(1). -/
theorem hasDerivAt_closedDualObjective (E δ x : ℝ) {rate w : ℝ}
    (hrate : 0 < rate) (hw : 0 < w) (hw₁ : w < 1) :
    HasDerivAt (closedDualObjective E δ rate w)
      (normalCdf (δ - x) * (x - rate) - densityJump δ rate w * normalPdf (δ - x)) x := by
  have hsub : HasDerivAt (fun t : ℝ => δ - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub δ
  have hΦ := (hasDerivAt_normalCdf (δ - x)).comp x hsub
  have hφ := (hasDerivAt_normalPdf (δ - x)).comp x hsub
  have hc := hasDerivAt_const x (-normalEntropy + rightConstant δ rate w + rate * E)
  have hp : HasDerivAt (fun t => leftConstant δ w - rightConstant δ rate w + 1 / 2 + t ^ 2 / 2 - rate * t)
      (x - rate) x := by
    convert ((((hasDerivAt_id x).pow 2).div_const 2).const_add
      (leftConstant δ w - rightConstant δ rate w + 1/2)).sub ((hasDerivAt_id x).const_mul rate) using 1
    · ext t
      simp only [Pi.sub_apply, Pi.pow_apply, id]
    · norm_num [id]
  have hq : HasDerivAt (fun t => rate - (t + δ) / 2) (-(1 / 2)) x :=
    (((hasDerivAt_id x).add_const δ).div_const 2).const_sub rate
  convert (hc.add (hΦ.mul hp)).add (hφ.mul hq) using 1
  · ext t
    rfl
  · rw [densityJump_eq δ hrate hw hw₁]
    simp only [Function.comp_apply]
    ring

/-- The divergence dual objective, expressed in the standard-noise coordinate `z`. -/
noncomputable def dualObjective (E δ rate w x : ℝ) : ℝ :=
  (∫ z, Real.log (normalPdf z / gaussianExponentialDensity δ rate w (x + z)) * normalPdf z) -
    rate * (x - E)

private theorem neg_log_density (δ z : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w)
    (hw₁ : w < 1) :
    -Real.log (gaussianExponentialDensity δ rate w z) =
      if z < δ then leftConstant δ w + z ^ 2 / 2 else rightConstant δ rate w + rate * z := by
  have h₁ : 0 < 1 - w := sub_pos.mpr hw₁
  by_cases hz : z < δ
  · simp only [gaussianExponentialDensity, ite_eq_left hz, leftConstant]
    rw [Real.log_div (mul_pos h₁ (normalPdf_pos z)).ne' (normalCdf_pos δ).ne',
      Real.log_mul h₁.ne' (normalPdf_pos z).ne', normalPdf_log]
    ring
  · simp only [gaussianExponentialDensity, ite_eq_right hz, rightConstant]
    rw [Real.log_mul (mul_pos hw hr).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring

private theorem density_pos (δ z : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w)
    (hw₁ : w < 1) : 0 < gaussianExponentialDensity δ rate w z := by
  unfold gaussianExponentialDensity
  split
  · exact div_pos (mul_pos (sub_pos.mpr hw₁) (normalPdf_pos z)) (normalCdf_pos δ)
  · positivity

/-- The two pieces of the dual density have masses `1-w` and `w`. -/
theorem integral_gaussianExponentialDensity (δ : ℝ) {rate w : ℝ} (hr : 0 < rate) :
    ∫ y, gaussianExponentialDensity δ rate w y = 1 := by
  let f := fun y : ℝ => ((1 - w) / normalCdf δ) * normalPdf y
  let q := fun y : ℝ => (w * rate * Real.exp (rate * δ)) * Real.exp (-rate * y)
  have hf : IntegrableOn f (Iio δ) := (integrable_normalPdf.const_mul _).integrableOn
  have hq : IntegrableOn q (Ici δ) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) δ).const_mul _)
  have hp : gaussianExponentialDensity δ rate w = (Iio δ).piecewise f q := by
    ext y
    by_cases hy : y ∈ Iio δ
    · rw [Set.piecewise_eq_of_mem _ _ _ hy]
      simp only [gaussianExponentialDensity, ite_eq_left (show y < δ from hy), f]
      ring
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy]
      simp only [gaussianExponentialDensity, ite_eq_right (show ¬ y < δ from hy), q]
      rw [show -rate * (y - δ) = rate * δ + (-rate * y) by ring, Real.exp_add]
      ring
  rw [hp, integral_piecewise measurableSet_Iio hf (by simpa only [compl_Iio] using hq), compl_Iio]
  unfold f q
  rw [← integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr) δ]
  change (1 - w) / normalCdf δ * normalCdf δ +
    w * rate * Real.exp (rate * δ) * (-Real.exp (-rate * δ) / -rate) = 1
  rw [neg_mul, Real.exp_neg]
  field_simp [(normalCdf_pos δ).ne', hr.ne', Real.exp_ne_zero _]
  ring

/-- The divergence integral is exactly the closed moment expression used in Theorem 4(1). -/
theorem dualObjective_eq_closed (E δ x : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w)
    (hw₁ : w < 1) : dualObjective E δ rate w x = closedDualObjective E δ rate w x := by
  let a := δ - x
  let A := leftConstant δ w + x ^ 2 / 2 - rightConstant δ rate w - rate * x
  let B := x - rate
  let C := (1 / 2 : ℝ)
  let b := -Real.log (2 * Real.pi) / 2 + rightConstant δ rate w + rate * x
  let base := fun z : ℝ => (b + rate * z + (-1 / 2) * z ^ 2) * normalPdf z
  let correction := fun z : ℝ => (A + B * z + C * z ^ 2) * normalPdf z
  have he (z : ℝ) :
      Real.log (normalPdf z / gaussianExponentialDensity δ rate w (x + z)) * normalPdf z =
        base z + (Iio a).indicator correction z := by
    rw [Real.log_div (normalPdf_pos z).ne' (density_pos δ (x + z) hr hw hw₁).ne']
    rw [sub_eq_add_neg, normalPdf_log, neg_log_density δ (x + z) hr hw hw₁]
    by_cases hz : z < a
    · have hz' : x + z < δ := by dsimp [a] at hz; linarith
      simp only [ite_eq_left hz', Set.indicator_of_mem (show z ∈ Iio a from hz), base, correction, A, B, C, b]
      ring
    · have hz' : ¬ x + z < δ := by dsimp [a] at hz; exact fun h => hz (by linarith)
      simp only [ite_eq_right hz', Set.indicator_of_notMem (show z ∉ Iio a from hz), base, b, add_zero]
      ring
  unfold dualObjective
  simp_rw [he]
  rw [integral_add (integrable_normal_quadratic b rate (-1 / 2))
    ((integrable_normal_quadratic A B C).indicator measurableSet_Iio),
    integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
    integral_normal_quadratic, integral_normal_quadratic_Iic]
  unfold closedDualObjective normalEntropy
  dsimp [A, B, C, b, a]
  ring

/-- The derivative formula for the piecewise Gaussian–exponential divergence objective. -/
theorem hasDerivAt_dualObjective (E δ x : ℝ) {rate w : ℝ}
    (hr : 0 < rate) (hw : 0 < w) (hw₁ : w < 1) :
    HasDerivAt (dualObjective E δ rate w)
      (normalCdf (δ - x) * (x - rate) - densityJump δ rate w * normalPdf (δ - x)) x := by
  have he : dualObjective E δ rate w = closedDualObjective E δ rate w :=
    funext fun t => dualObjective_eq_closed E δ t hr hw hw₁
  rw [he]
  exact hasDerivAt_closedDualObjective E δ x hr hw hw₁

private noncomputable def reverseMills (x : ℝ) : ℝ := normalPdf x / normalCdf x

private theorem hasDerivAt_reverseMills (x : ℝ) :
    HasDerivAt reverseMills (-reverseMills x * (x + reverseMills x)) x := by
  convert (hasDerivAt_normalPdf x).div (hasDerivAt_normalCdf x) (normalCdf_pos x).ne' using 1
  · ext t
    rfl
  · unfold reverseMills
    field_simp [(normalCdf_pos x).ne']
    ring

/-- In the range `0 ≤ K ≤ 1`, the derivative divided by `Φ(δ-x)` is strictly increasing. -/
theorem strictMono_normalized_dual_derivative (E δ : ℝ) {rate w : ℝ}
    (hr : 0 < rate) (hw : 0 < w) (hw₁ : w < 1)
    (hK₀ : 0 ≤ densityJump δ rate w) (hK₁ : densityJump δ rate w ≤ 1) :
    StrictMono (fun x => deriv (dualObjective E δ rate w) x / normalCdf (δ - x)) := by
  let K := densityJump δ rate w
  have he : (fun x => deriv (dualObjective E δ rate w) x / normalCdf (δ - x)) =
      fun x => x - rate - K * reverseMills (δ - x) := by
    ext x
    rw [(hasDerivAt_dualObjective E δ x hr hw hw₁).deriv]
    unfold reverseMills
    dsimp [K]
    field_simp [(normalCdf_pos (δ - x)).ne']
  rw [he]
  apply strictMono_of_deriv_pos
  intro x
  have hsub : HasDerivAt (fun t : ℝ => δ - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub δ
  have h := ((hasDerivAt_id x).sub_const rate).sub
    (((hasDerivAt_reverseMills (δ - x)).comp x hsub).const_mul K)
  change HasDerivAt (fun t : ℝ => t - rate - K * reverseMills (δ - t)) _ x at h
  rw [h.deriv]
  have hv : 0 < 1 - reverseMills (δ - x) * (δ - x + reverseMills (δ - x)) :=
    normal_truncated_variance_pos (δ - x)
  change 0 ≤ K at hK₀
  change K ≤ 1 at hK₁
  by_cases hK : K = 0
  · simp [hK]
  · have hp := mul_pos (lt_of_le_of_ne hK₀ (Ne.symm hK)) hv
    nlinarith only [hp, hK₁]

noncomputable def dualLimit (E δ rate w : ℝ) : ℝ :=
  -normalEntropy - Real.log (w * rate) + rate * (E - δ)

/-- The right-end limit in Theorem 4(1). -/
theorem dualObjective_tendsto_atTop (E δ : ℝ) {rate w : ℝ}
    (hr : 0 < rate) (hw : 0 < w) (hw₁ : w < 1) :
    Tendsto (dualObjective E δ rate w) atTop (𝓝 (dualLimit E δ rate w)) := by
  have hshift : Tendsto (fun x : ℝ => δ - x) atTop atBot :=
    tendsto_atTop_atBot.mpr fun b => ⟨δ - b, fun _ h => by linarith⟩
  have hc (n : ℕ) : Tendsto (fun t => t^n * normalCdf t) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (normalCdf_pos _)] using
      normalCdf_abs_mul_tendsto_atBot n
  let a := leftConstant δ w - rightConstant δ rate w + 1 / 2 + δ ^ 2 / 2 - rate * δ
  let b := rate - δ
  let tail := fun t : ℝ => a * (t^0 * normalCdf t) + b * (t * normalCdf t) +
    (1/2 : ℝ) * (t^2 * normalCdf t) + b * (t^0 * normalPdf t) + (1/2 : ℝ) * (t * normalPdf t)
  have htail : Tendsto tail atBot (𝓝 0) := by
    have hc₁ : Tendsto (fun t => t * normalCdf t) atBot (𝓝 0) := by simpa using hc 1
    have hp₁ : Tendsto (fun t => t * normalPdf t) atBot (𝓝 0) :=
      by simpa using normalPdf_polynomial_tendsto_atBot 1
    simpa only [tail, mul_zero, add_zero] using
      (((((hc 0).const_mul a).add (hc₁.const_mul b)).add ((hc 2).const_mul (1/2))).add
        ((normalPdf_polynomial_tendsto_atBot 0).const_mul b)).add (hp₁.const_mul (1/2))
  have he : dualObjective E δ rate w = fun x => dualLimit E δ rate w + tail (δ - x) := by
    ext x
    rw [dualObjective_eq_closed E δ x hr hw hw₁]
    unfold closedDualObjective dualLimit rightConstant
    dsimp [tail,a,b]
    unfold rightConstant
    ring
  rw [he]
  simpa using (htail.comp hshift).const_add (dualLimit E δ rate w)

/-- The exact half-line supremum of the Gaussian–exponential objective in Theorem 4(1). -/
theorem dualObjective_iSup (E δ : ℝ) {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w) (hw₁ : w < 1)
    (hK₀ : 0 ≤ densityJump δ rate w) (hK₁ : densityJump δ rate w ≤ 1) :
    sSup (dualObjective E δ rate w '' Ici 0) =
      max (dualObjective E δ rate w 0) (dualLimit E δ rate w) := by
  let g := dualObjective E δ rate w
  let M := fun x => deriv g x / normalCdf (δ - x)
  let L := dualLimit E δ rate w
  have hM : StrictMono M := strictMono_normalized_dual_derivative E δ hr hw hw₁ hK₀ hK₁
  have hL : Tendsto g atTop (𝓝 L) := dualObjective_tendsto_atTop E δ hr hw hw₁
  have hd : Differentiable ℝ g := fun x => (hasDerivAt_dualObjective E δ x hr hw hw₁).differentiableAt
  have hbound (x : ℝ) (hx : 0 ≤ x) : g x ≤ max (g 0) L := by
    by_cases hMx : M x ≤ 0
    · apply le_max_of_le_left
      have hanti : AntitoneOn g (Iic x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic _) hd.continuous.continuousOn hd.differentiableOn
        intro y hy
        rw [interior_Iic] at hy
        have hh : deriv g y / normalCdf (δ - y) ≤ 0 := (hM.monotone hy.le).trans hMx
        simpa using (div_le_iff₀ (normalCdf_pos (δ - y))).mp hh
      exact hanti hx self_mem_Iic hx
    · apply le_max_of_le_right
      have hmono : MonotoneOn g (Ici x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
        intro y hy
        rw [interior_Ici] at hy
        have hh : 0 ≤ deriv g y / normalCdf (δ - y) :=
          (le_of_lt (lt_of_not_ge hMx)).trans (hM.monotone hy.le)
        simpa using (le_div_iff₀ (normalCdf_pos (δ - y))).mp hh
      exact ge_of_tendsto hL ((eventually_ge_atTop x).mono fun y hy => hmono self_mem_Ici hy hy)
  have hB : BddAbove (g '' Ici 0) := ⟨max (g 0) L, fun _ hy => by
    obtain ⟨x,hx,rfl⟩ := hy
    exact hbound x hx⟩
  have hnonempty : (g '' Ici 0).Nonempty := ⟨g 1, 1, by norm_num, rfl⟩
  refine le_antisymm (csSup_le hnonempty fun _ hy => ?_) (max_le ?_ ?_)
  · obtain ⟨x,hx,rfl⟩ := hy
    exact hbound x hx
  · exact le_csSup hB ⟨0,self_mem_Ici,rfl⟩
  · exact le_of_tendsto hL ((eventually_ge_atTop 0).mono fun x hx => le_csSup hB ⟨x,hx,rfl⟩)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
