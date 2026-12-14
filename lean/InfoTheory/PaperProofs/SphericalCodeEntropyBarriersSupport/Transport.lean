import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.EntropyCoupling

/-! The quadratic perturbation bound and exact radial invariance of KL. -/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure InformationTheory Real Set
open scoped ENNReal InnerProductSpace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The deterministic estimate behind the quadratic perturbation bound. -/
theorem inner_perturbation (x y z w : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪x, y⟫_ℝ - ⟪z, w⟫_ℝ| ≤ ‖x - z‖ + ‖y - w‖ + ‖x - z‖ * ‖y - w‖ := by
  have h := show ⟪x, y⟫_ℝ - ⟪z, w⟫_ℝ =
      ⟪x - z, y⟫_ℝ + ⟪x, y - w⟫_ℝ - ⟪x - z, y - w⟫_ℝ by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [h]
  calc
    _ ≤ |⟪x - z, y⟫_ℝ + ⟪x, y - w⟫_ℝ| + |⟪x - z, y - w⟫_ℝ| := abs_sub _ _
    _ ≤ |⟪x - z, y⟫_ℝ| + |⟪x, y - w⟫_ℝ| + |⟪x - z, y - w⟫_ℝ| := by
      have h₀ : |⟪x - z, y⟫_ℝ + ⟪x, y - w⟫_ℝ| ≤
          |⟪x - z, y⟫_ℝ| + |⟪x, y - w⟫_ℝ| := abs_add_le _ _
      exact add_le_add h₀ le_rfl
    _ ≤ _ := by
      have h₁ := abs_real_inner_le_norm (x - z) y
      have h₂ := abs_real_inner_le_norm x (y - w)
      rw [hy, mul_one] at h₁
      rw [hx, one_mul] at h₂
      exact add_le_add (add_le_add h₁ h₂) (abs_real_inner_le_norm _ _)

private theorem measureReal_ge_norm_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → E)
    (hf : Integrable (fun u => ‖f u‖ ^ 2) μ) {α : ℝ} (hα : 0 < α) :
    α ^ 2 * μ.real {u | α ≤ ‖f u‖} ≤ ∫ u, ‖f u‖ ^ 2 ∂μ := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun u => sq_nonneg ‖f u‖) hf (α ^ 2)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg α)).trans h
  intro u hu
  exact pow_le_pow_left₀ hα.le hu _

/-- The exact (12arepsilon/eta^2) tail estimate from Theorem 2(a), for actual
random vectors on one probability space with the manuscript's second moments. -/
theorem inner_perturbation_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y Z W : Ω → E)
    (hX : ∀ᵐ u ∂μ, ‖X u‖ = 1) (hY : ∀ᵐ u ∂μ, ‖Y u‖ = 1)
    (hXZ : Integrable (fun u => ‖X u - Z u‖ ^ 2) μ)
    (hYW : Integrable (fun u => ‖Y u - W u‖ ^ 2) μ)
    {ε η : ℝ}
    (heX : (∫ u, ‖X u - Z u‖ ^ 2 ∂μ) = ε)
    (heY : (∫ u, ‖Y u - W u‖ ^ 2 ∂μ) = ε)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    μ.real {u | η ≤ |⟪X u, Y u⟫_ℝ - ⟪Z u, W u⟫_ℝ|} ≤ 12 * ε / η ^ 2 := by
  let S := sqrt (1 + η)
  let α := S - 1
  have hS : S ^ 2 = 1 + η := sq_sqrt (by linarith)
  have hSn : 0 ≤ S := sqrt_nonneg _
  have hS1 : 1 < S := (lt_sqrt (by norm_num)).mpr (by linarith)
  have ha : 0 < α := sub_pos.mpr hS1
  have hspl : 2 * α + α ^ 2 = η := by dsimp [α]; nlinarith only [hS]
  have hSbound : S ≤ 3 / 2 := by
    have h := sqrt_le_sqrt (show 1 + η ≤ (3 / 2 : ℝ) ^ 2 by linarith)
    rwa [sqrt_sq (by norm_num : 0 ≤ (3 / 2 : ℝ))] at h
  have hA : (S + 1) ^ 2 ≤ 6 := by nlinarith only [hS, hSbound, hη1]
  have hη2 : η ^ 2 ≤ 6 * α ^ 2 := by
    have heq : η = α * (S + 1) := by dsimp [α]; nlinarith only [hS]
    rw [heq, mul_pow, mul_comm 6]
    exact mul_le_mul_of_nonneg_left hA (sq_nonneg α)
  let A := {u | α ≤ ‖X u - Z u‖}
  let B := {u | α ≤ ‖Y u - W u‖}
  let C := {u | η ≤ |⟪X u, Y u⟫_ℝ - ⟪Z u, W u⟫_ℝ|}
  have hinc : ∀ᵐ u ∂μ, u ∈ C → u ∈ A ∪ B := by
    filter_upwards [hX, hY] with u hx hy
    intro hc
    by_contra hbad
    have h₁ : ‖X u - Z u‖ < α := lt_of_not_ge fun h => hbad (Or.inl h)
    have h₂ : ‖Y u - W u‖ < α := lt_of_not_ge fun h => hbad (Or.inr h)
    have hmul := mul_le_mul h₁.le h₂.le (norm_nonneg _) ha.le
    have hbnd := inner_perturbation (X u) (Y u) (Z u) (W u) hx hy
    change η ≤ |⟪X u, Y u⟫_ℝ - ⟪Z u, W u⟫_ℝ| at hc
    linarith only [h₁, h₂, hmul, hbnd, hc, hspl]
  have hμ : μ.real C ≤ μ.real A + μ.real B :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)).trans
      (measureReal_union_le A B)
  have h₁ := measureReal_ge_norm_le μ (fun u => X u - Z u) hXZ ha
  have h₂ := measureReal_ge_norm_le μ (fun u => Y u - W u) hYW ha
  rw [heX] at h₁
  rw [heY] at h₂
  have hC := mul_le_mul_of_nonneg_left hμ (sq_nonneg α)
  have hbase : α ^ 2 * μ.real C ≤ 2 * ε := by
    change α ^ 2 * μ.real A ≤ ε at h₁
    change α ^ 2 * μ.real B ≤ ε at h₂
    linarith only [h₁, h₂, hC]
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  calc
    μ.real C * η ^ 2 ≤ μ.real C * (6 * α ^ 2) :=
      mul_le_mul_of_nonneg_left hη2 measureReal_nonneg
    _ = 6 * (α ^ 2 * μ.real C) := by ring
    _ ≤ 12 * ε := by linarith only [hbase]

/-- Normalize a nonzero vector and send zero to the fixed fallback vector. -/
noncomputable def radialNormalize (e v : E) : E := by
  classical
  exact if v = 0 then e else ‖v‖⁻¹ • v

/-- Exact cost of normalizing a vector, including the chosen value at zero. -/
theorem normalization_cost (e v : E) (he : ‖e‖ = 1) :
    ‖radialNormalize e v - v‖ = |1 - ‖v‖| := by
  classical
  unfold radialNormalize
  by_cases hv : v = 0
  · simp [hv, he]
  have hvp := norm_pos_iff.mpr hv
  rw [if_neg hv, show ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs]
  calc
    _ = |(‖v‖⁻¹ - 1) * ‖v‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    _ = _ := by congr 1; field_simp [hvp.ne']

/-- A nonnegative radial dilation has squared displacement bounded by its squared-energy error. -/
theorem radial_cost_sq_le (x : E) (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • x - x‖ ^ 2 ≤ (r ^ 2 - 1) ^ 2 := by
  rw [show r • x - x = (r - 1) • x by rw [sub_smul, one_smul], norm_smul,
    Real.norm_eq_abs, hx, mul_one, sq_abs]
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ (r + 1) ^ 2 by nlinarith [sq_nonneg r])
    (sq_nonneg (r - 1))
  nlinarith only [h]

section Radial

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Multiply a sphere point by an independent radius. -/
noncomputable def radialLaw (P : Measure E) (R : Measure ℝ) : Measure E :=
  (P.prod R).map (fun z : E × ℝ => z.2 • z.1)

private theorem radial_inverse_map (P : Measure E) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R]
    (hP : ∀ᵐ x ∂P, ‖x‖ = 1) (hR : ∀ᵐ r ∂R, 0 < r) :
    (radialLaw P R).map (fun x => ((‖x‖)⁻¹ • x, ‖x‖)) = P.prod R := by
  let f : E × ℝ → E := fun z => z.2 • z.1
  let g : E → E × ℝ := fun x => ((‖x‖)⁻¹ • x, ‖x‖)
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hg' : g ∘ f =ᵐ[P.prod R] id := by
    have hset : MeasurableSet {z : E × ℝ | g (f z) = z} :=
      measurableSet_eq_fun (hg.comp hf) measurable_id
    apply (ae_prod_iff_ae_ae hset).2
    filter_upwards [hP] with x hx
    filter_upwards [hR] with r hr
    have hn : ‖r • x‖ = r := by
      rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    change ((‖r • x‖)⁻¹ • (r • x), ‖r • x‖) = (x, r)
    rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  change ((P.prod R).map f).map g = _
  rw [Measure.map_map hg hf, Measure.map_congr hg', Measure.map_id]

/-- Common positive radial randomization preserves KL exactly for unit-norm laws.
This is the entropy identity in Theorem 4(a), before specializing the radius to chi. -/
theorem radial_klDiv_eq (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (R : Measure ℝ) [IsProbabilityMeasure R]
    (hP : ∀ᵐ x ∂P, ‖x‖ = 1) (hQ : ∀ᵐ x ∂Q, ‖x‖ = 1)
    (hR : ∀ᵐ r ∂R, 0 < r) :
    klDiv (radialLaw P R) (radialLaw Q R) = klDiv P Q := by
  have hf : Measurable (fun z : E × ℝ => z.2 • z.1) := by fun_prop
  have hg : Measurable (fun x : E => ((‖x‖)⁻¹ • x, ‖x‖)) := by fun_prop
  have hprod : klDiv (P.prod R) (Q.prod R) = klDiv P Q := by
    rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]
  apply le_antisymm
  · exact (klDiv_map_le (P.prod R) (Q.prod R) hf).trans_eq hprod
  · letI : IsProbabilityMeasure (radialLaw P R) := inferInstanceAs
      (IsProbabilityMeasure ((P.prod R).map (fun z : E × ℝ => z.2 • z.1)))
    letI : IsProbabilityMeasure (radialLaw Q R) := inferInstanceAs
      (IsProbabilityMeasure ((Q.prod R).map (fun z : E × ℝ => z.2 • z.1)))
    have h := klDiv_map_le (radialLaw P R) (radialLaw Q R) hg
    rwa [radial_inverse_map P R hP hR, radial_inverse_map Q R hQ hR, hprod] at h

end Radial

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
