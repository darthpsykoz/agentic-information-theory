import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Degradation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Scalar

/-! Raw block moments for the identical-gain channel. No uniformity, decoding
assumption or distributional restriction on the encoder output is needed. -/

open MeasureTheory ProbabilityTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {n : ℕ} {P Q : ℝ} {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
  {μ : Measure Ω} {S X : Ω → Fin n → ℝ} {u : Ω → U}

/-- Rescale a centered isotropic Gaussian, allowing a negative scale. -/
theorem scale_noise (n : ℕ) (hQ : 0 < Q) (c : ℝ) :
    (heatNoise n Q).map (fun z i => c * z i) = heatNoise n (c^2 * Q) := by
  have hm : ∀ _ : Fin n, AEMeasurable (fun z : ℝ => c * z) (gaussianReal 0 Q.toNNReal) :=
    fun _ => (measurable_const.mul measurable_id).aemeasurable
  unfold heatNoise
  rw [Measure.pi_map_pi (X := fun _ : Fin n => ℝ) (Y := fun _ : Fin n => ℝ) hm]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply Subtype.ext
  simp [Real.coe_toNNReal _ hQ.le, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) hQ.le)]

private theorem coordLp (hX : Measurable X)
    (hi : Integrable (fun ω => ∑ i, X ω i ^ 2) μ) (i : Fin n) :
    MemLp (fun ω => X ω i) 2 μ := by
  apply (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp hX).aestronglyMeasurable).mpr
  refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun j => X ω j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem sqIntegral (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    Integrable (fun ω => ∑ i, X ω i ^ 2) μ :=
  integrable_finsetSum _ fun i _ => (hX i).integrable_sq

/-- Average inner product, using raw moments even for biased signals. -/
noncomputable def corr (μ : Measure Ω) (S T : Ω → Fin n → ℝ) : ℝ :=
  (∫ ω, ∑ i, S ω i * T ω i ∂μ) / n

private theorem residual_power {T : Ω → Fin n → ℝ}
    (hS : ∀ i, MemLp (fun ω => S ω i) 2 μ)
    (hT : ∀ i, MemLp (fun ω => T ω i) 2 μ) (c : ℝ) :
    (∫ ω, ∑ i, (T ω i - c * S ω i)^2 ∂μ) / n =
      (∫ ω, ∑ i, T ω i ^ 2 ∂μ) / n - 2*c*corr μ S T +
        c^2 * ((∫ ω, ∑ i, S ω i ^ 2 ∂μ) / n) := by
  have hST : Integrable (fun ω => ∑ i, S ω i * T ω i) μ :=
    integrable_finsetSum _ fun i _ => (hS i).integrable_mul (hT i)
  have he (ω : Ω) : ∑ i, (T ω i - c * S ω i)^2 =
      (∑ i, T ω i ^ 2) - 2*c*(∑ i, S ω i * T ω i) + c^2 * ∑ i, S ω i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [he]
  have hl : Integrable (fun ω => (∑ i, T ω i ^ 2) - 2*c*(∑ i, S ω i * T ω i)) μ :=
    (sqIntegral hT).sub (hST.const_mul (2*c))
  rw [integral_add hl ((sqIntegral hS).const_mul (c^2)),
    integral_sub (sqIntegral hT) (hST.const_mul _), integral_const_mul, integral_const_mul]
  unfold corr
  ring

private theorem corr_scale (S T : Ω → Fin n → ℝ) (c : ℝ) :
    corr μ (fun ω i => c * S ω i) T = c * corr μ S T := by
  unfold corr
  simp_rw [mul_assoc, ← Finset.mul_sum, integral_const_mul]
  ring


/-- Lemma 1. The bundled variable u can contain the message, encoder seed and
both receiver noises. The statement allows arbitrary dependence of X on S. -/
theorem block_moments (hn : 0 < n) (hP : 0 ≤ P) (hQ : 0 < Q)
    (hs : Measurable S) (hl : μ.map S = heatNoise n Q) (hind : S ⟂ᵢ[μ] u)
    (hx : Measurable X) (hi : Integrable (fun ω => ∑ i, X ω i ^ 2) μ)
    (hp : (∫ ω, ∑ i, X ω i ^ 2 ∂μ) / n ≤ P) :
    let T := X + S
    let v := (∫ ω, ∑ i, T ω i ^ 2 ∂μ) / n
    let D := fun ω i => (Real.sqrt Q)⁻¹ * S ω i
    let t := corr μ D T
    let σ : ℝ := if 0 ≤ t then 1 else -1
    let G := fun ω i => σ * D ω i
    Integrable (fun ω => ∑ i, T ω i ^ 2) μ ∧
    μ.map G = heatNoise n 1 ∧ G ⟂ᵢ[μ] u ∧ corr μ G T = σ*t ∧ σ*t = |t| ∧
    (v, |t|) ∈ feasible P Q ∧ v ∈ momentInterval P Q ∧
      minCorrelation P Q v ≤ |t| ∧ |t| ≤ Real.sqrt v := by
  intro T v D t σ G
  have hr := Real.sqrt_pos.mpr hQ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs2 (i : Fin n) : MemLp (fun ω => S ω i) 2 μ :=
    (heatNoise_memLp Q i 2 (by norm_num)).comp_measurePreserving
      (show MeasurePreserving S μ (heatNoise n Q) from ⟨hs,hl⟩)
  have ht2 (i : Fin n) : MemLp (fun ω => T ω i) 2 μ := (coordLp hx hi i).add (hs2 i)
  have hd : Measurable D := by unfold D; fun_prop
  have hdLaw : μ.map D = heatNoise n 1 := by
    change μ.map ((fun z : Fin n → ℝ => fun i => (Real.sqrt Q)⁻¹ * z i) ∘ S) = _
    rw [← Measure.map_map (by fun_prop) hs, hl, scale_noise n hQ, inv_pow, Real.sq_sqrt hQ.le,
      inv_mul_cancel₀ hQ.ne']
  have hd2 (i : Fin n) : MemLp (fun ω => D ω i) 2 μ :=
    (heatNoise_memLp 1 i 2 (by norm_num)).comp_measurePreserving
      (show MeasurePreserving D μ (heatNoise n 1) from ⟨hd,hdLaw⟩)
  have hdPow : (∫ ω, ∑ i, D ω i ^ 2 ∂μ) / n = 1 := by
    have h := heatNoise_secondMoment (d := n) (show (0 : ℝ) < 1 by norm_num)
    rw [← hdLaw, integral_map hd.aemeasurable
      (show Measurable (fun z : Fin n → ℝ => squaredError z 0) by unfold squaredError; fun_prop).aestronglyMeasurable] at h
    simp only [squaredError, Pi.zero_apply, sub_zero, mul_one] at h
    exact (div_eq_one_iff_eq hn'.ne').mpr h
  have hσ : σ ^ 2 = 1 ∧ σ*t = |t| := by
    unfold σ
    split <;> rename_i h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hfeas : (v, |t|) ∈ feasible P Q := by
    have hv : 0 ≤ v := div_nonneg
      (integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _) hn'.le
    have hc := residual_power hd2 ht2 t
    rw [hdPow] at hc
    have hnn : 0 ≤ (∫ ω, ∑ i, (T ω i - t * D ω i)^2 ∂μ) / n :=
      div_nonneg (integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _) hn'.le
    rw [hc] at hnn
    change 0 ≤ v - 2*t*t + t^2*1 at hnn
    refine ⟨hv, abs_nonneg _, Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith), ?_⟩
    have he (ω : Ω) (i : Fin n) : T ω i - Real.sqrt Q * D ω i = X ω i := by
      change X ω i + S ω i - Real.sqrt Q * ((Real.sqrt Q)⁻¹ * S ω i) = _
      rw [mul_inv_cancel_left₀ hr.ne', add_sub_cancel_right]
    have hc' := residual_power hd2 ht2 (Real.sqrt Q)
    simp_rw [he, hdPow, Real.sq_sqrt hQ.le] at hc'
    rw [hc'] at hp
    change v - 2 * Real.sqrt Q * t + Q * 1 ≤ P at hp
    change v + Q - 2 * |t| * Real.sqrt Q ≤ P
    nlinarith only [hp, mul_le_mul_of_nonneg_right (le_abs_self t) hr.le]
  refine ⟨sqIntegral ht2, ?_, ?_, corr_scale D T σ, hσ.2, hfeas, (feasible_iff hP hQ).mp hfeas⟩
  · change μ.map ((fun z : Fin n → ℝ => fun i => σ * z i) ∘ D) = _
    rw [← Measure.map_map (by fun_prop) hd, hdLaw, scale_noise n one_pos, hσ.1, one_mul]
  · exact hind.comp (show Measurable (fun z : Fin n → ℝ => fun i =>
      σ * ((Real.sqrt Q)⁻¹ * z i)) by fun_prop) measurable_id


run_cmd do
  for result in #[``scale_noise, ``block_moments] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
