import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Spectral averages for stationary noncoherent fading. Real frequencies represent lifts
of circle frequencies. The Fourier tones are periodic, so their value is independent of the lift. -/

namespace InfoTheory.PaperProofs.NoncoherentStationaryPrelog

open Complex Matrix MeasureTheory
open scoped BigOperators MatrixOrder ComplexConjugate ComplexOrder

/-- Coordinate `k` of the length-`N` Fourier tone at a real frequency lift. -/
noncomputable def spectralTone {N : ℕ} (k : Fin N) (freq : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * freq : ℝ) : ℂ))

theorem spectralTone_norm {N : ℕ} (k : Fin N) (freq : ℝ) :
    ‖spectralTone k freq‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- The tone depends on the point of the circle, independently of an integer lift. -/
theorem spectralTone_add_int {N : ℕ} (k : Fin N) (freq : ℝ) (shift : ℤ) :
    spectralTone k (freq + shift) = spectralTone k freq := by
  unfold spectralTone
  have h :
      Complex.I * ((2 * Real.pi * (k : ℝ) * (freq + shift) : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * (k : ℝ) * freq : ℝ) : ℂ) +
          (((k : ℕ) * shift : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem spectralTone_sub_le {N : ℕ} (k : Fin N) (freq center : ℝ) :
    ‖spectralTone k freq - spectralTone k center‖ ≤ 2 * Real.pi * (k : ℝ) * |freq - center| := by
  have he : spectralTone k freq - spectralTone k center =
      spectralTone k center *
        (Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) * (freq - center) : ℝ) : ℂ)) - 1) := by
    unfold spectralTone
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  rw [he, norm_mul, spectralTone_norm, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (k : ℝ))]

/-- The `k`-th coordinate of the tone averaged over a positive-mass frequency set. -/
noncomputable def averagedTone {N : ℕ} (F : Measure ℝ) (I : Set ℝ) (k : Fin N) : ℂ :=
  (F.real I)⁻¹ • ∫ freq in I, spectralTone k freq ∂F

private theorem integrableTone {N : ℕ} (F : Measure ℝ) [IsFiniteMeasure F] (k : Fin N) :
    Integrable (spectralTone k) F := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun freq => (spectralTone_norm k freq).le)
  have hc : Continuous (spectralTone k) := by unfold spectralTone; fun_prop
  exact hc.aestronglyMeasurable

/-- Entrywise approximation in Lemma 8, with a radius bounding the distance
of the frequency lifts to the center. -/
theorem averagedTone_sub_le {N : ℕ} (F : Measure ℝ) [IsFiniteMeasure F]
    (I : Set ℝ) (hpos : 0 < F.real I) (center r : ℝ)
    (hr : ∀ freq ∈ I, |freq - center| ≤ r) (k : Fin N) :
    ‖averagedTone F I k - spectralTone k center‖ ≤ 2 * Real.pi * N * r := by
  have hstep :
      ‖∫ freq in I, spectralTone k freq - spectralTone k center ∂F‖ ≤
        (2 * Real.pi * (N : ℝ) * r) * F.real I := by
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro freq hfreq
    calc
      _ ≤ 2 * Real.pi * (k : ℝ) * |freq - center| := spectralTone_sub_le _ _ _
      _ ≤ 2 * Real.pi * (N : ℝ) * r := by
        have hk : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt.le
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hk (by positivity)) (hr freq hfreq) (abs_nonneg _)
          (by positivity)
  have he : averagedTone F I k - spectralTone k center =
      (F.real I)⁻¹ • (∫ freq in I, spectralTone k freq - spectralTone k center ∂F) := by
    rw [integral_sub (integrableTone F k).integrableOn (integrable_const _), setIntegral_const,
      smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    rfl
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc
    _ ≤ (F.real I)⁻¹ * ((2 * Real.pi * (N : ℝ) * r) * F.real I) :=
      mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos.le)
    _ = _ := by field_simp

/-- The entrywise spectral-average estimate with the supremum radius printed in
Lemma 8. A bounded interval of frequency lifts satisfies `hb`. -/
theorem averagedTone_sub_le_sup {N : ℕ} (F : Measure ℝ) [IsFiniteMeasure F]
    (I : Set ℝ) (hpos : 0 < F.real I) (center : ℝ)
    (hb : BddAbove ((fun freq : ℝ => |freq - center|) '' I)) (k : Fin N) :
    ‖averagedTone F I k - spectralTone k center‖ ≤
      2 * Real.pi * N * sSup ((fun freq : ℝ => |freq - center|) '' I) := by
  apply averagedTone_sub_le F I hpos center _ _ k
  exact fun freq hfreq => le_csSup hb ⟨freq, hfreq, rfl⟩

/-- The Toeplitz matrix given by integrating the outer product of a Fourier tone. -/
noncomputable def toneCovariance (N : ℕ) (F : Measure ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ∫ freq, spectralTone i freq * conj (spectralTone j freq) ∂F

private noncomputable def probe {N : ℕ} (v a : Fin N → ℂ) : ℂ :=
  ∑ i, conj (v i) * a i

private theorem outerProduct_quadratic {N : ℕ} (v a : Fin N → ℂ) :
    star v ⬝ᵥ (vecMulVec a (star a) *ᵥ v) = (‖probe v a‖ ^ 2 : ℝ) := by
  calc
    _ = probe v a * conj (probe v a) := by
      simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, Complex.star_def, probe,
        map_sum, map_mul, conj_conj, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' _

private theorem integrable_toneProduct {N : ℕ} (F : Measure ℝ) [IsFiniteMeasure F]
    (i j : Fin N) :
    Integrable (fun x => spectralTone i x * conj (spectralTone j x)) F := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
  · have hc (k : Fin N) : Continuous (spectralTone k) := by unfold spectralTone; fun_prop
    exact ((hc i).mul (Complex.continuous_conj.comp (hc j))).aestronglyMeasurable
  · simp [spectralTone_norm]

private theorem toneCovariance_hermitian (N : ℕ) (F : Measure ℝ) :
    (toneCovariance N F).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, toneCovariance, Complex.star_def, ← integral_conj,
    map_mul, conj_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

private theorem toneCovariance_quadratic {N : ℕ} (F : Measure ℝ) [IsFiniteMeasure F]
    (v : Fin N → ℂ) :
    star v ⬝ᵥ (toneCovariance N F *ᵥ v) =
      ((∫ freq, ‖probe v (fun k => spectralTone k freq)‖ ^ 2 ∂F : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  simp_rw [← outerProduct_quadratic]
  simp only [dotProduct, mulVec, toneCovariance, vecMulVec_apply, Finset.mul_sum,
    ← integral_const_mul, ← integral_mul_const]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · rfl
    · intro j _
      exact ((integrable_toneProduct F i j).mul_const _).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ => ((integrable_toneProduct F i j).mul_const _).const_mul _

private theorem weightedOuterProduct_quadratic {N : ℕ} (w : ℝ) (v a : Fin N → ℂ) :
    star v ⬝ᵥ (((w : ℂ) • vecMulVec a (star a)) *ᵥ v) =
      ((w * ‖probe v a‖ ^ 2 : ℝ) : ℂ) := by
  rw [smul_mulVec, dotProduct_smul, outerProduct_quadratic]
  simp

private theorem weightedOuterProduct_hermitian {N : ℕ} (w : ℝ) (a : Fin N → ℂ) :
    ((w : ℂ) • vecMulVec a (star a)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Complex.star_def, conj_ofReal,
    (Matrix.posSemidef_vecMulVec_self_star a).isHermitian]

private theorem probe_average {N : ℕ} (F : Measure ℝ) [IsFiniteMeasure F] (I : Set ℝ)
    (v : Fin N → ℂ) :
    probe v (averagedTone F I) = ⨍ x in I, probe v (fun k => spectralTone k x) ∂F := by
  unfold probe averagedTone
  rw [setAverage_eq, integral_finsetSum]
  · simp only [Finset.smul_sum, integral_const_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.real_smul]
    ring
  · intro i _
    exact ((integrableTone F i).const_mul _).integrableOn

private theorem probe_norm_sq_integrable {N : ℕ} (F : Measure ℝ) [IsFiniteMeasure F]
    (v : Fin N → ℂ) : Integrable (fun x => ‖probe v (fun k => spectralTone k x)‖ ^ 2) F := by
  have hb (x : ℝ) : ‖probe v (fun k => spectralTone k x)‖ ≤ ∑ k, ‖v k‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [spectralTone_norm]
  refine Integrable.of_bound ?_ ((∑ k, ‖v k‖) ^ 2) ?_
  · have hcont (k : Fin N) : Continuous (spectralTone k) := by unfold spectralTone; fun_prop
    unfold probe
    have hc : Continuous (fun x => ∑ k, conj (v k) * spectralTone k x) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (hcont k)
    exact (hc.norm.pow 2).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

private theorem mass_mul_probe_average_le {N : ℕ} (F : Measure ℝ) [IsFiniteMeasure F]
    (I : Set ℝ) (hpos : 0 < F.real I) (v : Fin N → ℂ) :
    F.real I * ‖probe v (averagedTone F I)‖ ^ 2 ≤
      ∫ x in I, ‖probe v (fun k => spectralTone k x)‖ ^ 2 ∂F := by
  have hc : ConvexOn ℝ Set.univ (fun z : ℂ => ‖z‖ ^ 2) := by
    constructor
    · exact convex_univ
    · intro z _ w _ a b ha hb hab
      have hzw : ‖a • z + b • w‖ ≤ a * ‖z‖ + b * ‖w‖ := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
          norm_add_le (a • z) (b • w)
      exact (pow_le_pow_left₀ (norm_nonneg _) hzw 2).trans
        ((convexOn_pow (𝕜 := ℝ) 2).2 (norm_nonneg z) (norm_nonneg w) ha hb hab)
  have hne : F I ≠ 0 := by
    intro he
    simp [Measure.real, he] at hpos
  have hj := hc.map_set_average_le (continuous_norm.pow 2).continuousOn isClosed_univ
    hne (measure_lt_top _ _).ne (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (f := fun x => probe v (fun k => spectralTone k x))
    (integrable_finsetSum _ fun k _ => ((integrableTone F k).const_mul _).integrableOn)
    ((probe_norm_sq_integrable F v).integrableOn)
  rw [← probe_average, setAverage_eq, smul_eq_mul] at hj
  calc
    _ ≤ F.real I * ((F.real I)⁻¹ * ∫ x in I, ‖probe v (fun k => spectralTone k x)‖ ^ 2 ∂F) :=
      mul_le_mul_of_nonneg_left hj hpos.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- The covariance of a collection of disjoint spectral averages is bounded above by
the Toeplitz covariance of the original measure, as in Lemma 8. -/
theorem spectralAverage_covariance_le {N : ℕ} {ι : Type*} (F : Measure ℝ)
    [IsFiniteMeasure F] (G : Finset ι) (I : ι → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j))
    (hdisjoint : (↑G : Set ι).PairwiseDisjoint I)
    (hpos : ∀ j ∈ G, 0 < F.real (I j)) :
    ∑ j ∈ G, (F.real (I j) : ℂ) • vecMulVec (averagedTone F (I j)) (star (averagedTone F (I j)))
      ≤ toneCovariance N F := by
  classical
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((toneCovariance_hermitian N F).sub ?_) ?_
  · ext i k
    simp only [conjTranspose_apply, Matrix.sum_apply, star_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact congrFun₂ (weightedOuterProduct_hermitian (F.real (I j)) (averagedTone F (I j))) i k
  · intro v
    rw [sub_mulVec, dotProduct_sub, toneCovariance_quadratic]
    simp only [Matrix.sum_mulVec, dotProduct_sum, weightedOuterProduct_quadratic,
      ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.nonneg_iff, Complex.ofReal_re,
      Complex.ofReal_im, and_true]
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ j ∈ G, ∫ freq in I j, ‖probe v (fun k => spectralTone k freq)‖ ^ 2 ∂F :=
        Finset.sum_le_sum fun j hj => mass_mul_probe_average_le F _ (hpos j hj) v
      _ = ∫ freq in ⋃ j ∈ G, I j, ‖probe v (fun k => spectralTone k freq)‖ ^ 2 ∂F := by
        rw [Measure.restrict_biUnion_finset hdisjoint hI, Measure.sum_fintype,
          integral_finsetSum_measure]
        · exact (Finset.sum_attach G
            (fun j => ∫ freq in I j, ‖probe v (fun k => spectralTone k freq)‖ ^ 2 ∂F)).symm
        · exact fun j _ => (probe_norm_sq_integrable F v).integrableOn
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (probe_norm_sq_integrable F v)

/-- The square root in the spectral-average representation gives the
exact residual covariance factorization. -/
theorem spectralAverage_residual_factor {N : ℕ} {ι : Type*} (F : Measure ℝ)
    [IsFiniteMeasure F] (G : Finset ι) (I : ι → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j))
    (hdisjoint : (↑G : Set ι).PairwiseDisjoint I)
    (hpos : ∀ j ∈ G, 0 < F.real (I j)) :
    let A := ∑ j ∈ G, (F.real (I j) : ℂ) •
      vecMulVec (averagedTone F (I j)) (star (averagedTone F (I j)))
    let B := CFC.sqrt (toneCovariance N F - A)
    toneCovariance N F = A + B * Bᴴ := by
  dsimp only
  generalize hA : (∑ j ∈ G, (F.real (I j) : ℂ) •
      vecMulVec (averagedTone F (I j)) (star (averagedTone F (I j)))) = A
  have hPSD : 0 ≤ toneCovariance N F - A := by
    rw [Matrix.nonneg_iff_posSemidef, ← Matrix.le_iff, ← hA]
    exact spectralAverage_covariance_le F G I hI hdisjoint hpos
  have hHerm : (CFC.sqrt (toneCovariance N F - A)).IsHermitian :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))).isHermitian
  rw [show (CFC.sqrt (toneCovariance N F - A))ᴴ =
      CFC.sqrt (toneCovariance N F - A) from hHerm, ← sq, CFC.sq_sqrt _ hPSD]
  abel

/-- A shifted square minor is contained in each unoccupied-coordinate block of the
ideal witness. The indices are the integer endpoints in Appendix C. -/
theorem witnessBlock_shift {m r q a b : ℤ} (hr : r = m + q) (hq : 0 ≤ q)
    (hwidth : r ≤ b - a + 1) {i : ℤ} (hi₀ : 0 ≤ i) (him : i < m)
    (hia : a ≤ i) (hib : i ≤ b) :
    let t := min q (max 0 (a + q))
    0 ≤ t ∧ t ≤ q ∧ 0 ≤ i + t ∧ i + t < r ∧ a + q ≤ i + t ∧ i + t ≤ b := by
  dsimp only
  omega

/-- The last, quantitative step of the ideal witness bound. The first two
energies are the input and fading energies. The two lower bounds on the output
are consequences of the unoccupied-coordinate estimate and the reverse
triangle inequality on the occupied coordinates, respectively. -/
theorem witnessBound {u g y s c : ℝ} (hu : 0 ≤ u) (hg : 0 ≤ g)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hnorm : u ^ 2 + g ^ 2 = 1)
    (hinput : s * u ≤ y) (houtput : g - c * u ≤ y) :
    min (s / (2 * (c + 1))) (1 / 2) ≤ y := by
  have hden : 0 < 2 * (c + 1) := by positivity
  by_cases h : (2 * (c + 1))⁻¹ ≤ u
  · apply (min_le_left _ _).trans
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left h hs).trans hinput
  · have hug : u + g ≥ 1 := by
      by_contra! hsmall
      nlinarith [mul_nonneg hu hg, mul_nonneg (show 0 ≤ u + g by positivity)
        (show 0 ≤ 1 - (u + g) by linarith)]
    have ht : u * (2 * (c + 1)) < 1 := by
      rw [← one_div] at h
      exact (lt_div_iff₀ hden).mp (lt_of_not_ge h)
    apply (min_le_right _ _).trans
    linarith [show u * (2 * (c + 1)) = 2 * (c * u + u) by ring]

/-- The eigenvalue Jensen step of Lemma 3. Bessel's inequality supplies the
row bounds on the weights, and the squared norms of the restricted tones
supply their common column sum. -/
theorem logdetWeightBound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (weight : κ → ι → ℝ) (c mass : ℝ)
    (hc : 0 ≤ c) (hp : ∀ k, 0 ≤ p k) (hw : ∀ j k, 0 ≤ weight j k)
    (hrow : ∀ j, ∑ k, weight j k ≤ 1) (hcol : ∀ k, ∑ j, weight j k = mass) :
    mass * (∑ k, Real.log (1 + c * p k)) ≤
      ∑ j, Real.log (1 + c * ∑ k, weight j k * p k) := by
  classical
  have hpoint (j : κ) :
      (∑ k, weight j k * Real.log (1 + c * p k)) ≤
        Real.log (1 + c * ∑ k, weight j k * p k) := by
    let extWeight : Option ι → ℝ := fun o => o.elim (1 - ∑ k, weight j k) (weight j)
    let extArg : Option ι → ℝ := fun o => o.elim 1 (fun k => 1 + c * p k)
    have hWeights : ∑ k, extWeight k = 1 := by
      simp [extWeight, Fintype.sum_option]
    have hNonneg (k : Option ι) : 0 ≤ extWeight k := by
      cases k with
      | none => exact sub_nonneg.mpr (hrow j)
      | some k => exact hw j k
    have hArg (k : Option ι) : extArg k ∈ Set.Ioi (0 : ℝ) := by
      cases k with
      | none => exact (show (0 : ℝ) < 1 from zero_lt_one)
      | some k => exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc (hp k))
    have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := Finset.univ) (w := extWeight) (p := extArg)
      (fun k _ => hNonneg k) hWeights (fun k _ => hArg k)
    have hCenter : (∑ k, extWeight k • extArg k) = 1 + c * ∑ k, weight j k * p k := by
      simp only [Fintype.sum_option, extWeight, extArg, Option.elim_none, Option.elim_some,
        smul_eq_mul, mul_one, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [show (∑ i, weight j i * (c * p i)) = ∑ i, c * (weight j i * p i) by
        apply Finset.sum_congr rfl
        intro i _
        ring]
      ring
    rw [hCenter] at hj
    simpa [Fintype.sum_option, extWeight, extArg, smul_eq_mul] using hj
  calc
    _ = ∑ j, ∑ k, weight j k * Real.log (1 + c * p k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul, hcol k]
    _ ≤ _ := Finset.sum_le_sum fun j _ => hpoint j

run_cmd do
  for result in #[``spectralTone_norm, ``spectralTone_add_int, ``spectralTone_sub_le, ``averagedTone_sub_le, ``averagedTone_sub_le_sup,
      ``spectralAverage_covariance_le, ``spectralAverage_residual_factor, ``witnessBlock_shift, ``witnessBound, ``logdetWeightBound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoncoherentStationaryPrelog
