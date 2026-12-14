import InfoTheory.Bridge.Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! A centered antipodal Borel law admits the entropy coupling of Theorem 1. -/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure InfoTheory.Bridge InformationTheory Real Set
open scoped ENNReal InnerProductSpace

/-- The Gaussian mutual information per dimension, in nats. -/
noncomputable def gaussianRate (r : ℝ) : ℝ := -(1 / 2) * log (1 - r ^ 2)

/-- Mutual information of two uniform signs having correlation `r`, in nats. -/
noncomputable def signRate (r : ℝ) : ℝ :=
  (1 + r) / 2 * log (1 + r) + (1 - r) / 2 * log (1 - r)

private theorem le_of_deriv_nonneg {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hpos : ∀ t ∈ Ioo a b, 0 ≤ g t) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope f g hab hc
    (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
  have hn := hpos t ht
  rw [h] at hn
  have hm := mul_nonneg hn (sub_nonneg.mpr hab.le)
  rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at hm
  exact sub_nonneg.mp hm

private theorem rate_derivative_error_nonneg {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ r / (1 - r ^ 2) - (log (1 + r) - log (1 - r)) / 2 := by
  let g : ℝ → ℝ := fun t => t / (1 - t ^ 2) - (log (1 + t) - log (1 - t)) / 2
  have hd (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
    have ht1 := ht.2.trans_lt hr1
    have ha : 0 < 1 + t := by linarith [ht.1]
    have hb : 0 < 1 - t := sub_pos.mpr ht1
    have hc : 0 < 1 - t ^ 2 := by nlinarith [mul_pos ha hb]
    have hp := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).pow 2)
    have hsum : HasDerivAt (fun z : ℝ => 1 + z) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    have hsub : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hlog := ((hsum.log ha.ne').fun_sub (hsub.log hb.ne')).div_const 2
    convert ((hasDerivAt_id t).div hp hc.ne').fun_sub hlog using 1 <;> try rfl
    all_goals simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub, mul_one] <;>
      field_simp [ha.ne', hb.ne', hc.ne'] <;> ring
  have h := le_of_deriv_nonneg hr hd (fun t _ => by positivity)
  have hg₀ : g 0 = 0 := by simp [g]
  rwa [hg₀] at h

/-- The exact antipodal entropy cost is bounded by the manuscript's Gaussian rate. -/
theorem signRate_le_gaussianRate {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    signRate r ≤ gaussianRate r := by
  let g : ℝ → ℝ := fun t => gaussianRate t - signRate t
  let g' : ℝ → ℝ := fun t => t / (1 - t ^ 2) - (log (1 + t) - log (1 - t)) / 2
  have hd (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt g (g' t) t := by
    have ht1 := ht.2.trans_lt hr1
    have ha : 0 < 1 + t := by linarith [ht.1]
    have hb := sub_pos.mpr ht1
    have hc : 0 < 1 - t ^ 2 := by nlinarith [mul_pos ha hb]
    have hsum : HasDerivAt (fun z : ℝ => 1 + z) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    have hsub : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hp := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).pow 2)
    have h₁ := (hsum.div_const 2).fun_mul (hsum.log ha.ne')
    have h₂ := (hsub.div_const 2).fun_mul (hsub.log hb.ne')
    convert ((hp.log hc.ne').const_mul (-(1 / 2 : ℝ))).fun_sub (h₁.fun_add h₂) using 1 <;> try rfl
    all_goals simp only [g', Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub, mul_one] <;>
      field_simp [ha.ne', hb.ne', hc.ne'] <;> ring
  have h := le_of_deriv_nonneg hr hd
    (fun t ht => rate_derivative_error_nonneg ht.1.le (ht.2.trans hr1))
  have hzero : g 0 = 0 := by norm_num [g, gaussianRate, signRate]
  rw [hzero] at h
  exact sub_nonneg.mp h

/-- A uniform sign encoded as a Boolean. -/
private noncomputable def uniformBit : ProbDist Bool := ProbDist.uniform

/-- Two uniform signs with match probability `(1+r)/2`. -/
private noncomputable def correlatedBits (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ProbDist (Bool × Bool) where
  pmf b := if b.1 = b.2 then (1 + r) / 4 else (1 - r) / 4
  nonneg b := by split_ifs <;> linarith
  sum_one := by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; norm_num; ring

private theorem correlatedBits_fst (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (correlatedBits r hr hr1).map Prod.fst = uniformBit := by
  simp only [ProbDist.map, uniformBit, ProbDist.uniform, ProbDist.mk.injEq]
  funext b
  cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_bool, correlatedBits, Fintype.card_bool]
    <;> ring

private theorem correlatedBits_snd (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (correlatedBits r hr hr1).map Prod.snd = uniformBit := by
  simp only [ProbDist.map, uniformBit, ProbDist.uniform, ProbDist.mk.injEq]
  funext b
  cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_bool, correlatedBits, Fintype.card_bool]
    <;> ring

private theorem correlatedBits_swap (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (correlatedBits r hr hr1).map Prod.swap = correlatedBits r hr hr1 := by
  simp only [ProbDist.map, correlatedBits, ProbDist.mk.injEq]
  funext b
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_bool]

private theorem bit_marginal_product :
    toMeasure (uniformBit.prod uniformBit) = (toMeasure uniformBit).prod (toMeasure uniformBit) := by
  apply Measure.ext_of_singleton
  intro p
  rcases p with ⟨a,b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [toMeasure_singleton, Set.singleton_prod_singleton, ProbDist.prod]
  exact ENNReal.ofReal_mul (uniformBit.nonneg a)

private theorem correlatedBits_kl (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    klDiv (toMeasure (correlatedBits r hr hr1.le))
      ((toMeasure uniformBit).prod (toMeasure uniformBit)) = ENNReal.ofReal (signRate r) := by
  have hu (b : Bool) : uniformBit.pmf b = 1 / 2 := by norm_num [uniformBit, ProbDist.uniform]
  let Q := correlatedBits r hr hr1.le
  let R := uniformBit.prod uniformBit
  have hac : AbsCont Q R := fun b h => by
    have hc : R.pmf b = 1 / 4 := by simp [R, ProbDist.prod, hu]; norm_num
    rw [hc] at h
    norm_num at h
  rw [← bit_marginal_product]
  have hfin := klDiv_ne_top ((toMeasure_absCont_iff Q R).mpr hac) (Integrable.of_finite)
  rw [← ENNReal.ofReal_toReal hfin, ← klDivergence_eq_toReal_klDiv _ _ hac]
  congr 1
  have hplus : 0 < (1 + r) / 4 := by linarith
  have hminus : 0 < (1 - r) / 4 := by linarith
  unfold klDivergence
  simp only [Q, R, Fintype.sum_prod_type, Fintype.sum_bool, correlatedBits,
    Prod.fst, Prod.snd, Bool.false_eq_true, Bool.true_eq_false, ProbDist.prod, hu,
    ↓reduceIte, not_le.mpr hplus, not_le.mpr hminus, log2, signRate]
  have hlog2 : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  norm_num
  field_simp [hlog2] <;> ring

private def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The antipodal law supported at a vector and its negative. -/
noncomputable def antipodalLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (a : E) : Measure E :=
  (toMeasure uniformBit).map (fun b => sign b • a)

/-- The antipodal distribution has zero mean and the prescribed squared-norm moment. -/
theorem antipodal_moments {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (a : E) :
    (∫ x, x ∂(antipodalLaw a)) = 0 ∧
      (∫ x, ‖x‖ ^ 2 ∂(antipodalLaw a)) = ‖a‖ ^ 2 := by
  let f : Bool → E := fun b => sign b • a
  have hf : Measurable f := measurable_of_countable _
  have huv (b : Bool) : (toMeasure uniformBit).real {b} = (1 : ℝ) / 2 := by
    rw [measureReal_def, toMeasure_singleton, ENNReal.toReal_ofReal (uniformBit.nonneg b)]
    norm_num [uniformBit, ProbDist.uniform]
  constructor
  · change (∫ x, id x ∂((toMeasure uniformBit).map f)) = _
    rw [integral_map hf.aemeasurable continuous_id.aestronglyMeasurable]
    rw [integral_fintype Integrable.of_finite]
    simp [Fintype.sum_bool, f, sign, huv]
  · have hm : Measurable (fun x : E => ‖x‖ ^ 2) := by fun_prop
    change (∫ x, ‖x‖ ^ 2 ∂((toMeasure uniformBit).map f)) = _
    rw [integral_map hf.aemeasurable hm.aestronglyMeasurable]
    rw [integral_fintype Integrable.of_finite]
    simp [Fintype.sum_bool, f, sign, huv, smul_eq_mul]
    ring

/-- Theorem 1 for the actual Borel law supported on two equiprobable antipodes. -/
theorem antipodal_entropy_coupling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (a : E) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ Q : Measure (E × E), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = antipodalLaw a ∧ Q.map Prod.snd = antipodalLaw a ∧
      Q.map Prod.swap = Q ∧
      (∫ z : E × E, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ‖a‖ ^ 2 ∧
      klDiv Q ((antipodalLaw a).prod (antipodalLaw a)) ≤ ENNReal.ofReal (gaussianRate r) := by
  let f : Bool → E := fun b => sign b • a
  let g : Bool × Bool → E × E := Prod.map f f
  let Q₀ := toMeasure (correlatedBits r hr.le hr1.le)
  let Q := Q₀.map g
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable g := hf.prodMap hf
  have hQ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (Q₀.map g))
  refine ⟨Q, hQ, ?_, ?_, ?_, ?_, ?_⟩
  · change (Q₀.map g).map Prod.fst = (toMeasure uniformBit).map f
    rw [Measure.map_map measurable_fst hg, show Prod.fst ∘ g = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, ← toMeasure_map, correlatedBits_fst]
  · change (Q₀.map g).map Prod.snd = (toMeasure uniformBit).map f
    rw [Measure.map_map measurable_snd hg, show Prod.snd ∘ g = f ∘ Prod.snd from rfl,
      ← Measure.map_map hf measurable_snd, ← toMeasure_map, correlatedBits_snd]
  · change (Q₀.map g).map Prod.swap = Q₀.map g
    rw [Measure.map_map measurable_swap hg, show Prod.swap ∘ g = g ∘ Prod.swap from rfl,
      ← Measure.map_map hg measurable_swap, ← toMeasure_map, correlatedBits_swap]
  · have hm : Measurable (fun z : E × E => ⟪z.1, z.2⟫_ℝ) :=
      (continuous_inner : Continuous (fun z : E × E => ⟪z.1, z.2⟫_ℝ)).measurable
    change (∫ z : E × E, ⟪z.1, z.2⟫_ℝ ∂(Q₀.map g)) = _
    rw [integral_map hg.aemeasurable hm.aestronglyMeasurable]
    rw [integral_fintype Integrable.of_finite]
    simp only [Q₀, measureReal_def, toMeasure_singleton, ENNReal.toReal_ofReal
      ((correlatedBits r hr.le hr1.le).nonneg _), smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool, g, f, sign, correlatedBits, real_inner_self_eq_norm_sq] <;> ring
  · change klDiv (Q₀.map g) (((toMeasure uniformBit).map f).prod ((toMeasure uniformBit).map f)) ≤ _
    rw [map_prod_map _ _ hf hf]
    exact (klDiv_map_le Q₀ ((toMeasure uniformBit).prod (toMeasure uniformBit)) hg).trans
      (by rw [correlatedBits_kl r hr.le hr1]; exact ENNReal.ofReal_le_ofReal (signRate_le_gaussianRate hr.le hr1))

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
