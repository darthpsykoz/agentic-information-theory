import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Bridge.ContinuityAndShearer
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Quantized observations and the lower mutual-information bound in Lemma 5. -/

open MeasureTheory ProbabilityTheory InfoTheory InfoTheory.Bridge
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- Mutual information of an actual joint law, in nats. -/
noncomputable def jointMutualInformation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) : ℝ≥0∞ :=
  InformationTheory.klDiv μ ((μ.map Prod.fst).prod (μ.map Prod.snd))

private noncomputable def measureFiniteLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] : ProbDist A where
  pmf a := (μ {a}).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), sum_measure_singleton]
    simp

private theorem toMeasure_measureFiniteLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] :
    toMeasure (measureFiniteLaw μ) = μ := by
  apply Measure.ext_of_singleton
  intro a
  rw [toMeasure_singleton]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

private noncomputable def pushFiniteLaw {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → A) (hf : Measurable f) : ProbDist A :=
  letI : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  measureFiniteLaw (μ.map f)

private theorem toMeasure_pushFiniteLaw {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → A) (hf : Measurable f) : toMeasure (pushFiniteLaw μ f hf) = μ.map f := by
  simp only [pushFiniteLaw, toMeasure_measureFiniteLaw]

private theorem pushFiniteLaw_map {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → A) (hf : Measurable f)
    (g : A → B) : (pushFiniteLaw μ f hf).map g =
      pushFiniteLaw μ (g ∘ f) ((measurable_of_countable g).comp hf) := by
  apply (toMeasure_eq_iff _ _).mp
  rw [toMeasure_map, toMeasure_pushFiniteLaw, toMeasure_pushFiniteLaw,
    Measure.map_map (measurable_of_countable g) hf]

private theorem pushFiniteLaw_integral {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → A) (hf : Measurable f) (cost : A → ℝ) :
    ∑ a, (pushFiniteLaw μ f hf).pmf a * cost a = ∫ ω, cost (f ω) ∂μ := by
  haveI : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [← integral_map hf.aemeasurable (measurable_of_countable cost).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl

private theorem finiteLaw_ext {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  funext a
  exact h a

private theorem probDist_map_fst {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (A × B)) :
    P.map Prod.fst = P.fst := by
  classical
  apply finiteLaw_ext
  intro a
  change (∑ x, if x.1 = a then P.pmf x else 0) = ∑ b, P.pmf (a, b)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

private theorem probDist_map_snd {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (A × B)) :
    P.map Prod.snd = P.snd := by
  classical
  apply finiteLaw_ext
  intro b
  change (∑ x, if x.2 = b then P.pmf x else 0) = ∑ a, P.pmf (a, b)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single b]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

private theorem toMeasure_probDist_prod {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : ProbDist A) (Q : ProbDist B) : toMeasure (P.prod Q) = (toMeasure P).prod (toMeasure Q) := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [toMeasure_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    toMeasure_singleton, toMeasure_singleton]
  exact ENNReal.ofReal_mul (P.nonneg a)

private theorem jointMutualInformation_finiteMap_le {X Y A B : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (f : X → A) (g : Y → B) (hf : Measurable f) (hg : Measurable g) :
    let P := pushFiniteLaw μ (Prod.map f g) (hf.prodMap hg)
    ENNReal.ofReal (Real.log 2 * mutualInfo P) ≤ jointMutualInformation μ := by
  intro P
  have hP : toMeasure P = μ.map (Prod.map f g) := toMeasure_pushFiniteLaw _ _ _
  have hq : toMeasure P.fst = (μ.map Prod.fst).map f := by
    rw [← probDist_map_fst, toMeasure_map, hP,
      Measure.map_map measurable_fst (hf.prodMap hg), Measure.map_map hf measurable_fst]
    rfl
  have hr : toMeasure P.snd = (μ.map Prod.snd).map g := by
    rw [← probDist_map_snd, toMeasure_map, hP,
      Measure.map_map measurable_snd (hf.prodMap hg), Measure.map_map hg measurable_snd]
    rfl
  have hD := InformationTheory.klDiv_map_le μ ((μ.map Prod.fst).prod (μ.map Prod.snd)) (hf.prodMap hg)
  haveI : IsProbabilityMeasure (μ.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  rw [← hP, ← Measure.map_prod_map _ _ hf hg, ← hq, ← hr, ← toMeasure_probDist_prod] at hD
  have hKL := klDivergence_eq_toReal_klDiv P (P.fst.prod P.snd) (absCont_prod_marginals P)
  rw [← mutualInfo_eq_klDivergence] at hKL
  refine le_trans ?_ hD
  rw [hKL]
  exact ENNReal.ofReal_toReal_le

/-- The finite box used to store the integer parts of the bounded input. -/
abbrev QuantizerBox (B : ℕ) := {z : ℤ // z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ)}

/-- Clamp the receiver's integer estimate to the known range of the input's
integer part. On that input range, the clamp is the identity. -/
noncomputable def clippedFloor (B : ℕ) (x : ℝ) : QuantizerBox B :=
  ⟨max (-(B : ℤ)) (min (B : ℤ) ⌊x⌋), Finset.mem_Icc.mpr
    ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩⟩

private theorem clippedFloor_measurable (B : ℕ) : Measurable (clippedFloor B) := by
  refine Measurable.subtype_mk ?_
  exact measurable_const.max (measurable_const.min Int.measurable_floor)

private theorem clippedFloor_val_of_inside (B : ℕ) (x : ℝ)
    (h₁ : -(B : ℤ) ≤ ⌊x⌋) (h₂ : ⌊x⌋ ≤ (B : ℤ)) : (clippedFloor B x).val = ⌊x⌋ := by
  simp [clippedFloor, min_eq_right h₂, max_eq_right h₁]

/-- Coordinatewise integer quantization at resolution lambda, encoded in a
finite box. Values within the box are kept exactly. -/
noncomputable def clippedQuantizer {n : ℕ} (B : ℕ) (scale : ℝ) (x : Fin n → ℝ) : Fin n → QuantizerBox B :=
  fun i => clippedFloor B (scale * x i)

private theorem clippedQuantizer_measurable {n : ℕ} (B : ℕ) (scale : ℝ) :
    Measurable (clippedQuantizer (n := n) B scale) :=
  measurable_pi_iff.mpr fun i => (clippedFloor_measurable B).comp
    (measurable_const.mul (measurable_pi_apply i))

/-- The box-encoded quantized entropy in nats. -/
noncomputable def clippedQuantizedEntropy {n : ℕ} (B : ℕ) (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν] : ℝ :=
  Real.log 2 * shannonEntropy (pushFiniteLaw ν (clippedQuantizer B scale) (clippedQuantizer_measurable B scale))

/-- The countable Shannon entropy of the actual coordinatewise integer parts
at resolution scale, in nats. For bounded inputs the sum has finite support. -/
noncomputable def floorQuantizedEntropy {n : ℕ} (scale : ℝ) (ν : Measure (Fin n → ℝ)) : ℝ :=
  let law := ν.map (fun x i => ⌊scale * x i⌋)
  ∑' z : Fin n → ℤ, -(law {z}).toReal * Real.log (law {z}).toReal

/-- The finite alphabet merely relabels the actual integer parts. -/
theorem clippedQuantizedEntropy_eq {n B : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (hB : ∀ᵐ x ∂ν, ∀ i, -(B : ℤ) ≤ ⌊scale * x i⌋ ∧ ⌊scale * x i⌋ ≤ (B : ℤ)) :
    clippedQuantizedEntropy B scale ν = floorQuantizedEntropy scale ν := by
  classical
  let q := clippedQuantizer (n := n) B scale
  have hq : Measurable q := clippedQuantizer_measurable B scale
  let val (x : Fin n → QuantizerBox B) : Fin n → ℤ := fun i => (x i).val
  have hinj : Function.Injective val := by
    intro x y h
    funext i
    exact Subtype.val_injective (congrFun h i)
  let P := pushFiniteLaw ν q hq
  have hLaw : ν.map (fun x i => ⌊scale * x i⌋) = (toMeasure P).map val := by
    rw [toMeasure_pushFiniteLaw, Measure.map_map (measurable_of_countable val) hq]
    apply Measure.map_congr
    filter_upwards [hB] with x hx
    funext i
    exact (clippedFloor_val_of_inside B (scale * x i) (hx i).1 (hx i).2).symm
  let S := Finset.univ.image val
  have hout (z : Fin n → ℤ) (hz : z ∉ S) : (toMeasure P).map val {z} = 0 := by
    have hpre : val ⁻¹' {z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hz (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    rw [Measure.map_apply (measurable_of_countable val) (measurableSet_singleton _), hpre,
      measure_empty]
  have hm (x : Fin n → QuantizerBox B) : ((toMeasure P).map val {val x}).toReal = P.pmf x := by
    have hpre : val ⁻¹' {val x} = {x} := by
      ext y
      simp [hinj.eq_iff]
    rw [Measure.map_apply (measurable_of_countable val) (measurableSet_singleton _),
      hpre, toMeasure_singleton, ENNReal.toReal_ofReal (P.nonneg x)]
  unfold floorQuantizedEntropy
  rw [hLaw, tsum_eq_sum (s := S) (fun z hz => by rw [hout z hz]; simp), Finset.sum_image hinj.injOn]
  change Real.log 2 * shannonEntropy P = _
  simp_rw [hm]
  rw [shannonEntropy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rcases (P.nonneg x).eq_or_lt with hx | hx
  · simp [← hx, negPLogP]
  · simp only [negPLogP, not_le.mpr hx, ite_false, log2]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    <;> ring

/-- The floor error in Appendix A, before taking expectations. -/
theorem floor_difference_le (x y : ℝ) : |(⌊x⌋ : ℝ) - ⌊y⌋| ≤ |x - y| + 1 := by
  rw [abs_le]
  constructor
  · linarith [Int.floor_le x, Int.lt_floor_add_one y, Int.floor_le y, Int.lt_floor_add_one x,
      abs_nonneg (x-y), le_abs_self (y-x), abs_sub_comm y x]
  · linarith [Int.floor_le x, Int.lt_floor_add_one y, le_abs_self (x-y)]

private theorem clip_integer_error_le (B : ℕ) (q r : ℤ) (hl : -(B : ℤ) ≤ q)
    (hr : q ≤ (B : ℤ)) :
    |q - max (-(B : ℤ)) (min (B : ℤ) r)| ≤ |q - r| := by
  rcases lt_or_ge r (-(B : ℤ)) with h | h
  · rw [min_eq_right (by omega), max_eq_left h.le,
      abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    omega
  rcases le_or_gt r (B : ℤ) with h' | h'
  · rw [min_eq_right h', max_eq_right h]
  · rw [min_eq_left h'.le, max_eq_right (by omega),
      abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
    omega

private theorem encodeInt_le (z : ℤ) : Equiv.intEquivNat z ≤ 2 * z.natAbs := by
  cases z with
  | ofNat k => change 2 * k ≤ 2 * k; exact le_rfl
  | negSucc k => change 2 * k + 1 ≤ 2 * (k + 1); omega

private theorem finite_integer_entropy_bound (B : ℕ) (P : ProbDist (QuantizerBox B)) :
    shannonEntropy P ≤ ∑ z, P.pmf z * (2 * |(z.val : ℝ)| + 1) := by
  classical
  let e (z : QuantizerBox B) := Equiv.intEquivNat z.val
  let a (z : QuantizerBox B) := (1 / 2 : ℝ) ^ (e z + 1)
  have ha (z) : 0 < a z := by dsimp [a]; positivity
  have hinj : Function.Injective e := Equiv.intEquivNat.injective.comp Subtype.val_injective
  have hmass : ∑ z, a z ≤ 1 := by
    let S := Finset.univ.image e
    have hS : ∑ k ∈ S, (1 / 2 : ℝ)^k ≤ 2 := by
      have hsub : S ⊆ Finset.range (S.sup id + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_geometric_two_le _)
    have heq : ∑ k ∈ S, (1 / 2 : ℝ)^k = ∑ z, (1 / 2 : ℝ)^(e z) :=
      Finset.sum_image hinj.injOn
    simp only [a, pow_succ, ← Finset.sum_mul]
    rw [← heq]
    linarith
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hterm (z : QuantizerBox B) : Real.log 2 * negPLogP (P.pmf z) ≤
      Real.log 2 * (P.pmf z * (2 * |(z.val : ℝ)| + 1)) + (a z - P.pmf z) := by
    rcases (P.nonneg z).eq_or_lt with hz | hz
    · simp [← hz, negPLogP, (ha z).le]
    have h := Real.log_le_sub_one_of_pos (div_pos (ha z) hz)
    rw [Real.log_div (ha z).ne' hz.ne'] at h
    have hil : Real.log (a z) = -(e z + 1 : ℕ) * Real.log 2 := by
      change Real.log ((1 / 2 : ℝ) ^ (e z + 1)) = _
      rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
      push_cast
      ring
    rw [hil] at h
    have hmul := mul_le_mul_of_nonneg_left h hz.le
    simp only [mul_sub, mul_div_cancel₀ _ hz.ne', mul_one, Nat.cast_add, Nat.cast_one] at hmul
    have heb : (e z : ℝ) ≤ 2 * |(z.val : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast encodeInt_le z.val
    have hp := mul_le_mul_of_nonneg_left (add_le_add_right heb 1)
      (mul_nonneg hlog.le hz.le)
    have hleft : Real.log 2 * negPLogP (P.pmf z) = -P.pmf z * Real.log (P.pmf z) := by
      simp only [negPLogP, not_le.mpr hz, ite_false, log2]
      field_simp [hlog.ne'] <;> ring
    rw [hleft]
    nlinarith only [hmul, hp]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun z _ => hterm z
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, P.sum_one, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  apply le_of_mul_le_mul_left _ hlog
  unfold shannonEntropy
  linarith

private def boxDifference {B : ℕ} (q a : QuantizerBox B) : QuantizerBox (2 * B) :=
  ⟨q.val - a.val, Finset.mem_Icc.mpr (by
    have hq := Finset.mem_Icc.mp q.property
    have ha := Finset.mem_Icc.mp a.property
    push_cast
    omega)⟩

private theorem abs_residual_le {B : ℕ} (x y : ℝ)
    (hl : -(B : ℤ) ≤ ⌊x⌋) (hr : ⌊x⌋ ≤ (B : ℤ)) :
    |((boxDifference (clippedFloor B x) (clippedFloor B y)).val : ℝ)| ≤ |y - x| + 1 := by
  change |(((clippedFloor B x).val - (clippedFloor B y).val : ℤ) : ℝ)| ≤ _
  rw [clippedFloor_val_of_inside B x hl hr]
  have hclip := clip_integer_error_le B ⌊x⌋ ⌊y⌋ hl hr
  have hcast : |((⌊x⌋ - max (-(B : ℤ)) (min (B : ℤ) ⌊y⌋) : ℤ) : ℝ)| ≤
      |((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)| := by exact_mod_cast hclip
  exact hcast.trans (by simpa [abs_sub_comm] using floor_difference_le x y)

set_option maxHeartbeats 900000 in
/-- The lower half of Lemma 5 with a dimension-only constant. The law is
the actual real input–output law. Only the unit first absolute moment of
each noise coordinate is used. The integer range bound ensures that the
finite encoding of the input's integer part does not change its entropy. -/
theorem quantizedObservation_lowerBound {n B : ℕ} (scale : ℝ)
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    (hB : ∀ᵐ t ∂μ, ∀ i, -(B : ℤ) ≤ ⌊scale * t.1 i⌋ ∧ ⌊scale * t.1 i⌋ ≤ (B : ℤ))
    (hint : ∀ i, Integrable (fun t => |t.2 i - scale * t.1 i|) μ)
    (hMom : ∀ i, (∫ t, |t.2 i - scale * t.1 i| ∂μ) ≤ 1) :
    letI : IsProbabilityMeasure (μ.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    ENNReal.ofReal (clippedQuantizedEntropy B scale (μ.map Prod.fst) - 5 * n * Real.log 2) ≤
      jointMutualInformation μ := by
  let q := clippedQuantizer (n := n) B scale
  let a : (Fin n → ℝ) → (Fin n → QuantizerBox B) := fun y i => clippedFloor B (y i)
  have hq : Measurable q := clippedQuantizer_measurable B scale
  let P := pushFiniteLaw (μ.map Prod.fst) q hq
  have ha : Measurable a :=
    measurable_pi_iff.mpr fun i => (clippedFloor_measurable B).comp (measurable_pi_apply i)
  let iq := Prod.map q a
  have hiq : Measurable iq := hq.prodMap ha
  let J := pushFiniteLaw μ iq hiq
  let err (xy : (Fin n → QuantizerBox B) × (Fin n → QuantizerBox B)) :
      Fin n → QuantizerBox (2 * B) := fun i => boxDifference (xy.1 i) (xy.2 i)
  let T := J.map (fun xy => (err xy, xy.2))
  have heq : shannonEntropy J = shannonEntropy T := by
    refine (shannonEntropy_map_injective J ?_).symm
    intro x y he
    have hs : x.2 = y.2 := congrArg
      (fun t : (Fin n → QuantizerBox (2 * B)) × (Fin n → QuantizerBox B) => t.2) he
    have hf : x.1 = y.1 := by
      funext i
      apply Subtype.ext
      have ht := congrArg (fun v => ((v.1 i : QuantizerBox (2 * B))).val) he
      change (x.1 i).val - (x.2 i).val = (y.1 i).val - (y.2 i).val at ht
      rw [hs] at ht
      omega
    exact Prod.ext hf hs
  have hP : J.fst = P := by
    apply (toMeasure_eq_iff _ _).mp
    rw [← probDist_map_fst, pushFiniteLaw_map, toMeasure_pushFiniteLaw, toMeasure_pushFiniteLaw,
      Measure.map_map hq measurable_fst]
    rfl
  have hT₁ : T.fst = J.map err := by
    rw [← probDist_map_fst]
    exact map_comp_eq _ _ _
  have hT₂ : T.snd = J.snd := by
    rw [← probDist_map_snd, ← probDist_map_snd]
    exact map_comp_eq _ _ _
  have hent : shannonEntropy J ≤ shannonEntropy (J.map err) + shannonEntropy J.snd := by
    simpa only [← heq, hT₁, hT₂] using shannonEntropy_subadd T
  have hbound (i : Fin n) :
      shannonEntropy ((J.map err).map (fun d => d i)) ≤ 5 := by
    refine (finite_integer_entropy_bound _ _).trans ?_
    rw [map_comp_eq, pushFiniteLaw_map, pushFiniteLaw_integral]
    have hrel : ∀ᵐ t ∂μ, 2 * |(((err (iq t) i).val : ℤ) : ℝ)| + 1 ≤
        2 * |t.2 i - scale * t.1 i| + 3 := by
      filter_upwards [hB] with t ht
      have hb := abs_residual_le (B := B) (scale * t.1 i) (t.2 i) (ht i).1 (ht i).2
      change 2 * |((boxDifference (clippedFloor B (scale * t.1 i))
        (clippedFloor B (t.2 i))).val : ℝ)| + 1 ≤ _
      linarith
    have hI : Integrable (fun t => 2 * |t.2 i - scale * t.1 i| + 3) μ :=
      ((hint i).const_mul 2).add (integrable_const 3)
    let d (t : (Fin n → ℝ) × (Fin n → ℝ)) := err (iq t) i
    let cost (z : QuantizerBox (2 * B)) : ℝ := 2 * |(z.val : ℝ)| + 1
    have hd : Measurable d :=
      (measurable_of_countable (fun xy => err xy i)).comp hiq
    haveI : IsProbabilityMeasure (μ.map d) :=
      (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
    have hfinite : Integrable cost (μ.map d) := Integrable.of_finite
    have hI' : Integrable (cost ∘ d) μ :=
      (integrable_map_measure (measurable_of_countable cost).aestronglyMeasurable
        hd.aemeasurable).mp hfinite
    refine (integral_mono_ae hI' hI hrel).trans ?_
    rw [integral_add ((hint i).const_mul 2) (integrable_const 3), integral_const_mul]
    simp
    linarith [hMom i]
  have hE : shannonEntropy (J.map err) ≤ 5 * n := by
    calc
      _ ≤ ∑ i : Fin n, shannonEntropy ((J.map err).map (fun d => d i)) :=
        shannonEntropy_pi_le_sum n _
      _ ≤ ∑ _ : Fin n, (5 : ℝ) := Finset.sum_le_sum fun i _ => hbound i
      _ = _ := by simp [mul_comm]
  have hMI : shannonEntropy P - 5 * n ≤ mutualInfo J := by
    unfold mutualInfo
    rw [hP]
    linarith
  rw [show clippedQuantizedEntropy B scale (μ.map Prod.fst) - 5 * n * Real.log 2 =
    Real.log 2 * (shannonEntropy P - 5 * n) by unfold clippedQuantizedEntropy P q; ring]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMI (Real.log_nonneg (by norm_num)))).trans
    (jointMutualInformation_finiteMap_le μ q a hq ha)

private theorem standardNormal_abs_moment :
    Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) ∧
      (∫ z, |z| ∂gaussianReal 0 1) ≤ 1 := by
  have h₁ : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
    simpa only [id, Real.norm_eq_abs] using
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)).norm
  have h₂ : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hvariance := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun z : ℝ => z) measurable_id.aemeasurable,
    integral_id_gaussianReal] at hvariance
  have hvar : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by simpa using hvariance
  refine ⟨h₁, ?_⟩
  calc
    _ ≤ ∫ z : ℝ, (z ^ 2 + 1) / 2 ∂gaussianReal 0 1 := by
      apply integral_mono h₁ ((h₂.add (integrable_const 1)).div_const 2)
      intro z
      change |z| ≤ (z ^ 2 + 1) / 2
      have hs := sq_nonneg (|z| - 1)
      rw [sub_sq, sq_abs] at hs
      linarith
    _ = 1 := by rw [integral_div, integral_add h₂ (integrable_const 1), hvar]; norm_num

/-- The actual joint law of a real vector and its observation after scaling
and independent standard Gaussian noise. -/
noncomputable def quantizationGaussianJoint {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (ν.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map
    (fun t => (t.1, fun i => scale * t.1 i + t.2 i))

private theorem gaussianObservationMap_measurable (n : ℕ) (scale : ℝ) :
    Measurable (fun t : (Fin n → ℝ) × (Fin n → ℝ) =>
      (t.1, fun i => scale * t.1 i + t.2 i)) := by
  fun_prop

noncomputable instance quantizationGaussianJoint_prob {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (quantizationGaussianJoint scale ν) :=
  (Measure.isProbabilityMeasure_map_iff (gaussianObservationMap_measurable n scale).aemeasurable).mpr
    inferInstance

private theorem quantizationGaussianJoint_map_fst {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν] :
    (quantizationGaussianJoint scale ν).map Prod.fst = ν := by
  rw [quantizationGaussianJoint, Measure.map_map measurable_fst
    (gaussianObservationMap_measurable n scale)]
  simp only [Function.comp_def, Measure.map_fst_prod, measure_univ, one_smul]

private theorem quantizationGaussianJoint_residualLaw {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν] (i : Fin n) :
    (quantizationGaussianJoint scale ν).map
      (fun t => t.2 i - scale * t.1 i) = gaussianReal 0 1 := by
  let G := Measure.pi fun _ : Fin n => gaussianReal 0 1
  rw [quantizationGaussianJoint, Measure.map_map (by fun_prop)
    (gaussianObservationMap_measurable n scale)]
  change (ν.prod G).map (fun t => scale * t.1 i + t.2 i - scale * t.1 i) = _
  simp_rw [add_sub_cancel_left]
  have he := (Measure.map_map (measurable_pi_apply i) measurable_snd (μ := ν.prod G)).symm
  change (ν.prod G).map (Function.eval i ∘ Prod.snd) = _
  rw [he, Measure.map_snd_prod, measure_univ, one_smul]
  simp [G, Measure.pi_map_eval]

/-- The lower half of the Gaussian quantization lemma for bounded real inputs,
with the uniform constant 5 n log 2. The finite encoding leaves the input
quantizer unchanged almost surely. -/
theorem quantizedGaussianObservation_lowerBound {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (R : ℝ) (hR : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R) :
    ∃ B : ℕ, (∀ᵐ x ∂ν, ∀ i, -(B : ℤ) ≤ ⌊scale * x i⌋ ∧ ⌊scale * x i⌋ ≤ (B : ℤ)) ∧
      ENNReal.ofReal (clippedQuantizedEntropy B scale ν - 5 * n * Real.log 2) ≤
        jointMutualInformation (quantizationGaussianJoint scale ν) := by
  obtain ⟨B, hB⟩ := exists_nat_gt (|scale| * R + 1)
  have hbox : ∀ᵐ x ∂ν, ∀ i, -(B : ℤ) ≤ ⌊scale * x i⌋ ∧ ⌊scale * x i⌋ ≤ (B : ℤ) := by
    filter_upwards [hR] with x hx
    intro i
    have hab : |scale * x i| ≤ |scale| * R := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg scale)
    have hlo : -(B : ℝ) ≤ (⌊scale * x i⌋ : ℝ) := by
      linarith [Int.lt_floor_add_one (scale * x i), neg_abs_le (scale * x i)]
    have hhi : (⌊scale * x i⌋ : ℝ) ≤ (B : ℝ) := by
      linarith [Int.floor_le (scale * x i), le_abs_self (scale * x i)]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let μ := quantizationGaussianJoint scale ν
  have hfst := quantizationGaussianJoint_map_fst scale ν
  have hpres : MeasurePreserving Prod.fst μ ν := ⟨measurable_fst, hfst⟩
  have hbox' : ∀ᵐ t ∂μ, ∀ i, -(B : ℤ) ≤ ⌊scale * t.1 i⌋ ∧ ⌊scale * t.1 i⌋ ≤ (B : ℤ) :=
    hpres.quasiMeasurePreserving.ae hbox
  have hres (i : Fin n) : MeasurePreserving (fun t => t.2 i - scale * t.1 i) μ (gaussianReal 0 1) :=
    ⟨by fun_prop, quantizationGaussianJoint_residualLaw scale ν i⟩
  have hint (i) : Integrable (fun t : (Fin n → ℝ) × (Fin n → ℝ) => |t.2 i - scale * t.1 i|) μ := by
    apply (integrable_map_measure (g := fun z : ℝ => |z|) continuous_abs.measurable.aestronglyMeasurable
      (hres i).measurable.aemeasurable).mp
    rw [(hres i).map_eq]
    exact standardNormal_abs_moment.1
  have hMom (i) : (∫ t : (Fin n → ℝ) × (Fin n → ℝ), |t.2 i - scale * t.1 i| ∂μ) ≤ 1 := by
    rw [← integral_map (hres i).measurable.aemeasurable continuous_abs.measurable.aestronglyMeasurable,
      (hres i).map_eq]
    exact standardNormal_abs_moment.2
  refine ⟨B, hbox, ?_⟩
  have hp := quantizedObservation_lowerBound scale μ hbox' hint hMom
  simpa only [μ, hfst] using hp

/-- The lower estimate of Lemma 5 for the manuscript's countable output
quantizer, expressed on the actual Gaussian input–output law. -/
theorem floorQuantizedGaussian_lowerBound {n : ℕ} (scale : ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (R : ℝ) (hR : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R) :
    ENNReal.ofReal (floorQuantizedEntropy scale ν - 5 * n * Real.log 2) ≤
      jointMutualInformation (quantizationGaussianJoint scale ν) := by
  obtain ⟨B, hB, h⟩ := quantizedGaussianObservation_lowerBound scale ν R hR
  rwa [← clippedQuantizedEntropy_eq scale ν hB]

end InfoTheory.PaperProofs.MimoIcConstantDof
