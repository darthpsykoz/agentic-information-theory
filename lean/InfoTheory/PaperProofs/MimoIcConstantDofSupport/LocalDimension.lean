import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DimensionGeometry
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Exact pointwise dimension and common-radius bounds on large sets. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Exact dimensionality of a law, using Euclidean balls and natural
logarithms. -/
def IsExactDimensional {n : ℕ} (μ : Measure (Fin n → ℝ)) (β : ℝ) : Prop :=
  ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => Real.log ((μ (dimensionBall x r)).toReal) / Real.log r)
    (𝓝[>] 0) (𝓝 β)

private theorem dimensionBall_mem_nhds {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    dimensionBall x r ∈ 𝓝 x := by
  have hc : Continuous (fun y => realCoordinateDistance y x) := by
    unfold realCoordinateDistance
    fun_prop
  apply IsOpen.mem_nhds ((isOpen_Iio : IsOpen (Iio r)).preimage hc)
  have hx : realCoordinateDistance x x = 0 := by simp [realCoordinateDistance]
  change realCoordinateDistance x x < r
  rwa [hx]

private theorem pointMassBall_pos {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    {x : Fin n → ℝ} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < (μ (dimensionBall x r)).toReal :=
  ENNReal.toReal_pos ((μ.mem_support_iff_forall x).mp hx _ (dimensionBall_mem_nhds x hr)).ne'
    (measure_ne_top μ _)

theorem exactDimension_nonneg {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {β : ℝ} (h : IsExactDimensional μ β) : 0 ≤ β := by
  by_contra! hβ
  obtain ⟨x,hx⟩ := h.exists
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hr₁,hr₀⟩ := ((hx.eventually_lt_const hβ).and (hsmall.and hpos)).exists
  have hm₀ : 0 ≤ (μ (dimensionBall x r)).toReal := ENNReal.toReal_nonneg
  have hm₁ : (μ (dimensionBall x r)).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hh : 0 ≤ Real.log ((μ (dimensionBall x r)).toReal)/Real.log r :=
    div_nonneg_of_nonpos (Real.log_nonpos hm₀ hm₁) (Real.log_nonpos hr₀.le hr₁.le)
  exact (not_lt_of_ge hh) hr

/-- From exact dimensionality, pointwise upper and lower power bounds
hold simultaneously at all sufficiently small positive radii. -/
theorem exactDimension_pointwise_power {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {β q₁ q₂ : ℝ} (h : IsExactDimensional μ β) (h₁ : q₁ < β) (h₂ : β < q₂) :
    ∀ᵐ x ∂μ, ∃ η > 0, ∀ r ∈ Ioo 0 η,
      r^q₂ ≤ (μ (dimensionBall x r)).toReal ∧ (μ (dimensionBall x r)).toReal ≤ r^q₁ := by
  filter_upwards [h,μ.support_mem_ae] with x hx hsup
  have hball := (hx.eventually_const_lt h₁).and (hx.eventually_lt_const h₂)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp hball
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro r hr
  have hrδ := hr.2.trans_le (min_le_left _ _)
  have hr₁ := hr.2.trans_le (min_le_right _ _)
  have hR : r ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr.1] using hrδ
  have hh := hd ⟨hR,hr.1⟩
  let P := (μ (dimensionBall x r)).toReal
  have hP : 0 < P := pointMassBall_pos μ hsup hr.1
  have hl := Real.log_neg hr.1 hr₁
  have hlt₁ : Real.log P < q₁*Real.log r := (lt_div_iff_of_neg hl).mp hh.1
  have hlt₂ : q₂*Real.log r < Real.log P := (div_lt_iff_of_neg hl).mp hh.2
  have hx₁ : Real.log (r^q₁) = q₁*Real.log r := Real.log_rpow hr.1 q₁
  have hx₂ : Real.log (r^q₂) = q₂*Real.log r := Real.log_rpow hr.1 q₂
  exact ⟨((Real.log_lt_log_iff (Real.rpow_pos_of_pos hr.1 _) hP).mp (hx₂.trans_lt hlt₂)).le,
    ((Real.log_lt_log_iff hP (Real.rpow_pos_of_pos hr.1 _)).mp (hlt₁.trans_eq hx₁.symm)).le⟩

private noncomputable def dimensionGoodSet {n : ℕ} (μ : Measure (Fin n → ℝ))
    (q₁ q₂ R : ℝ) : Set (Fin n → ℝ) :=
  ⋂ r : ℚ, if (r : ℝ) ∈ Ioo 0 R then
    {x | (r : ℝ)^q₂ ≤ (μ (dimensionBall x r)).toReal ∧
        (μ (dimensionBall x r)).toReal ≤ (r : ℝ)^q₁} else Set.univ

private theorem dimensionGoodSet_measurable {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] (q₁ q₂ R : ℝ) : MeasurableSet (dimensionGoodSet μ q₁ q₂ R) := by
  apply MeasurableSet.iInter
  intro r
  by_cases hr : (r : ℝ) ∈ Ioo 0 R
  · rw [if_pos hr]
    have hm := (dimensionBall_mass_measurable μ (r : ℝ)).ennreal_toReal
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  · rw [if_neg hr]
    exact MeasurableSet.univ

private theorem dimensionGoodSet_anti_radius {n : ℕ} (μ : Measure (Fin n → ℝ)) (q₁ q₂ : ℝ) :
    Antitone (dimensionGoodSet μ q₁ q₂) := by
  intro R T hRT x hx
  refine Set.mem_iInter.mpr fun r => ?_
  by_cases h : (r : ℝ) ∈ Ioo 0 R
  · have ht : (r : ℝ) ∈ Ioo 0 T := ⟨h.1,h.2.trans_le hRT⟩
    simpa only [if_pos h,if_pos ht] using Set.mem_iInter.mp hx r
  · simp only [if_neg h,Set.mem_univ]

private theorem dimensionGoodSet_real_power {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] {q₁ q₂ R : ℝ} (hq₂ : 0 < q₂) (hR : R ≤ 1)
    {x : Fin n → ℝ} (hx : x ∈ dimensionGoodSet μ q₁ q₂ R) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    r^q₂ ≤ (μ (dimensionBall x r)).toReal ∧ (μ (dimensionBall x r)).toReal ≤ r^q₁ := by
  let P := (μ (dimensionBall x r)).toReal
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hmono : Monotone (fun t => (μ (dimensionBall x t)).toReal) :=
    fun _ _ huv => ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ h => h.trans_le huv))
  constructor
  · by_contra! h
    let t := P^(1/q₂)
    have ht : 0 ≤ t := Real.rpow_nonneg hP _
    have htp : t^q₂ = P := by
      rw [← Real.rpow_mul hP,div_mul_cancel₀ _ hq₂.ne',Real.rpow_one]
    have htr : t < r := by
      apply lt_of_not_ge
      intro hh
      have := Real.rpow_le_rpow hr.1.le hh hq₂.le
      rw [htp] at this
      exact (not_le_of_gt h) this
    obtain ⟨s,hs₁,hs₂⟩ := exists_rat_btwn htr
    have hs0 : 0 < (s : ℝ) := ht.trans_lt hs₁
    have hs : (s : ℝ) ∈ Ioo 0 R := ⟨hs0,hs₂.trans hr.2⟩
    have hg := Set.mem_iInter.mp hx s
    rw [if_pos hs] at hg
    have hgt := (Real.rpow_lt_rpow ht hs₁ hq₂).trans_le hg.1
    rw [htp] at hgt
    exact (not_lt_of_ge (hmono hs₂.le)) hgt
  · by_cases hq₁ : 0 < q₁
    · by_contra! h
      let t := P^(1/q₁)
      have ht : 0 ≤ t := Real.rpow_nonneg hP _
      have htp : t^q₁ = P := by
        rw [← Real.rpow_mul hP,div_mul_cancel₀ _ hq₁.ne',Real.rpow_one]
      have hrt : r < t := by
        apply lt_of_not_ge
        intro hh
        have := Real.rpow_le_rpow ht hh hq₁.le
        rw [htp] at this
        exact (not_le_of_gt h) this
      obtain ⟨s,hs₁,hs₂⟩ := exists_rat_btwn (lt_min hrt hr.2)
      have hs : (s : ℝ) ∈ Ioo 0 R := ⟨hr.1.trans hs₁,hs₂.trans_le (min_le_right _ _)⟩
      have hg := Set.mem_iInter.mp hx s
      rw [if_pos hs] at hg
      have hgt := hg.2.trans_lt (Real.rpow_lt_rpow hs.1.le (hs₂.trans_le (min_le_left _ _)) hq₁)
      rw [htp] at hgt
      exact (not_lt_of_ge (hmono hs₁.le)) hgt
    · have hneg : q₁ ≤ 0 := le_of_not_gt hq₁
      have hp : P ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
      apply hp.trans
      rw [Real.rpow_def_of_pos hr.1]
      exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
        (Real.log_nonpos hr.1.le (hr.2.le.trans hR)) hneg)

/-- Almost all of an exact-dimensional law lies in a single measurable
set on which the two pointwise power estimates hold at a common scale. -/
theorem exactDimension_large_power_set {n : ℕ} {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] {β q₁ q₂ η : ℝ} (h : IsExactDimensional μ β)
    (hq₂ : 0 < q₂) (h₁ : q₁ < β) (h₂ : β < q₂) (hη : 0 < η) :
    ∃ (A : Set (Fin n → ℝ)) (R : ℝ), MeasurableSet A ∧ 0 < R ∧
      1-η < (μ A).toReal ∧ ∀ x ∈ A, ∀ r ∈ Ioo 0 R,
        r^q₂ ≤ (μ (dimensionBall x r)).toReal ∧ (μ (dimensionBall x r)).toReal ≤ r^q₁ := by
  let R := fun k : ℕ => (1 : ℝ)/(k+1)
  let A := fun k : ℕ => dimensionGoodSet μ q₁ q₂ (R k)
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hRA : Antitone R := by
    intro a b hab
    change (1 : ℝ)/((b : ℝ)+1) ≤ (1 : ℝ)/((a : ℝ)+1)
    have ha : 0 < (a : ℝ)+1 := by positivity
    exact one_div_le_one_div_of_le ha (add_le_add (show (a : ℝ) ≤ b by exact_mod_cast hab) (le_refl 1))
  have hmono : Monotone A := fun _ _ h => dimensionGoodSet_anti_radius μ q₁ q₂ (hRA h)
  have hT : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAE : ∀ᵐ x ∂μ, x ∈ ⋃ k, A k := by
    filter_upwards [exactDimension_pointwise_power h h₁ h₂] with x hx
    obtain ⟨r,hr,hx⟩ := hx
    obtain ⟨k,hk⟩ := (hT.eventually_lt_const hr).exists
    apply mem_iUnion.mpr
    refine ⟨k,mem_iInter.mpr fun s => ?_⟩
    by_cases hs : (s : ℝ) ∈ Ioo 0 (R k)
    · rw [if_pos hs]
      exact hx s ⟨hs.1,hs.2.trans hk⟩
    · rw [if_neg hs]
      exact mem_univ _
  have hU : μ (⋃ k, A k) = 1 := by
    have hnull : μ (univ \ ⋃ k, A k) = 0 := by
      have hset : (univ \ ⋃ k, A k) = {x | x ∉ ⋃ k, A k} := by ext x; simp
      rw [hset]
      exact ae_iff.mp hAE
    rw [measure_eq_measure_of_null_sdiff (subset_univ _) hnull,measure_univ]
  have hmass := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at hmass
  have hReal : Tendsto (fun k : ℕ => (μ (A k)).toReal) atTop (𝓝 1) := by
    have ht := (ENNReal.continuousAt_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).tendsto.comp hmass
    change Tendsto (fun k : ℕ => (μ (A k)).toReal) atTop (𝓝 ((1 : ℝ≥0∞).toReal)) at ht
    simpa only [ENNReal.toReal_one] using ht
  obtain ⟨k,hk⟩ := (hReal.eventually_const_lt (show 1-η < 1 by linarith)).exists
  exact ⟨A k,R k,dimensionGoodSet_measurable μ _ _ _,hR k,hk,
    fun x hx r hr => dimensionGoodSet_real_power μ hq₂ (by
      change (1 : ℝ)/((k : ℝ)+1) ≤ 1
      apply (div_le_one (by positivity)).mpr
      have h : (0 : ℝ) ≤ k := by positivity
      linarith only [h]) hx hr⟩

/-- Lower local dimension of a Borel law, with the Euclidean balls used in
its quantization estimates. -/
noncomputable def lowerLocalDimension {n : ℕ} (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  liminf (fun r : ℝ => Real.log ((μ (dimensionBall x r)).toReal) / Real.log r) (𝓝[>] 0)

private theorem localDimension_pointwise_upperPower {n : ℕ} {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] {q γ : ℝ} (hq : 0 < q) (hqγ : q < γ)
    (hγ : ∀ᵐ x ∂μ, γ ≤ lowerLocalDimension μ x) :
    ∀ᵐ x ∂μ, ∃ R > 0, ∀ r ∈ Ioo 0 R, (μ (dimensionBall x r)).toReal ≤ r^q := by
  filter_upwards [hγ,μ.support_mem_ae] with x hx hs
  let f := fun r : ℝ => Real.log ((μ (dimensionBall x r)).toReal) / Real.log r
  have hb : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) f := by
    refine ⟨0,eventually_map.mpr ?_⟩
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hsmall,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with r hr hr₀
    have hmass : (μ (dimensionBall x r)).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    exact div_nonneg_of_nonpos (Real.log_nonpos ENNReal.toReal_nonneg hmass) (Real.log_nonpos hr₀.le hr.le)
  have hev := eventually_lt_of_lt_liminf (hqγ.trans_le hx) hb
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro r hr
  have hrδ := hr.2.trans_le (min_le_left _ _)
  have hr₁ := hr.2.trans_le (min_le_right _ _)
  have hR : r ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr.1] using hrδ
  have hh := hd ⟨hR,hr.1⟩
  have hP := pointMassBall_pos μ hs hr.1
  have hl := (lt_div_iff_of_neg (Real.log_neg hr.1 hr₁)).mp hh
  have hlog := Real.log_rpow hr.1 q
  change Real.log ((μ (dimensionBall x r)).toReal) < q * Real.log r at hl
  exact ((Real.log_lt_log_iff hP (Real.rpow_pos_of_pos hr.1 _)).mp (hl.trans_eq hlog.symm)).le

private theorem localPowerSet_measurable {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (q R : ℝ) : MeasurableSet {x | ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 R →
      (μ (dimensionBall x r)).toReal ≤ (r : ℝ)^q} := by
  classical
  rw [show {x | ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 R → (μ (dimensionBall x r)).toReal ≤ (r : ℝ)^q} =
    ⋂ r : ℚ, if (r : ℝ) ∈ Ioo 0 R then
      {x | (μ (dimensionBall x r)).toReal ≤ (r : ℝ)^q} else univ by
    ext x
    simp only [mem_setOf_eq,mem_iInter]
    exact forall_congr' (fun r => by by_cases hr : (r : ℝ) ∈ Ioo 0 R <;> simp [hr])]
  apply MeasurableSet.iInter
  intro r
  by_cases hr : (r : ℝ) ∈ Ioo 0 R
  · rw [ite_eq_left hr]
    exact measurableSet_le (dimensionBall_mass_measurable μ (r : ℝ)).ennreal_toReal measurable_const
  · rw [ite_eq_right hr]
    exact MeasurableSet.univ

private theorem localPowerSet_of_rat {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {q R : ℝ} (hq : 0 < q) {x : Fin n → ℝ}
    (hx : ∀ s : ℚ, (s : ℝ) ∈ Ioo 0 R → (μ (dimensionBall x s)).toReal ≤ (s : ℝ)^q)
    {r : ℝ} (hr : r ∈ Ioo 0 R) : (μ (dimensionBall x r)).toReal ≤ r^q := by
  by_contra! h
  let P := (μ (dimensionBall x r)).toReal
  let u := P^(1/q)
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hu : u^q = P := by rw [← Real.rpow_mul hP,div_mul_cancel₀ _ hq.ne',Real.rpow_one]
  have hru : r < u := by
    by_contra! hru
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hP _) hru hq.le
    rw [hu] at hh
    exact (not_le_of_gt h) hh
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (lt_min hru hr.2)
  have hs₀ := hr.1.trans hs
  have hmass : P ≤ (μ (dimensionBall x (s : ℝ))).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ h => h.trans_le hs.le))
  have hp := (hmass.trans (hx s ⟨hs₀,hs'.trans_le (min_le_right _ _)⟩)).trans_lt
    (Real.rpow_lt_rpow hs₀.le (hs'.trans_le (min_le_left _ _)) hq)
  rw [hu] at hp
  exact (lt_irrefl P) hp

/-- The lower local dimension bound yields a uniform small-ball estimate
on a measurable set of arbitrarily large measure. -/
theorem lowerLocalDimension_large_upper_power_set {n : ℕ} {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] {q γ η : ℝ} (hq : 0 < q) (hqγ : q < γ) (hη : 0 < η)
    (hγ : ∀ᵐ x ∂μ, γ ≤ lowerLocalDimension μ x) :
    ∃ (A : Set (Fin n → ℝ)) (R : ℝ), MeasurableSet A ∧ 0 < R ∧ 1-η < (μ A).toReal ∧
      ∀ x ∈ A, ∀ r ∈ Ioo 0 R, (μ (dimensionBall x r)).toReal ≤ r^q := by
  let R := fun k : ℕ => (1 : ℝ)/(k+1)
  let A := fun k : ℕ => {x | ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 (R k) →
    (μ (dimensionBall x r)).toReal ≤ (r : ℝ)^q}
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hA (k : ℕ) : MeasurableSet (A k) := localPowerSet_measurable μ q (R k)
  have hmono : Monotone A := by
    intro a b hab x hx r hr
    apply hx r
    exact ⟨hr.1,hr.2.trans_le (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (show (a : ℝ) ≤ b by exact_mod_cast hab) 1))⟩
  have hT : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAE : ∀ᵐ x ∂μ, x ∈ ⋃ k, A k := by
    filter_upwards [localDimension_pointwise_upperPower hq hqγ hγ] with x hx
    obtain ⟨r,hr,hx⟩ := hx
    obtain ⟨k,hk⟩ := (hT.eventually_lt_const hr).exists
    exact mem_iUnion.mpr ⟨k,fun s hs => hx s ⟨hs.1,hs.2.trans hk⟩⟩
  have hm : μ (⋃ k, A k) = 1 := (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hA)).mp hAE
  have hmass := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hm] at hmass
  have hr := (ENNReal.continuousAt_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).tendsto.comp hmass
  rw [ENNReal.toReal_one] at hr
  obtain ⟨k,hk⟩ := (hr.eventually_const_lt (show 1-η < 1 by linarith)).exists
  exact ⟨A k,R k,hA k,hR k,hk,fun _ hx _ hr => localPowerSet_of_rat hq hx hr⟩

open Lean in
run_cmd do
  for decl in #[``exactDimension_nonneg, ``exactDimension_pointwise_power,
      ``exactDimension_large_power_set, ``lowerLocalDimension_large_upper_power_set] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
