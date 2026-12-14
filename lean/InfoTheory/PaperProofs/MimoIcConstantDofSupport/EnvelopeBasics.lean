import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConfigurationDimensions
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Attainment, convexity, and elementary bounds for the alignment envelope. -/

open scoped BigOperators Topology
open Filter Set

namespace InfoTheory.PaperProofs.MimoIcConstantDof

private abbrev Weights (M N : ℕ) := DimensionPair M N → ℝ

private def meanX {M N : ℕ} (w : Weights M N) : ℝ := ∑ p, w p * p.1.val
private def meanY {M N : ℕ} (w : Weights M N) : ℝ := ∑ p, w p * p.2.val

private def weightsAt (K M N : ℕ) (x : ℝ) : Set (Weights M N) :=
  {w | (∀ p, 0 ≤ w p) ∧ (∀ p, ¬ Attainable K M N p → w p = 0) ∧
    (∑ p, w p) = 1 ∧ meanX w = x}

private def heightsAt (K M N : ℕ) (x : ℝ) : Set ℝ :=
  meanY '' weightsAt K M N x

private theorem envelope_eq_sInf {K M N : ℕ} (x : ℝ) :
    envelope K M N x = sInf (heightsAt K M N x) := by
  unfold envelope
  congr 1
  ext y
  constructor
  · rintro ⟨w, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨w, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩
  · rintro ⟨w, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩
    exact ⟨w, h₁, h₂, h₃, h₄, h₅⟩

private theorem continuous_meanX (M N : ℕ) : Continuous (meanX (M := M) (N := N)) := by
  unfold meanX
  fun_prop

private theorem continuous_meanY (M N : ℕ) : Continuous (meanY (M := M) (N := N)) := by
  unfold meanY
  fun_prop

private theorem isCompact_weightsAt (K M N : ℕ) (x : ℝ) :
    IsCompact (weightsAt K M N x) := by
  have h₁ : IsClosed {w : Weights M N | ∀ p, 0 ≤ w p} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
  have h₂ : IsClosed {w : Weights M N | ∀ p, ¬ Attainable K M N p → w p = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply p) continuous_const
  have h₃ : IsClosed {w : Weights M N | (∑ p, w p) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h₄ : IsClosed {w : Weights M N | meanX w = x} :=
    isClosed_eq (continuous_meanX M N) continuous_const
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : Weights M N)) (b := (1 : Weights M N)))
    (by simpa [weightsAt, Set.ofPred_and] using h₁.inter (h₂.inter (h₃.inter h₄))) ?_
  intro w hw
  refine ⟨hw.1, fun p => ?_⟩
  change w p ≤ 1
  rw [← hw.2.2.1]
  exact Finset.single_le_sum (fun q _ => hw.1 q) (Finset.mem_univ p)

private theorem mix_weights {K M N : ℕ} {p q : DimensionPair M N}
    (hp : Attainable K M N p) (hq : Attainable K M N q)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1-t) * p.2.val + t * q.2.val ∈ heightsAt K M N ((1-t) * p.1.val + t * q.1.val) := by
  classical
  let w (i : DimensionPair M N) := (if i = p then 1-t else 0) + (if i = q then t else 0)
  have hsingle (r : DimensionPair M N) (c : ℝ) (f : DimensionPair M N → ℝ) :
      (∑ i, (if i = r then c else 0) * f i) = c * f r := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum (f : DimensionPair M N → ℝ) :
      (∑ i, w i * f i) = (1-t) * f p + t * f q := by
    simp_rw [w, add_mul, Finset.sum_add_distrib]
    rw [hsingle, hsingle]
  refine ⟨w, ⟨fun i => ?_, fun i hi => ?_, ?_, ?_⟩, ?_⟩
  · unfold w
    split_ifs <;> linarith
  · have hi₁ : i ≠ p := by rintro rfl; exact hi hp
    have hi₂ : i ≠ q := by rintro rfl; exact hi hq
    simp [w, hi₁, hi₂]
  · simpa using hsum (fun _ => 1)
  · exact hsum (fun i => i.1.val)
  · exact hsum (fun i => i.2.val)

private theorem envelope_isLeast {K M N : ℕ} (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (M : ℝ)) :
    IsLeast (heightsAt K M N x) (envelope K M N x) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hmix := mix_weights (attainable_origin K M N) (attainable_full K M N)
    (div_nonneg hx.1 hMp.le) ((div_le_one hMp).mpr hx.2)
  have hn : (heightsAt K M N x).Nonempty := by
    have he : (1 - x / (M : ℝ)) * (origin M N).1.val + (x / M) * (full M N).1.val = x := by
      simp [origin, full, hMp.ne']
    rw [he] at hmix
    exact ⟨_, hmix⟩
  obtain ⟨y, hy⟩ := ((isCompact_weightsAt K M N x).image
    (continuous_meanY M N)).exists_isLeast hn
  have hy' : IsLeast (heightsAt K M N x) y := hy
  rw [envelope_eq_sInf x, hy'.csInf_eq]
  exact hy'

/-- The lower envelope is a minimum over admissible convex weights. -/
theorem envelope_minimum {K M N : ℕ} (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (M : ℝ)) :
    ∃ w : DimensionPair M N → ℝ,
      (∀ p, 0 ≤ w p) ∧ (∀ p, ¬ Attainable K M N p → w p = 0) ∧
        (∑ p, w p) = 1 ∧ (∑ p, w p * p.1.val) = x ∧
        (∑ p, w p * p.2.val) = envelope K M N x := by
  obtain ⟨w, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := (envelope_isLeast (K := K) (N := N) hM hx).1
  exact ⟨w, h₁, h₂, h₃, h₄, h₅⟩

/-- Convexity of the lower boundary of the attainable dimension pairs. -/
theorem envelope_convex {K M N : ℕ} (hM : 0 < M) :
    ConvexOn ℝ (Set.Icc 0 (M : ℝ)) (envelope K M N) := by
  refine ⟨convex_Icc 0 _, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨u, hu, huY⟩ := (envelope_isLeast (K := K) (N := N) hM hx).1
  obtain ⟨v, hv, hvY⟩ := (envelope_isLeast (K := K) (N := N) hM hy).1
  have hz : a * x + b * y ∈ Set.Icc 0 (M : ℝ) :=
    (convex_Icc 0 (M : ℝ)) hx hy ha hb hab
  change envelope K M N (a*x + b*y) ≤ a * envelope K M N x + b * envelope K M N y
  apply (envelope_isLeast hM hz).2
  let w (p : DimensionPair M N) := a * u p + b * v p
  have hsum (f : DimensionPair M N → ℝ) :
      (∑ p, w p * f p) = a * (∑ p, u p * f p) + b * (∑ p, v p * f p) := by
    simp_rw [w, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨w, ⟨fun p => add_nonneg (mul_nonneg ha (hu.1 p)) (mul_nonneg hb (hv.1 p)),
    fun p hp => by simp [w, hu.2.1 p hp, hv.2.1 p hp], ?_, ?_⟩, ?_⟩
  · have h := hsum (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hu.2.2.1, hv.2.2.1, mul_one, mul_one, hab]
  · change (∑ p, w p * p.1.val) = a * x + b * y
    rw [hsum (fun p => p.1.val)]
    exact congrArg₂ (fun s t => a*s + b*t) hu.2.2.2 hv.2.2.2
  · change (∑ p, w p * p.2.val) = _
    rw [hsum (fun p => p.2.val)]
    exact congrArg₂ (fun s t => a*s + b*t) huY hvY

private theorem envelope_nonneg {K M N : ℕ} (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (M : ℝ)) : 0 ≤ envelope K M N x := by
  obtain ⟨w, hw, hwY⟩ := (envelope_isLeast (K := K) (N := N) hM hx).1
  rw [← hwY]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hw.1 p) (by positivity)

private theorem envelope_endpoint_bounds {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (M : ℝ)) :
    let r : ℝ := (min N ((K-1)*M) : ℕ)
    r * (1 - ((M : ℝ) - x)) ≤ envelope K M N x ∧
      envelope K M N x ≤ r * (x / M) := by
  let r : ℕ := min N ((K-1)*M)
  let q : DimensionPair M N := (Fin.last M, ⟨r, Nat.lt_succ_of_le (min_le_left ..)⟩)
  have hq : Attainable K M N q :=
    (attainable_fullTransmit_iff (by omega) q.2).mpr le_rfl
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  change (r : ℝ) * (1 - ((M : ℝ) - x)) ≤ envelope K M N x ∧
    envelope K M N x ≤ (r : ℝ) * (x / M)
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, hwY⟩ := (envelope_isLeast (K := K) (N := N) hM hx).1
    rw [← hwY, ← hw.2.2.2]
    have hpoint (p : DimensionPair M N) (hp : Attainable K M N p) :
        (r : ℝ) * (1 - ((M : ℝ) - p.1.val)) ≤ p.2.val := by
      by_cases h : p.1 = Fin.last M
      · have hp' : Attainable K M N (Fin.last M, p.2) := by simpa [← h] using hp
        have hr := (attainable_fullTransmit_iff (by omega) p.2).mp hp'
        simpa [h] using (show (r : ℝ) ≤ p.2.val by exact_mod_cast hr)
      · have hlt : p.1.val + 1 ≤ M := by
          have hne : p.1.val ≠ M := fun hval => h (Fin.ext hval)
          have hpM := p.1.isLt
          omega
        have hlt' : (p.1.val : ℝ) + 1 ≤ M := by exact_mod_cast hlt
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity)
    have hsum : (∑ p, w p * ((r : ℝ) * (1 - ((M : ℝ) - p.1.val)))) =
        (r : ℝ) * (1 - ((M : ℝ) - meanX w)) := by
      have hp (p : DimensionPair M N) :
          w p * ((r : ℝ) * (1 - ((M : ℝ) - p.1.val))) =
            (r : ℝ) * ((1 - (M : ℝ)) * w p + w p * p.1.val) := by ring
      simp_rw [hp]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hw.2.2.1]
      unfold meanX
      ring
    rw [← hsum]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : Attainable K M N p
    · exact mul_le_mul_of_nonneg_left (hpoint p hp) (hw.1 p)
    · simp [hw.2.1 p hp]
  · have hw := mix_weights (attainable_origin K M N) hq
      (div_nonneg hx.1 hMp.le) ((div_le_one hMp).mpr hx.2)
    have he : (1 - x / (M : ℝ)) * (origin M N).1.val + (x / M) * q.1.val = x := by
      simp [origin, q, hMp.ne']
    rw [he] at hw
    apply (envelope_isLeast hM hx).2
    simpa [origin, q, mul_comm] using hw

/-- The endpoint values and monotonicity clauses of Proposition 1(2). -/
theorem envelope_monotone_endpoints {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) :
    let f := envelope K M N
    MonotoneOn f (Set.Icc 0 (M : ℝ)) ∧ f 0 = 0 ∧ f M = (min N ((K-1)*M) : ℕ) := by
  let f := envelope K M N
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (M : ℝ) := ⟨le_rfl, hMp.le⟩
  have hM' : (M : ℝ) ∈ Set.Icc 0 (M : ℝ) := ⟨hMp.le, le_rfl⟩
  have hf0 : f 0 = 0 := le_antisymm (by
    simpa using (envelope_endpoint_bounds (K := K) (N := N) hK hM h0).2)
    (envelope_nonneg hM h0)
  have hfM : f M = (min N ((K-1)*M) : ℕ) := by
    obtain ⟨hl, hu⟩ := envelope_endpoint_bounds (K := K) (N := N) hK hM hM'
    exact le_antisymm (by simpa [hMp.ne'] using hu) (by simpa using hl)
  refine ⟨?_, hf0, hfM⟩
  intro x hx y hy hxy
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := le_antisymm (hy0 ▸ hxy) hx.1
    simp [hx0, hy0]
  · have hyp : 0 < y := lt_of_le_of_ne hy.1 (fun h => hy0 h.symm)
    let t := x/y
    have ht : 0 ≤ t := div_nonneg hx.1 hyp.le
    have ht1 : t ≤ 1 := (div_le_one hyp).mpr hxy
    have he : (1 - t) * (0 : ℝ) + t * y = x := by
      simp [t, hyp.ne']
    have h := (envelope_convex (K := K) (N := N) hM).2 h0 hy
      (sub_nonneg.mpr ht1) ht (sub_add_cancel 1 t)
    change f ((1 - t)*0 + t*y) ≤ (1-t)*f 0 + t*f y at h
    rw [he, hf0, mul_zero, zero_add] at h
    exact h.trans (mul_le_of_le_one_left (envelope_nonneg hM hy) ht1)

private theorem exists_supporting_slope {M x : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 M) f) (hx : x ∈ Set.Ioo 0 M) :
    ∃ s : ℝ, ∀ z ∈ Set.Icc 0 M, f x + s * (z-x) ≤ f z := by
  let S := slope f x '' Set.Ico 0 x
  let s := sSup S
  have hne : S.Nonempty := ⟨slope f x 0, 0, ⟨le_rfl, hx.1⟩, rfl⟩
  have hle (u v : ℝ) (hu : u ∈ Set.Ico 0 x) (hv : v ∈ Set.Icc 0 M) (hxv : x < v) :
      slope f x u ≤ slope f x v :=
    hf.slope_mono ⟨hx.1.le, hx.2.le⟩
      ⟨⟨hu.1, hu.2.le.trans hx.2.le⟩, ne_of_lt hu.2⟩
      ⟨hv, ne_of_gt hxv⟩ (hu.2.le.trans hxv.le)
  have hb : BddAbove S := by
    refine ⟨slope f x M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hle u M hu ⟨hx.1.le.trans hx.2.le, le_rfl⟩ hx.2
  refine ⟨s, fun z hz => ?_⟩
  rcases lt_trichotomy z x with hzx | rfl | hxz
  · have hs : slope f x z ≤ s := le_csSup hb ⟨z, ⟨hz.1, hzx⟩, rfl⟩
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hzx)] at hs
    linarith
  · simp
  · have hs : s ≤ slope f x z := by
      apply csSup_le hne
      rintro _ ⟨u, hu, rfl⟩
      exact hle u z hu hz hxz
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxz)] at hs
    linarith

private theorem abscissa_in_interval {M N : ℕ} (p : DimensionPair M N) :
    (p.1.val : ℝ) ∈ Set.Icc 0 (M : ℝ) :=
  ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ p.1.isLt⟩

private theorem envelope_le_attainable {K M N : ℕ} (hM : 0 < M) {p : DimensionPair M N}
    (hp : Attainable K M N p) : envelope K M N p.1.val ≤ p.2.val :=
  (envelope_isLeast hM (abscissa_in_interval p)).2
    (by simpa using mix_weights hp hp (t := 0) le_rfl zero_le_one)

/-- The graph of the lower envelope is covered by finitely many affine
segments whose endpoints are attainable dimension pairs. -/
theorem envelope_piecewise_linear {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (M : ℝ)) :
    ∃ p q : DimensionPair M N, Attainable K M N p ∧ Attainable K M N q ∧
      (p.1.val : ℝ) ≤ x ∧ x ≤ q.1.val ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        envelope K M N ((1-t) * p.1.val + t * q.1.val) =
          (1-t) * p.2.val + t * q.2.val := by
  classical
  let f := envelope K M N
  obtain ⟨_, hf0, hfM⟩ := envelope_monotone_endpoints (K := K) (M := M) (N := N) hK hM
  have singleton (p : DimensionPair M N) (hp : Attainable K M N p)
      (hx : x = p.1.val) (he : f p.1.val = p.2.val) :
      ∃ p q : DimensionPair M N, Attainable K M N p ∧ Attainable K M N q ∧
        (p.1.val : ℝ) ≤ x ∧ x ≤ q.1.val ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          envelope K M N ((1-t) * p.1.val + t * q.1.val) =
            (1-t) * p.2.val + t * q.2.val := by
    refine ⟨p, p, hp, hp, hx.ge, hx.le, fun t _ => ?_⟩
    rw [← add_mul, ← add_mul, sub_add_cancel]
    simpa using he
  by_cases hx0 : x = 0
  · exact singleton (origin M N) (attainable_origin K M N)
      (by simpa [origin]) (by simpa [origin] using hf0)
  by_cases hxM : x = (M : ℝ)
  · let p : DimensionPair M N :=
      (Fin.last M, ⟨min N ((K-1)*M), Nat.lt_succ_of_le (min_le_left ..)⟩)
    exact singleton p ((attainable_fullTransmit_iff (by omega) p.2).mpr le_rfl)
      (by simpa [p]) (by simpa [p] using hfM)
  have hxi : x ∈ Set.Ioo 0 (M : ℝ) :=
    ⟨lt_of_le_of_ne hx.1 (fun h => hx0 h.symm), lt_of_le_of_ne hx.2 hxM⟩
  obtain ⟨s, hs⟩ := exists_supporting_slope (envelope_convex hM) hxi
  let L (u : ℝ) := f x + s * (u-x)
  obtain ⟨w, hw, hwY⟩ := (envelope_isLeast (K := K) (N := N) hM hx).1
  let T := (Finset.univ : Finset (DimensionPair M N)).filter fun p => 0 < w p
  have hT : T.Nonempty := by
    have hpos : 0 < ∑ p, w p := hw.2.2.1 ▸ zero_lt_one
    obtain ⟨p, _, hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun p _ => hw.1 p)).mp hpos
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  have hAtt (p : DimensionPair M N) (hp : p ∈ T) : Attainable K M N p := by
    by_contra h
    exact ((Finset.mem_filter.mp hp).2.ne') (hw.2.1 p h)
  have hzero (p : DimensionPair M N) (hp : p ∉ T) : w p = 0 := by
    have hh : ¬ 0 < w p := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
    exact le_antisymm (not_lt.mp hh) (hw.1 p)
  have hgap (p : DimensionPair M N) :
      0 ≤ w p * ((p.2.val : ℝ) - L p.1.val) := by
    by_cases hp : p ∈ T
    · exact mul_nonneg (hw.1 p) (sub_nonneg.mpr
        ((hs p.1.val (abscissa_in_interval p)).trans (envelope_le_attainable hM (hAtt p hp))))
    · simp [hzero p hp]
  have hsumL : (∑ p, w p * L p.1.val) = f x := by
    have hr (p : DimensionPair M N) :
        w p * L p.1.val = (f x-s*x)*w p + s*(w p*p.1.val) := by unfold L; ring
    simp_rw [hr]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw.2.2.1,
      ← meanX, hw.2.2.2]
    ring
  have hsumGap : (∑ p, w p * ((p.2.val : ℝ) - L p.1.val)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← meanY, hwY, hsumL]
    exact sub_self (f x)
  have hon (p : DimensionPair M N) (hp : p ∈ T) : (p.2.val : ℝ) = L p.1.val := by
    have h := Finset.single_le_sum (fun i _ => hgap i) (Finset.mem_univ p)
    rw [hsumGap] at h
    have hprod := le_antisymm h (hgap p)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (Finset.mem_filter.mp hp).2.ne')
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image T
    (fun p : DimensionPair M N => (p.1.val : ℝ)) hT
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image T
    (fun q : DimensionPair M N => (q.1.val : ℝ)) hT
  have hleft : (p.1.val : ℝ) ≤ x := by
    rw [← hw.2.2.2, meanX]
    calc
      _ = ∑ i, w i * p.1.val := by rw [← Finset.sum_mul, hw.2.2.1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        by_cases hi : i ∈ T
        · exact mul_le_mul_of_nonneg_left (hmin i hi) (hw.1 i)
        · simp [hzero i hi]
  have hright : x ≤ (q.1.val : ℝ) := by
    rw [← hw.2.2.2, meanX]
    calc
      _ ≤ ∑ i, w i * q.1.val := Finset.sum_le_sum fun i _ => by
        by_cases hi : i ∈ T
        · exact mul_le_mul_of_nonneg_left (hmax i hi) (hw.1 i)
        · simp [hzero i hi]
      _ = _ := by rw [← Finset.sum_mul, hw.2.2.1, one_mul]
  refine ⟨p, q, hAtt p hp, hAtt q hq, hleft, hright, fun t ht => ?_⟩
  have hz : (1-t) * (p.1.val : ℝ) + t * q.1.val ∈ Set.Icc 0 (M : ℝ) :=
    (convex_Icc 0 (M : ℝ)) (abscissa_in_interval p) (abscissa_in_interval q)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  apply le_antisymm ((envelope_isLeast hM hz).2 (mix_weights (hAtt p hp) (hAtt q hq) ht.1 ht.2))
  rw [hon p hp, hon q hq]
  change (1-t) * L p.1.val + t * L q.1.val ≤ f ((1-t) * p.1.val + t * q.1.val)
  have hab : (1-t) * L p.1.val + t * L q.1.val = L ((1-t) * p.1.val + t * q.1.val) :=
    by unfold L; ring
  rw [hab]
  exact hs _ hz

/-- Every endpoint or change of affine slope on the envelope is an attainable
dimension pair. Interior points of affine pieces need not be attainable. -/
theorem envelope_vertices_attainable {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (M : ℝ))
    (hvertex : ¬ ∃ a b s c : ℝ, a < x ∧ x < b ∧
      Set.Icc a b ⊆ Set.Icc 0 (M : ℝ) ∧
      ∀ z ∈ Set.Icc a b, envelope K M N z = s*z+c) :
    ∃ p : DimensionPair M N, Attainable K M N p ∧
      (p.1.val : ℝ) = x ∧ (p.2.val : ℝ) = envelope K M N x := by
  obtain ⟨p, q, hp, hq, hpX, hXq, hline⟩ := envelope_piecewise_linear
    (K := K) (N := N) hK hM hx
  by_cases hpx : (p.1.val : ℝ) = x
  · have he := hline 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨p, hp, hpx, by simpa [hpx] using he.symm⟩
  by_cases hxq : x = (q.1.val : ℝ)
  · have he := hline 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨q, hq, hxq.symm, by simpa [hxq] using he.symm⟩
  exfalso
  apply hvertex
  let a : ℝ := p.1.val
  let b : ℝ := q.1.val
  let u : ℝ := p.2.val
  let v : ℝ := q.2.val
  have hax : a < x := lt_of_le_of_ne hpX hpx
  have hxb : x < b := lt_of_le_of_ne hXq hxq
  have hab : 0 < b-a := sub_pos.mpr (hax.trans hxb)
  let s := (v-u)/(b-a)
  refine ⟨a, b, s, u - s*a, hax, hxb, fun z hz => ?_, fun z hz => ?_⟩
  · exact ⟨(abscissa_in_interval p).1.trans hz.1, hz.2.trans (abscissa_in_interval q).2⟩
  · let t := (z-a)/(b-a)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hz.1) hab.le, (div_le_one hab).mpr (by linarith [hz.2])⟩
    have he : (1-t)*a+t*b = z := by
      dsimp [t]
      field_simp [hab.ne']
      ring
    have hf := hline t ht
    change envelope K M N ((1-t)*a+t*b) = (1-t)*u+t*v at hf
    rw [he] at hf
    rw [hf]
    dsimp [t,s]
    field_simp [hab.ne']
    ring

private theorem envelope_continuous {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) :
    ContinuousOn (envelope K M N) (Set.Icc 0 (M : ℝ)) := by
  let f := envelope K M N
  let r : ℝ := (min N ((K-1)*M) : ℕ)
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨_, hf0, hfM⟩ := envelope_monotone_endpoints (K := K) (M := M) (N := N) hK hM
  change f 0 = 0 at hf0
  change f M = r at hfM
  have htop : Continuous (fun x : ℝ => r * (x / M)) := by fun_prop
  have hbot : Continuous (fun x : ℝ => r * (1 - ((M : ℝ) - x))) := by fun_prop
  have hU {x : ℝ} (hx : x ∈ Set.Icc 0 (M : ℝ)) : f x ≤ r * (x / M) :=
    (envelope_endpoint_bounds hK hM hx).2
  have hL {x : ℝ} (hx : x ∈ Set.Icc 0 (M : ℝ)) : r * (1 - ((M : ℝ) - x)) ≤ f x :=
    (envelope_endpoint_bounds hK hM hx).1
  have hleft : ContinuousWithinAt f (Set.Icc 0 (M : ℝ)) 0 := by
    change Tendsto f (𝓝[Set.Icc 0 (M : ℝ)] 0) (𝓝 (f 0))
    rw [hf0]
    have hT : Tendsto (fun x : ℝ => r * (x/M)) (𝓝[Set.Icc 0 (M : ℝ)] 0) (𝓝 0) := by
      simpa [ContinuousWithinAt] using (htop.continuousWithinAt (s := Set.Icc 0 (M : ℝ)) (x := 0))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      ((show ∀ᶠ u in 𝓝[Set.Icc 0 (M : ℝ)] (0 : ℝ), u ∈ Set.Icc 0 (M : ℝ) from self_mem_nhdsWithin).mono fun _ hx => envelope_nonneg hM hx)
      ((show ∀ᶠ u in 𝓝[Set.Icc 0 (M : ℝ)] (0 : ℝ), u ∈ Set.Icc 0 (M : ℝ) from self_mem_nhdsWithin).mono fun _ hx => hU hx)
  have hright : ContinuousWithinAt f (Set.Icc 0 (M : ℝ)) M := by
    change Tendsto f (𝓝[Set.Icc 0 (M : ℝ)] (M : ℝ)) (𝓝 (f M))
    rw [hfM]
    have hT : Tendsto (fun x : ℝ => r * (x/M)) (𝓝[Set.Icc 0 (M : ℝ)] (M : ℝ)) (𝓝 r) := by
      simpa [ContinuousWithinAt, hMp.ne'] using (htop.continuousWithinAt (s := Set.Icc 0 (M : ℝ)) (x := (M : ℝ)))
    have hB : Tendsto (fun x : ℝ => r * (1 - ((M : ℝ) - x)))
        (𝓝[Set.Icc 0 (M : ℝ)] (M : ℝ)) (𝓝 r) := by
      simpa [ContinuousWithinAt] using (hbot.continuousWithinAt (s := Set.Icc 0 (M : ℝ)) (x := (M : ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hB hT
      ((show ∀ᶠ u in 𝓝[Set.Icc 0 (M : ℝ)] (M : ℝ), u ∈ Set.Icc 0 (M : ℝ) from self_mem_nhdsWithin).mono fun _ hx => hL hx)
      ((show ∀ᶠ u in 𝓝[Set.Icc 0 (M : ℝ)] (M : ℝ), u ∈ Set.Icc 0 (M : ℝ) from self_mem_nhdsWithin).mono fun _ hx => hU hx)
  exact (envelope_convex hM).continuousOn_Icc
    ((continuousWithinAt_Icc_iff_Ici hMp).mp hleft)
    ((continuousWithinAt_Icc_iff_Iic hMp).mp hright)

/-- Proposition 1(3), including attainment of the maximum in the definition
of the envelope's per-user crossing. -/
theorem envelope_crossing_bounds {K M N : ℕ} (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N) :
    let F (x : ℝ) := x + envelope K M N x
    ContinuousOn F (Set.Icc 0 (M : ℝ)) ∧ StrictMonoOn F (Set.Icc 0 (M : ℝ)) ∧
      IsGreatest {x | x ∈ Set.Icc 0 (M : ℝ) ∧ F x ≤ N} (envelopeDoF K M N) ∧
      (M : ℝ) * N / (M+N) ≤ envelopeDoF K M N ∧
      envelopeDoF K M N ≤ min (M : ℝ) N := by
  let F (x : ℝ) := x + envelope K M N x
  have hF : ContinuousOn F (Set.Icc 0 (M : ℝ)) :=
    continuousOn_id.add (envelope_continuous hK hM)
  obtain ⟨hmono, hf0, _⟩ := envelope_monotone_endpoints (K := K) (M := M) (N := N) hK hM
  have hstrict : StrictMonoOn F (Set.Icc 0 (M : ℝ)) := fun _ hx _ hy hxy =>
    add_lt_add_of_lt_of_le hxy (hmono hx hy hxy.le)
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  let s := {x : ℝ | x ∈ Set.Icc 0 (M : ℝ) ∧ F x ≤ N}
  have hsc : IsCompact s := IsCompact.of_isClosed_subset isCompact_Icc
    (isClosed_Icc.isClosed_le hF continuousOn_const) (fun _ hx => hx.1)
  have hn : s.Nonempty :=
    ⟨0, ⟨le_rfl, hMp.le⟩, by change 0 + envelope K M N 0 ≤ N; simp [hf0]⟩
  obtain ⟨d, hd⟩ := hsc.exists_isGreatest hn
  have hgreatest : IsGreatest s (envelopeDoF K M N) := by
    change IsGreatest s (sSup s)
    rw [hd.csSup_eq]
    exact hd
  refine ⟨hF, hstrict, hgreatest, ?_, ?_⟩
  · let x := (M : ℝ)*N/(M+N)
    have hMN : 0 < (M : ℝ) + N := add_pos hMp hNp
    have hx : x ∈ Set.Icc 0 (M : ℝ) := by
      refine ⟨by positivity, (div_le_iff₀ hMN).mpr ?_⟩
      nlinarith [sq_nonneg (M : ℝ)]
    have hr : (min N ((K-1)*M) : ℕ) ≤ (N : ℝ) := by exact_mod_cast min_le_left N ((K-1)*M)
    have hFle : F x ≤ x + (N : ℝ)*(x/M) :=
      add_le_add le_rfl ((envelope_endpoint_bounds (K := K) (N := N) hK hM hx).2.trans
        (mul_le_mul_of_nonneg_right hr (div_nonneg hx.1 hMp.le)))
    have heq : x + (N : ℝ)*(x/M) = N := by
      dsimp [x]
      field_simp [hMp.ne', hMN.ne']
    exact hgreatest.2 ⟨hx, hFle.trans_eq heq⟩
  · exact le_min hgreatest.1.1.2 (le_trans
      (le_add_of_nonneg_right (envelope_nonneg hM hgreatest.1.1)) hgreatest.1.2)

end InfoTheory.PaperProofs.MimoIcConstantDof
