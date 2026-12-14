import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Scalar

/-! The infinite-state limit of the exact scalar objective. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- The exact scalar optimum in nats, before identifying it with capacity. -/
noncomputable def scalarValue (P Q A B : ℝ) : ℝ :=
  sSup ((fun v => phi A B (v, minCorrelation P Q v)) '' momentInterval P Q)

private theorem scalarValue_isMax {P Q A B : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q)
    (hA : 0 < A) (hAB : A < B) :
    ∃ v ∈ momentInterval P Q, scalarValue P Q A B = phi A B (v, minCorrelation P Q v) ∧
      ∀ y ∈ momentInterval P Q, phi A B (y, minCorrelation P Q y) ≤ scalarValue P Q A B := by
  obtain ⟨v, hv, hm, _⟩ := exists_phi_maximizer hP hQ hA hAB
  have he : scalarValue P Q A B = phi A B (v, minCorrelation P Q v) := by
    refine IsGreatest.csSup_eq ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hm hy
  exact ⟨v, hv, he, fun y hy => he.symm ▸ hm hy⟩

private noncomputable def ceiling (A B : ℝ) : ℝ := Real.log (B / A) / 2

private noncomputable def limitWiretap (A B z : ℝ) : ℝ :=
  Real.log ((4 * B * z + max (B - z) 0 ^ 2) / (4 * A * z + max (B - z) 0 ^ 2)) / 2

private noncomputable def limitEnvelope (A B z : ℝ) : ℝ :=
  if B - 2 * A ≤ z then limitWiretap A B z else gaussianRate A z

private theorem limitTerm_pos {A B z : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : 0 ≤ z) :
    0 < 4 * A * z + max (B - z) 0 ^ 2 := by
  rcases hz.eq_or_lt with hz' | hz'
  · subst z
    simp [max_eq_left hB.le, sq_pos_of_pos hB]
  · positivity

private theorem limitWiretap_eq {A B z : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : 0 < z) :
    limitWiretap A B z = ceiling A B - wiretapRate A B (max (B - z) 0 ^ 2 / (4 * z)) := by
  let q := max (B - z) 0 ^ 2 / (4 * z)
  have hq : 0 ≤ q := div_nonneg (sq_nonneg _) (by positivity)
  have hId : (B / A) / ((1 + q / A) / (1 + q / B)) = (B + q) / (A + q) := by
    field_simp
  have hpos : 0 < (1 + q / A) / (1 + q / B) := by positivity
  change limitWiretap A B z = _ - wiretapRate A B q
  rw [wiretapRate_log hA hB hq, ceiling, ← sub_div, ← Real.log_div (by positivity) hpos.ne', hId]
  unfold limitWiretap
  congr 2
  dsimp [q]
  field_simp

private theorem limitWiretap_mono {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    MonotoneOn (limitWiretap A B) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hB := hA.trans hAB
  rcases hx'.eq_or_lt with he | hx₀
  · subst x
    have hzero : limitWiretap A B 0 = 0 := by
      simp [limitWiretap, max_eq_left hB.le, hB.ne']
    rw [hzero, limitWiretap]
    have hpos := limitTerm_pos hA hB hy'
    apply div_nonneg _ (by norm_num)
    apply Real.log_nonneg ((one_le_div hpos).mpr ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hAB.le) hy']
  · have hy₀ := hx₀.trans_le hxy
    rw [limitWiretap_eq hA hB hx₀, limitWiretap_eq hA hB hy₀]
    apply sub_le_sub_left
    apply wiretapRate_mono hA hAB (by positivity)
    calc
      _ ≤ (max (B - x) 0) ^ 2 / (4 * y) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (sub_le_sub_left hxy _)) _
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

private theorem limitWiretap_boundary {A B z : ℝ} (hA : 0 < A) (hAB : A < B)
    (hz : z = B - 2 * A) :
    limitWiretap A B z = gaussianRate A z := by
  unfold limitWiretap gaussianRate
  have hmax : max (B - z) 0 = 2 * A := by rw [hz, max_eq_left (by linarith)]; ring
  rw [hmax]
  congr 2
  rw [hz]
  rw [show 4 * A * (B - 2 * A) + (2 * A)^2 = 4 * A * (B - A) by ring,
    show 4 * B * (B - 2 * A) + (2 * A)^2 = 4 * (B - A)^2 by ring]
  field_simp [hA.ne', hAB.ne']
  ring

private theorem limitEnvelope_mono {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    MonotoneOn (limitEnvelope A B) (Ici 0) := by
  intro x hx y hy hxy
  by_cases hx' : B - 2 * A ≤ x
  · rw [limitEnvelope, limitEnvelope, ite_eq_left hx', ite_eq_left (hx'.trans hxy)]
    exact limitWiretap_mono hA hAB hx hy hxy
  · by_cases hy' : B - 2 * A ≤ y
    · rw [limitEnvelope, limitEnvelope, ite_eq_right hx', ite_eq_left hy']
      have hx₀ : 0 ≤ x := hx
      have hmid : B - 2 * A ∈ Ici (0 : ℝ) := hx₀.trans (le_of_not_ge hx')
      exact (gaussianRate_mono hA hx₀ (le_of_not_ge hx')).trans
        ((limitWiretap_boundary hA hAB rfl) ▸ limitWiretap_mono hA hAB hmid hy hy')
    · rw [limitEnvelope, limitEnvelope, ite_eq_right hx', ite_eq_right hy']
      exact gaussianRate_mono hA hx hxy

private theorem continuousOn_limitEnvelope {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    ContinuousOn (limitEnvelope A B) (Ici 0) := by
  unfold limitEnvelope
  have hB := hA.trans hAB
  apply ContinuousOn.if
  · intro x hx
    apply limitWiretap_boundary hA hAB
    have hm := continuous_id.frontier_preimage_subset (Ici (B - 2 * A)) hx.2
    simpa [frontier_Ici] using hm
  · apply ContinuousOn.mono _ inter_subset_left
    unfold limitWiretap
    have hn (C : ℝ) : Continuous (fun z => 4 * C * z + max (B - z) 0 ^ 2) := by fun_prop
    have hpos (C : ℝ) (hC : 0 < C) (z : ℝ) (hz : z ∈ Ici 0) :
        0 < 4 * C * z + max (B - z) 0 ^ 2 := limitTerm_pos hC hB hz
    refine ((hn B).continuousOn.div (hn A).continuousOn (fun z hz => (hpos A hA z hz).ne')).log
      (fun z hz => (div_pos (hpos B hB z hz) (hpos A hA z hz)).ne' ) |>.div_const 2
  · exact (continuousOn_gaussianRate hA).mono inter_subset_left

private theorem wiretapRate_le_ceiling {A B v : ℝ} (hA : 0 < A) (hAB : A < B) (hv : 0 ≤ v) :
    wiretapRate A B v ≤ ceiling A B := by
  have hB := hA.trans hAB
  rw [wiretapRate_log hA hB hv, ceiling]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  have h : (B / A) * (1 + v / B) - (1 + v / A) = (B - A) / A := by
    field_simp
    ring
  linarith [div_nonneg (sub_nonneg.mpr hAB.le) hA.le]

private theorem tendsto_wiretapRate_atTop {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Tendsto (wiretapRate A B) atTop (𝓝 (ceiling A B)) := by
  have hB := hA.trans hAB
  have hsmall : Tendsto (fun v : ℝ => (B - A) / (v + B)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hrat : Tendsto (fun v : ℝ => B / A * (1 - (B - A) / (v + B))) atTop (𝓝 (B / A)) := by
    simpa only [sub_zero, mul_one] using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hsmall).const_mul (B / A)
  have hl : Tendsto (fun v : ℝ => Real.log (B / A * (1 - (B - A) / (v + B))) / 2)
      atTop (𝓝 (ceiling A B)) :=
    ((Real.continuousAt_log (by positivity : B / A ≠ 0)).tendsto.comp hrat).div_const _
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  rw [wiretapRate_log hA hB hv]
  congr 2
  have hden : 0 < 1 + v / B := by positivity
  field_simp [hden.ne', show v + B ≠ 0 by positivity]
  ring

private theorem denominator_eq_residual {B : ℝ} (hB : 0 < B) {p : ℝ × ℝ} (hv : 0 ≤ p.1) :
    B - 2 * tradeoff B p = residual p + (Real.sqrt (p.1 + B) - p.2) ^ 2 := by
  dsimp [tradeoff, residual]
  nlinarith [Real.sq_sqrt (show 0 ≤ p.1 + B by positivity)]

private theorem phi_between_limitEnvelope {A B P Q : ℝ} (hA : 0 < A) (hAB : A < B)
    {p : ℝ × ℝ} (hp : p ∈ feasible P Q) :
    let u := B - 2 * tradeoff B p
    limitEnvelope A B u - (ceiling A B - wiretapRate A B p.1) -
        (gaussianRate A u - gaussianRate A (residual p)) ≤ phi A B p ∧
      phi A B p ≤ limitEnvelope A B u := by
  dsimp only
  let u := B - 2 * tradeoff B p
  have hB := hA.trans hAB
  have hu : 0 < u := denominator_pos hB hp
  have hr := residual_nonneg hp
  have hru : residual p ≤ u := by
    dsimp [u]
    rw [denominator_eq_residual hB hp.1]
    linarith [sq_nonneg (Real.sqrt (p.1 + B) - p.2)]
  have hdiff := gaussianRate_mono hA hr hru
  have hcap := wiretapRate_le_ceiling hA hAB hp.1
  have hpen : penalty B p = max (B - u) 0 ^ 2 / (4 * u) := by
    have he : max (B - u) 0 = 2 * max (tradeoff B p) 0 := by
      rw [mul_max_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ)), mul_zero]
      congr 1
      dsimp [u]
      ring
    rw [he, penalty]
    change _ / u = _
    field_simp [hu.ne'] <;> ring
  by_cases hw : tradeoff B p ≤ A
  · have hcond : B - 2 * A ≤ u := by dsimp [u]; linarith
    rw [phi, ite_eq_left hw, limitEnvelope, ite_eq_left hcond, limitWiretap_eq hA hB hu, ← hpen]
    exact ⟨by linarith, by linarith⟩
  · have hcond : ¬ B - 2 * A ≤ u := by dsimp [u]; linarith
    rw [phi, ite_eq_right hw, limitEnvelope, ite_eq_right hcond]
    exact ⟨by linarith, hdiff⟩

private theorem minCorrelation_residual_eq {P Q v : ℝ} (hP : 0 < P) (hQ : P < Q)
    (hv : v ∈ momentInterval P Q) :
    residual (v, minCorrelation P Q v) = P - (minCorrelation P Q v - Real.sqrt Q) ^ 2 := by
  have hQ₀ := hP.trans hQ
  have hv₀ : 0 ≤ v := (sq_nonneg _).trans hv.1
  have hk : minCorrelation P Q v * (2 * Real.sqrt Q) = v + Q - P := by
    rw [minCorrelation, max_eq_left (by linarith), div_mul_cancel₀ _ (by positivity)]
  dsimp [residual]
  nlinarith only [hk, Real.sq_sqrt hQ₀.le]

private noncomputable def uniformEnvelopeError (P B Q : ℝ) : ℝ := 4 * (B + P) ^ 2 / Q

private theorem envelopeParameter_le {P Q B v : ℝ} (hP : 0 < P) (hQ : 4 * P < Q)
    (hB : 0 < B) (hv : v ∈ momentInterval P Q) :
    B - 2 * tradeoff B (v, minCorrelation P Q v) ≤
      residual (v, minCorrelation P Q v) + uniformEnvelopeError P B Q := by
  have hQP : P < Q := by linarith
  have hQ₀ := hP.trans hQP
  let k := minCorrelation P Q v
  let p := (v, k)
  have hp : p ∈ feasible P Q := minCorrelation_feasible hP.le hQ₀ hv
  have hr := residual_nonneg hp
  have hrP : residual p ≤ P := by
    rw [minCorrelation_residual_eq hP hQP hv]
    exact sub_le_self _ (sq_nonneg _)
  have hs : Real.sqrt Q / 2 ≤ Real.sqrt v := by
    have hQP' : 4 * P ≤ Q := hQ.le
    have hsq : (2 * Real.sqrt P) ^ 2 ≤ (Real.sqrt Q) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hQ₀.le]
      linarith
    have hroots : 2 * Real.sqrt P ≤ Real.sqrt Q :=
      (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
    have hpre : max (Real.sqrt Q - Real.sqrt P) 0 ≤ Real.sqrt v :=
      (sq_le_sq₀ (le_max_right _ _) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt hp.1]; exact hv.1)
    linarith [le_max_left (Real.sqrt Q - Real.sqrt P) (0 : ℝ)]
  rw [denominator_eq_residual hB hp.1]
  apply add_le_add_right
  have hsum : Real.sqrt Q / 2 ≤ Real.sqrt (v + B) + k :=
    hs.trans ((Real.sqrt_le_sqrt (by linarith)).trans (le_add_of_nonneg_right hp.2.1))
  have hsum₀ : 0 < Real.sqrt (v + B) + k := (by positivity : 0 < Real.sqrt Q / 2).trans_le hsum
  have hprod : (Real.sqrt (v + B) - k) * (Real.sqrt (v + B) + k) = B + residual p := by
    dsimp [residual, p]
    nlinarith [Real.sq_sqrt (show 0 ≤ v + B by have := hp.1; dsimp [p] at this; positivity)]
  have hm : Real.sqrt (v + B) - k ≤ (B + P) / (Real.sqrt Q / 2) := by
    rw [(eq_div_iff hsum₀.ne').mpr hprod]
    exact (div_le_div_of_nonneg_right (add_le_add_right hrP B) hsum₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hsum)
  have hm₀ : 0 ≤ Real.sqrt (v + B) - k :=
    sub_nonneg.mpr (hp.2.2.1.trans (Real.sqrt_le_sqrt (by linarith)))
  have hsquare := pow_le_pow_left₀ hm₀ hm 2
  change (Real.sqrt (v + B) - k) ^ 2 ≤ _
  unfold uniformEnvelopeError
  rw [show ((B + P) / (Real.sqrt Q / 2)) ^ 2 = 4 * (B + P) ^ 2 / Q by
    rw [div_pow, div_pow, Real.sq_sqrt hQ₀.le]; ring] at hsquare
  exact hsquare

private theorem center_mem {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q) : Q ∈ momentInterval P Q := by
  apply (feasible_iff hP hQ).mp (show (Q, Real.sqrt Q) ∈ feasible P Q from ?_) |>.1
  refine ⟨hQ.le, Real.sqrt_nonneg _, le_rfl, ?_⟩
  nlinarith only [Real.sq_sqrt hQ.le, hP]

private theorem center_residual {P Q : ℝ} (hP : 0 < P) (hQ : P < Q) :
    residual (Q, minCorrelation P Q Q) = P - P ^ 2 / (4 * Q) := by
  have hQ₀ := hP.trans hQ
  have hk : minCorrelation P Q Q - Real.sqrt Q = -P / (2 * Real.sqrt Q) := by
    rw [minCorrelation, max_eq_left (by linarith)]
    field_simp
    nlinarith only [Real.sq_sqrt hQ₀.le]
  rw [minCorrelation_residual_eq hP hQ (center_mem hP.le hQ₀), hk, div_pow, neg_pow_two, mul_pow,
    Real.sq_sqrt hQ₀.le]
  ring

private theorem limitEnvelope_at_power {P A B : ℝ} (hP : 0 < P) (hA : 0 < A) (hAB : A < B) :
    limitEnvelope A B P =
      if B ≤ P then Real.log (B / A) / 2
      else if B < P + 2 * A then
        Real.log ((B + P)^2 / (4 * P * A + (B - P)^2)) / 2
      else Real.log (1 + P / A) / 2 := by
  have hB := hA.trans hAB
  by_cases h : B ≤ P
  · have h' : B - 2 * A ≤ P := by linarith
    rw [limitEnvelope, ite_eq_left h', ite_eq_left h, limitWiretap, max_eq_right (sub_nonpos.mpr h)]
    congr 2
    field_simp
    ring
  · rw [ite_eq_right h]
    rcases lt_trichotomy B (P + 2 * A) with hlt | he | hgt
    · have h' : B - 2 * A ≤ P := by linarith
      rw [ite_eq_left hlt, limitEnvelope, ite_eq_left h', limitWiretap, max_eq_left (by linarith)]
      congr 2
      rw [show 4 * B * P + (B - P) ^ 2 = (B + P) ^ 2 by ring, mul_right_comm 4 A P]
    · have hbdy : P = B - 2 * A := by linarith
      rw [ite_eq_right (not_lt_of_ge he.ge), limitEnvelope, ite_eq_left hbdy.ge,
        limitWiretap_boundary hA hAB hbdy]
      rfl
    · have h' : ¬ B - 2 * A ≤ P := by linarith
      rw [ite_eq_right (not_lt_of_ge hgt.le), limitEnvelope, ite_eq_right h']
      rfl

/-- Corollary 2 for the exact scalar supremum. The bits-per-use value
is the scalar optimum divided by `log 2`. -/
theorem scalarValue_tendsto_infiniteState {P A B : ℝ} (hP : 0 < P) (hA : 0 < A) (hAB : A < B) :
    Tendsto (fun Q => scalarValue P Q A B / Real.log 2) atTop
      (𝓝 (if B ≤ P then Real.log (B / A) / (2 * Real.log 2)
        else if B < P + 2 * A then
          Real.log ((B + P)^2 / (4 * P * A + (B - P)^2)) / (2 * Real.log 2)
        else Real.log (1 + P / A) / (2 * Real.log 2))) := by
  let lowerResidual := fun Q => residual (Q, minCorrelation P Q Q)
  let centerParameter := fun Q => B - 2 * tradeoff B (Q, minCorrelation P Q Q)
  let error := uniformEnvelopeError P B
  have hB := hA.trans hAB
  have hlarge : ∀ᶠ Q : ℝ in atTop, 4 * P < Q := eventually_gt_atTop _
  have hcenter : ∀ᶠ Q : ℝ in atTop, (Q, minCorrelation P Q Q) ∈ feasible P Q := by
    filter_upwards [hlarge] with Q hQ
    have hQ₀ : 0 < Q := by linarith
    exact minCorrelation_feasible hP.le hQ₀ (center_mem hP.le hQ₀)
  have herror : Tendsto error atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hr : Tendsto lowerResidual atTop (𝓝 P) := by
    have h : Tendsto (fun Q : ℝ => P ^ 2 / (4 * Q)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 by norm_num))
    refine (show Tendsto (fun Q : ℝ => P - P ^ 2 / (4 * Q)) atTop (𝓝 P) by
      simpa only [sub_zero] using tendsto_const_nhds.sub h).congr' ?_
    filter_upwards [hlarge] with Q hQ
    exact (center_residual hP (by linarith)).symm
  have hu : Tendsto centerParameter atTop (𝓝 P) := by
    refine hr.squeeze' (by simpa only [add_zero] using hr.add herror) ?_ ?_
    · filter_upwards [hcenter] with Q hQ
      dsimp [centerParameter, lowerResidual]
      rw [denominator_eq_residual hB hQ.1]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · filter_upwards [hlarge] with Q hQ
      exact envelopeParameter_le hP hQ hB (center_mem hP.le (by linarith))
  have hPmem : P ∈ Ici (0 : ℝ) := hP.le
  have henvelope := continuousOn_limitEnvelope hA hAB P hPmem
  have hrate := continuousOn_gaussianRate hA P hPmem
  have huI : ∀ᶠ Q in atTop, centerParameter Q ∈ Ici 0 := hcenter.mono fun _ h => (denominator_pos hB h).le
  have hrI : ∀ᶠ Q in atTop, lowerResidual Q ∈ Ici 0 := hcenter.mono fun _ h => residual_nonneg h
  have hupper : Tendsto (fun Q => limitEnvelope A B (P + error Q)) atTop (𝓝 (limitEnvelope A B P)) := by
    apply henvelope.tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa only [add_zero] using herror.const_add P, by
      filter_upwards [hlarge] with Q hQ
      change 0 ≤ P + uniformEnvelopeError P B Q
      unfold uniformEnvelopeError
      exact add_nonneg hP.le (div_nonneg (by positivity) (by linarith))⟩
  have hlower : Tendsto (fun Q => limitEnvelope A B (centerParameter Q) -
      (ceiling A B - wiretapRate A B Q) -
      (gaussianRate A (centerParameter Q) - gaussianRate A (lowerResidual Q)))
      atTop (𝓝 (limitEnvelope A B P)) := by
    have hU := tendsto_nhdsWithin_iff.mpr ⟨hu, huI⟩
    have hR := tendsto_nhdsWithin_iff.mpr ⟨hr, hrI⟩
    simpa only [sub_self, sub_zero, Function.comp_apply] using
      ((henvelope.tendsto.comp hU).sub
        ((tendsto_const_nhds (x := ceiling A B)).sub (tendsto_wiretapRate_atTop hA hAB))).sub
        ((hrate.tendsto.comp hU).sub (hrate.tendsto.comp hR))
  have hval : Tendsto (fun Q => scalarValue P Q A B) atTop (𝓝 (limitEnvelope A B P)) := by
    refine hlower.squeeze' hupper ?_ ?_
    · filter_upwards [hlarge, hcenter] with Q hQ hc
      have hQ₀ : 0 < Q := by linarith
      obtain ⟨_, _, _, hmax⟩ := scalarValue_isMax hP.le hQ₀ hA hAB
      exact (phi_between_limitEnvelope hA hAB hc).1.trans (hmax Q (center_mem hP.le hQ₀))
    · filter_upwards [hlarge] with Q hQ
      have hQ₀ : 0 < Q := by linarith
      obtain ⟨v, hv, hm, _⟩ := scalarValue_isMax hP.le hQ₀ hA hAB
      rw [hm]
      have hp := minCorrelation_feasible hP.le hQ₀ hv
      have hnn : P + error Q ∈ Ici (0 : ℝ) := by
        change 0 ≤ P + 4 * (B + P)^2 / Q
        positivity
      refine (phi_between_limitEnvelope hA hAB hp).2.trans (limitEnvelope_mono hA hAB
        (denominator_pos hB hp).le hnn ?_)
      refine (envelopeParameter_le hP hQ hB hv).trans (add_le_add_left ?_ _)
      rw [minCorrelation_residual_eq hP (by linarith) hv]
      exact sub_le_self _ (sq_nonneg _)
  convert hval.div_const (Real.log 2) using 1
  rw [limitEnvelope_at_power hP hA hAB]
  split_ifs <;> rw [div_div]


private theorem gaussianRate_tendsto_noiseless {u : ℝ} (hu : 0 < u) :
    Tendsto (fun A : ℝ => gaussianRate A u) (𝓝[>] 0) atTop := by
  have hdiv : Tendsto (fun A : ℝ => u / A) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hu
  have hsum : Tendsto (fun A : ℝ => 1 + u / A) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ 1 hdiv
  exact (Real.tendsto_log_atTop.comp hsum).atTop_div_const (by norm_num)

/-- The scalar divergence used in Theorem 1's noiseless-Bob achievability
argument. This gives arbitrarily large achievable rates once the positive-noise
operational achievability and the decoder's noise injection are established. -/
theorem scalarValue_tendsto_noiseless {P Q B : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hB : 0 < B) :
    Tendsto (fun A : ℝ => scalarValue P Q A B / Real.log 2) (𝓝[>] 0) atTop := by
  let p := (P + Q, Real.sqrt Q)
  let w := tradeoff B p
  have hp : p ∈ feasible P Q := by
    refine ⟨by positivity, Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by dsimp [p]; linarith), ?_⟩
    dsimp [p]
    nlinarith only [Real.sq_sqrt hQ.le]
  have hres : residual p = P := by simp [p, residual, Real.sq_sqrt hQ.le]
  have hY := gaussianRate_tendsto_noiseless hP
  have hZ : Tendsto (fun A : ℝ => wiretapRate A B (P + Q)) (𝓝[>] 0) atTop := by
    simpa only [wiretapRate, sub_eq_add_neg] using tendsto_atTop_add_const_right
      _ (-gaussianRate B (P + Q))
      (gaussianRate_tendsto_noiseless (show 0 < P + Q by positivity))
  have hmin : Tendsto (fun A : ℝ => min (gaussianRate A P) (wiretapRate A B (P + Q))) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [tendsto_atTop.mp hY a, tendsto_atTop.mp hZ a] with A hL hR
    exact le_min hL hR
  have hφ : ∀ᶠ A : ℝ in 𝓝[>] 0, 0 < A ∧ A < B ∧
      min (gaussianRate A P) (wiretapRate A B (P + Q)) ≤ phi A B p := by
    have hA : ∀ᶠ A : ℝ in 𝓝[>] 0, A ∈ Ioi 0 := self_mem_nhdsWithin
    have hAB : ∀ᶠ A : ℝ in 𝓝[>] 0, A < B := (gt_mem_nhds hB).filter_mono nhdsWithin_le_nhds
    by_cases hw : 0 < w
    · have haw : ∀ᶠ A : ℝ in 𝓝[>] 0, A < w := (gt_mem_nhds hw).filter_mono nhdsWithin_le_nhds
      filter_upwards [hA, hAB, haw] with A hA' hAB' haw'
      refine ⟨hA', hAB', ?_⟩
      rw [phi, ite_eq_right (not_le.mpr haw'), hres]
      exact min_le_left _ _
    · filter_upwards [hA, hAB] with A hA' hAB'
      have hw₀ : w ≤ 0 := le_of_not_gt hw
      refine ⟨hA', hAB', ?_⟩
      have he : penalty B p = 0 := by simp [penalty, show tradeoff B p ≤ 0 from hw₀]
      rw [phi, ite_eq_left (hw₀.trans (mem_Ioi.mp hA').le), he]
      simpa [p, wiretapRate, gaussianRate] using
        (min_le_right (gaussianRate A P) (wiretapRate A B (P + Q)))
  have hl : Tendsto (fun A : ℝ => min (gaussianRate A P) (wiretapRate A B (P + Q)) / Real.log 2)
      (𝓝[>] 0) atTop := hmin.atTop_div_const (Real.log_pos (by norm_num))
  refine tendsto_atTop_mono' _ ?_ hl
  filter_upwards [hφ] with A hA
  obtain ⟨_, _, _, h⟩ := scalarValue_isMax hP.le hQ hA.1 hA.2.1
  obtain ⟨y, hy, _, hm⟩ := exists_phi_maximizer hP.le hQ hA.1 hA.2.1
  have hmax : phi A B p ≤ scalarValue P Q A B := (hm hp).trans (h y hy)
  exact div_le_div_of_nonneg_right (hA.2.2.trans hmax) (Real.log_nonneg (by norm_num))

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
