import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.VariableDescent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Strict finite-truncation gap for the LDPC degree pair, by the BEC area argument. -/

open Finset MeasureTheory
open scoped BigOperators Interval

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity

/-- The variable polynomial of the two-block mixture at an exact design rate. -/
noncomputable def mixedPolynomial (K N : ℕ) (θ z : ℝ) : ℝ :=
  (1 - θ) * flatPolynomial K N z + θ * flatPolynomial K (N + 1) z

private theorem continuous_flatPolynomial (K N : ℕ) : Continuous (flatPolynomial K N) := by
  unfold flatPolynomial
  fun_prop

private theorem continuous_mixedPolynomial (K N : ℕ) (θ : ℝ) :
    Continuous (mixedPolynomial K N θ) :=
  ((continuous_flatPolynomial K N).const_mul _).add ((continuous_flatPolynomial K (N + 1)).const_mul _)

/-- The mixed polynomial integral agrees with the rate expression. -/
theorem integral_mixedPolynomial (K N : ℕ) (θ : ℝ) :
    (∫ z in (0 : ℝ)..1, mixedPolynomial K N θ z) = mixedIntegral K N θ := by
  have h₁ := ((continuous_flatPolynomial K N).const_mul (1 - θ)).intervalIntegrable (μ := volume) 0 1
  have h₂ := ((continuous_flatPolynomial K (N + 1)).const_mul θ).intervalIntegrable (μ := volume) 0 1
  unfold mixedIntegral mixedPolynomial
  rw [intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_flatPolynomial, integral_flatPolynomial]

private theorem checkWeight_pos {R : ℝ} (hR : 0 < R) (j₀ i : ℕ) :
    0 < checkWeight R j₀ i := by
  unfold checkWeight
  exact add_pos_of_pos_of_nonneg zero_lt_one (by positivity)

private theorem checkPolynomial_unit {R r : ℝ} (hR : 0 < R) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (j₀ : ℕ) {m : ℕ} (hm : 0 < m) : checkPolynomial R j₀ m r ∈ Set.Icc (0 : ℝ) 1 := by
  have hZ := (Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)
  unfold checkPolynomial
  exact ⟨div_nonneg (sum_nonneg fun i _ => mul_nonneg (checkWeight_pos hR j₀ i).le
    (pow_nonneg hr.1 _)) hZ.le, (div_le_one hZ).mpr
      (sum_le_sum fun i _ => mul_le_of_le_one_right (checkWeight_pos hR j₀ i).le
        (pow_le_one₀ hr.1 hr.2))⟩

private theorem checkPolynomial_endpoint_zero (R : ℝ) {j₀ : ℕ} (hj₀ : 0 < j₀) (m : ℕ) :
    checkPolynomial R j₀ m 0 = 0 := by
  unfold checkPolynomial
  have hpow (i : ℕ) : (0 : ℝ) ^ (j₀ + i) = 0 := zero_pow (by omega)
  simp_rw [hpow, mul_zero, sum_const_zero, zero_div]

private theorem checkPolynomial_endpoint_one {R : ℝ} (hR : 0 < R) (j₀ : ℕ) {m : ℕ} (hm : 0 < m) :
    checkPolynomial R j₀ m 1 = 1 := by
  have hZ := (Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)
  simp only [checkPolynomial, one_pow, mul_one]
  change checkNormalizer R j₀ m / checkNormalizer R j₀ m = 1
  exact div_self hZ.ne'

private theorem flatPolynomial_le_one {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (K : ℕ)
    {N : ℕ} (hN : 0 < N) : flatPolynomial K N z ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr hN)).mpr
  calc
    _ ≤ ∑ _i ∈ range N, (1 : ℝ) := sum_le_sum fun i _ => pow_le_one₀ hz.1 hz.2
    _ = _ := by simp

private theorem flatPolynomial_mul_gap_le {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {K N : ℕ} (hK : 1 ≤ K) (_hN : 0 < N) : flatPolynomial K N z * (1 - z) ≤ z / N := by
  rw [flatPolynomial, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  simp_rw [pow_add, ← mul_sum, mul_assoc, geom_sum_mul_neg]
  exact (mul_le_of_le_one_right (pow_nonneg hz.1 _) (sub_le_self _ (pow_nonneg hz.1 _))).trans
    (by simpa using power_antitone hz.1 hz.2 hK)

private theorem mixedPolynomial_mul_gap_le {z θ : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) :
    mixedPolynomial K N θ z * (1 - z) ≤ z / N := by
  have h₁ := mul_le_mul_of_nonneg_left (flatPolynomial_mul_gap_le hz hK hN)
    (sub_nonneg.mpr hθ.2.le)
  have h₂ := mul_le_mul_of_nonneg_left ((flatPolynomial_mul_gap_le hz hK (by omega : 0 < N + 1)).trans
    (div_le_div_of_nonneg_left hz.1 (Nat.cast_pos.mpr hN)
      (Nat.cast_le.mpr (Nat.le_succ N)))) hθ.1
  unfold mixedPolynomial
  nlinarith only [h₁, h₂]

private theorem mixedPolynomial_le_one {z θ : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (K : ℕ) {N : ℕ} (hN : 0 < N) :
    mixedPolynomial K N θ z ≤ 1 := by
  have h₁ := mul_le_mul_of_nonneg_left (flatPolynomial_le_one hz K hN) (sub_nonneg.mpr hθ.2.le)
  have h₂ := mul_le_mul_of_nonneg_left (flatPolynomial_le_one hz K (by omega : 0 < N + 1)) hθ.1
  unfold mixedPolynomial
  linarith only [h₁, h₂]

private theorem checkPolynomial_erasure_lower {R r : ℝ} (hR : 0 < R) (hRr : R ≤ r) (hr : r ≤ 1)
    {j₀ m : ℕ} (hj₀ : 0 < j₀) (hm : 0 < m) :
    1 - r^m ≤ (1 - r) * (checkNormalizer R j₀ m * checkPolynomial R j₀ m r) := by
  let C := 2 * (j₀ : ℝ)^2 / R^j₀
  have hj : 0 < (j₀ : ℝ) := Nat.cast_pos.mpr hj₀
  have hr₀ : 0 ≤ r := hR.le.trans hRr
  have hg : 0 ≤ 1 - r := sub_nonneg.mpr hr
  have hZ := ((Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)).ne'
  have hC : 0 < C := by unfold C; positivity
  have hrepair : (j₀ : ℝ) ≤ (C / j₀) * r^j₀ := by
    have hpow := pow_le_pow_left₀ hR.le hRr j₀
    have hmono := mul_le_mul_of_nonneg_left hpow (div_nonneg hC.le hj.le)
    have heq : C / j₀ * R^j₀ = 2 * (j₀ : ℝ) := by
      dsimp [C]
      field_simp [hj.ne', (pow_pos hR j₀).ne']
    linarith only [hmono, heq, hj]
  have hbern : 1 - r^j₀ ≤ (1 - r) * j₀ := by
    have hones : ∑ i ∈ range j₀, r^i ≤ ∑ _i ∈ range j₀, (1 : ℝ) :=
      sum_le_sum fun _ _ => pow_le_one₀ hr₀ hr
    simpa [geom_sum_mul_neg, sum_const, nsmul_eq_mul, mul_comm] using
      mul_le_mul_of_nonneg_right hones hg
  have hcoeff :
      ∑ i ∈ range m, C / ((j₀ : ℝ) + i) * r^(j₀ + i) ≥ (C / j₀) * r^j₀ := by
    simpa using single_le_sum (f := fun i : ℕ => C / ((j₀ : ℝ) + i) * r^(j₀ + i))
      (fun i _ => mul_nonneg (div_nonneg hC.le (by positivity)) (pow_nonneg hr₀ _))
      (mem_range.mpr hm)
  have hdecomp : (1 - r) * (checkNormalizer R j₀ m * checkPolynomial R j₀ m r) =
      r^j₀ * (1 - r^m) + (1 - r) *
        (∑ i ∈ range m, C / ((j₀ : ℝ) + i) * r^(j₀ + i)) := by
    unfold checkPolynomial
    rw [mul_div_cancel₀ _ hZ]
    change (1 - r) * (∑ i ∈ range m, (1 + C / ((j₀ : ℝ) + i)) * r^(j₀ + i)) = _
    simp only [add_mul, one_mul, sum_add_distrib, mul_add]
    have hs : (∑ i ∈ range m, r^(j₀ + i)) = r^j₀ * (∑ i ∈ range m, r^i) := by
      simp only [pow_add, mul_sum]
    rw [hs]
    congr 1
    rw [mul_comm (1 - r), mul_assoc, geom_sum_mul_neg]
  have hflat := sub_nonneg.mpr (pow_le_one₀ hr₀ hr (n := m))
  have hrest := mul_le_mul_of_nonneg_left (hrepair.trans hcoeff) hg
  have hloss := mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_one₀ hr₀ hr (n := j₀)))
    (sub_le_self 1 (pow_nonneg hr₀ m))
  rw [hdecomp]
  nlinarith only [hbern, hrest, hloss, hflat]

private theorem erasure_certificate_at_capacity {R θ : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ m K N : ℕ} (hj₀ : 1 ≤ j₀) (hm : 0 < m) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hcrit : 1 - R ≤ (N : ℝ) * m / (checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m : ℝ))) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (1 - R) * mixedPolynomial K N θ (1 - checkPolynomial R j₀ m r) ≤ 1 - r := by
  intro r hr
  let q := 1 - R
  let ρ := checkPolynomial R j₀ m r
  let Z := checkNormalizer R j₀ m
  let M : ℕ := j₀ - 1 + m
  have hq : 0 < q := sub_pos.mpr hR'
  have hZ : 0 < Z := (Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)
  have hM : m ≤ M := Nat.le_add_left m _
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr (hm.trans_le hM)
  have hcut : r^M ≤ ρ := by
    rw [show M = j₀ + m - 1 by dsimp [M]; omega]
    exact checkPolynomial_ge_lastPower hR hr j₀ hm
  have hρ := checkPolynomial_unit hR hr j₀ hm
  have hy : 1 - ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hρ.2, sub_le_self _ hρ.1⟩
  by_cases hRr : R ≤ r
  · have hρp : 0 < ρ := (pow_pos (hR.trans_le hRr) M).trans_le hcut
    have hcoef : q / N * ((M : ℝ) / m) ≤ 1 / Z := by
      have hcrit' : q ≤ (N : ℝ) * m / (Z * (M : ℝ)) := by
        simpa only [q, Z, M, Nat.cast_add] using hcrit
      have hc := (le_div_iff₀ (mul_pos hZ hMR)).mp hcrit'
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hNR hmR) hZ]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hc
    have hlow : (1 - r^m) / Z ≤ (1 - r) * ρ := by
      apply (div_le_iff₀ hZ).mpr
      simpa [Z, ρ, mul_comm, mul_left_comm, mul_assoc] using
        checkPolynomial_erasure_lower hR hRr hr.2 hj₀ hm
    have hv := mixedPolynomial_mul_gap_le hy hθ hK hN
    have hgap := (sub_le_sub_left hcut 1).trans (geomGap_le_scaled hr hm hM)
    refine (mul_le_mul_iff_left₀ hρp).mp ?_
    have hsimple : mixedPolynomial K N θ (1 - ρ) * ρ ≤ (1 - ρ) / N := by
      simpa only [sub_sub_cancel] using hv
    calc
      _ = q * (mixedPolynomial K N θ (1 - ρ) * ρ) := mul_assoc _ _ _
      _ ≤ q * ((1 - ρ) / N) := mul_le_mul_of_nonneg_left hsimple hq.le
      _ = (q / N) * (1 - ρ) := by ring
      _ ≤ (q / N) * ((M : ℝ) / m * (1 - r^m)) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      _ ≤ (1 - r^m) / Z := by
        simpa only [← mul_assoc, one_div, inv_mul_eq_div] using
          mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2 (n := m)))
      _ ≤ _ := by simpa [mul_comm, mul_left_comm, mul_assoc] using hlow
  · have h := mul_le_mul_of_nonneg_left (mixedPolynomial_le_one hy hθ K hN) hq.le
    rw [mul_one] at h
    exact h.trans (by dsimp [q]; linarith)

private noncomputable def checkDerivative (R : ℝ) (j₀ m : ℕ) (r : ℝ) : ℝ :=
  (∑ i ∈ range m, checkWeight R j₀ i * ((j₀ + i : ℕ) : ℝ) * r^(j₀ + i - 1)) /
    checkNormalizer R j₀ m

private theorem hasDerivAt_checkPolynomial (R : ℝ) (j₀ m : ℕ) (r : ℝ) :
    HasDerivAt (checkPolynomial R j₀ m) (checkDerivative R j₀ m r) r := by
  unfold checkPolynomial checkDerivative
  apply HasDerivAt.div_const
  have hsum := HasDerivAt.sum (u := range m)
    (A := fun i (z : ℝ) => checkWeight R j₀ i * z ^ (j₀ + i))
    (fun i _ => (((hasDerivAt_id r).pow (j₀ + i)).const_mul (checkWeight R j₀ i)))
  have heq : (∑ i ∈ range m, fun z : ℝ => checkWeight R j₀ i * z ^ (j₀ + i)) =
      (fun z : ℝ => ∑ i ∈ range m, checkWeight R j₀ i * z ^ (j₀ + i)) := by
    funext z
    rw [Finset.sum_apply]
  rw [heq] at hsum
  simpa only [id_eq, mul_one, mul_assoc] using hsum

private theorem continuous_checkDerivative (R : ℝ) (j₀ m : ℕ) :
    Continuous (checkDerivative R j₀ m) := by
  unfold checkDerivative
  fun_prop

private theorem continuous_checkPolynomial (R : ℝ) (j₀ m : ℕ) :
    Continuous (checkPolynomial R j₀ m) :=
  continuous_iff_continuousAt.mpr fun r => (hasDerivAt_checkPolynomial R j₀ m r).continuousAt

private theorem checkDerivative_nonneg {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (j₀ : ℕ)
    {m : ℕ} (hm : 0 < m) : 0 ≤ checkDerivative R j₀ m r :=
  div_nonneg (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (checkWeight_pos hR j₀ i).le
    (Nat.cast_nonneg _)) (pow_nonneg hr _))
    ((Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m)).le

private theorem checkDerivative_pos {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {j₀ m : ℕ}
    (hj₀ : 0 < j₀) (hm : 0 < m) : 0 < checkDerivative R j₀ m r := by
  unfold checkDerivative
  refine div_pos ?_ ((Nat.cast_pos.mpr hm).trans_le (checkNormalizer_ge hR j₀ m))
  refine (mul_pos (mul_pos (checkWeight_pos hR j₀ 0)
    (Nat.cast_pos.mpr (show 0 < j₀ + 0 by omega))) (pow_pos hr (j₀ + 0 - 1))).trans_le ?_
  exact single_le_sum (fun i _ => mul_nonneg (mul_nonneg (checkWeight_pos hR j₀ i).le
    (Nat.cast_nonneg _)) (pow_nonneg hr.le _)) (mem_range.mpr hm)

/-- Proposition 1's exact-rate certificate is strictly below capacity at
each finite truncation. The proof integrates the scalar BEC certificate. -/
theorem exactRate_finiteGap {R θ : ℝ} (hR : 0 < R) (hR' : R < 1)
    {j₀ m K N : ℕ} (hj₀ : 1 ≤ j₀) (hm : 0 < m) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hrate : mixedDesignRate R j₀ m K N θ = R) :
    (N : ℝ) * m / (checkNormalizer R j₀ m * ((j₀ - 1 : ℕ) + m : ℝ)) < 1 - R := by
  let q := 1 - R
  let ρ := checkPolynomial R j₀ m
  let D := checkDerivative R j₀ m
  let lam := mixedPolynomial K N θ
  let f : ℝ → ℝ := fun r => 1 - ρ r
  let g : ℝ → ℝ := fun z => q * lam z
  have hf (r : ℝ) : HasDerivAt f (-D r) r :=
    (hasDerivAt_checkPolynomial R j₀ m r).const_sub 1
  have hfC : Continuous f := continuous_const.sub (continuous_checkPolynomial R j₀ m)
  have hDC : Continuous D := continuous_checkDerivative R j₀ m
  have hgC : Continuous g := (continuous_mixedPolynomial K N θ).const_mul q
  have hf₀ : f 0 = 1 := by simp [f, ρ, checkPolynomial_endpoint_zero R hj₀]
  have hf₁ : f 1 = 0 := by simp [f, ρ, checkPolynomial_endpoint_one hR j₀ hm]
  have hleft : (∫ r in (0 : ℝ)..1, g (f r) * D r) = q * mixedIntegral K N θ := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := 1) (f := f) (f' := fun r => -D r) (g := g)
      (fun r _ => hf r) hDC.neg.continuousOn hgC
    rw [hf₀, hf₁, intervalIntegral.integral_symm (a := (0 : ℝ)) (b := 1)] at h
    simp only [Function.comp_def, mul_neg, intervalIntegral.integral_neg, neg_inj] at h
    rw [h, show g = fun z => q * mixedPolynomial K N θ z from rfl,
      intervalIntegral.integral_const_mul, integral_mixedPolynomial]
  have hright : (∫ r in (0 : ℝ)..1, (1 - r) * D r) = checkIntegral R j₀ m := by
    let u : ℝ → ℝ := fun r => 1 - r
    have hu (r : ℝ) : HasDerivAt u (-1) r := (hasDerivAt_id r).const_sub 1
    have huC : Continuous u := continuous_const.sub continuous_id
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) huC.continuousOn (continuous_checkPolynomial R j₀ m).continuousOn
      (fun r _ => hu r) (fun r _ => hasDerivAt_checkPolynomial R j₀ m r)
      (continuous_const.intervalIntegrable (μ := volume) 0 1) (hDC.intervalIntegrable (μ := volume) 0 1)
    change (∫ r in (0 : ℝ)..1, u r * D r) = _
    rw [h]
    simp only [u, sub_self, zero_mul, sub_zero, checkPolynomial_endpoint_zero R hj₀,
      neg_one_mul, intervalIntegral.integral_neg, mul_zero, zero_sub, neg_neg, integral_checkPolynomial]
  by_contra! hcrit
  have hstep := erasure_certificate_at_capacity hR hR' hj₀ hm hK hN hθ hcrit
  have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (0 : ℝ)) (b := 1) zero_lt_one (hgC.comp hfC |>.mul hDC).continuousOn
    ((continuous_const.sub continuous_id).mul hDC).continuousOn
    (fun r hr => mul_le_mul_of_nonneg_right (hstep r ⟨hr.1.le, hr.2⟩)
      (checkDerivative_nonneg hR hr.1.le j₀ hm)) (by
      have hr : R / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
      refine ⟨R / 2, hr, mul_lt_mul_of_pos_right ?_ (checkDerivative_pos hR (by positivity) hj₀ hm)⟩
      have hρ := checkPolynomial_unit hR hr j₀ hm
      have hy : f (R / 2) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr hρ.2, sub_le_self _ hρ.1⟩
      have h := mul_le_mul_of_nonneg_left (mixedPolynomial_le_one hy hθ K hN)
        (sub_nonneg.mpr hR'.le)
      have hq : q < 1 - R / 2 := by dsimp [q]; linarith
      exact (mul_one q ▸ h).trans_lt hq)
  change (∫ r in (0 : ℝ)..1, g (f r) * D r) <
    ∫ r in (0 : ℝ)..1, (1 - r) * D r at hstrict
  rw [hleft, hright] at hstrict
  have hrate' := (mixedIntegral_rate_iff hR' hN hθ).mp hrate
  rw [hrate', mul_div_cancel₀ _ (sub_pos.mpr hR').ne'] at hstrict
  exact hstrict.false

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity
