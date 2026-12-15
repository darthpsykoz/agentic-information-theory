import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MixtureInverse

/-! Fourth-order control by comparison to the Gaussian with the same mean. -/

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {m a δ : ℝ}

private noncomputable def second (m a : ℝ) :=
  (1-m)^2 * exp (m^2 * a^2) +
  2*m*(1-m) * exp (-(m*(1-m)) * a^2) +
  m^2 * exp ((1-m)^2 * a^2)

private theorem mix_second (m a : ℝ) :
    Integrable (fun x => mixRatio m a x ^ 2 / shiftRatio (m*a) x) nullNormal ∧
    (∫ x, mixRatio m a x ^ 2 / shiftRatio (m*a) x ∂nullNormal) = second m a := by
  let R := fun b c x => exp ((b-m*a)*(c-m*a)) * shiftRatio (b+c-m*a) x
  have hi (b c : ℝ) : Integrable (R b c) nullNormal :=
    ((shiftRatio_lp _).integrable (by norm_num)).const_mul _
  have he (b c : ℝ) : (∫ x, R b c x ∂nullNormal) = exp ((b-m*a)*(c-m*a)) := by
    unfold R
    rw [integral_const_mul, shift_mean, mul_one]
  have hR (b c x : ℝ) : R b c x = shiftRatio b x * shiftRatio c x / shiftRatio (m*a) x := by
    unfold R shiftRatio
    rw [← exp_add, ← exp_add, ← exp_sub]
    congr 1; ring
  have h (x : ℝ) : mixRatio m a x ^ 2 / shiftRatio (m*a) x =
      (1-m)^2 * R 0 0 x + 2*m*(1-m)*R 0 a x + m^2 * R a a x := by
    simp only [hR, mixRatio, show shiftRatio 0 x = 1 by simp [shiftRatio]]
    ring
  simp_rw [h]
  have hadd : Integrable (fun x => (1-m)^2 * R 0 0 x + 2*m*(1-m)*R 0 a x) nullNormal :=
    ((hi 0 0).const_mul _).add ((hi 0 a).const_mul _)
  refine ⟨hadd.add ((hi a a).const_mul _), ?_⟩
  rw [integral_add hadd ((hi a a).const_mul _),
    integral_add ((hi 0 0).const_mul _) ((hi 0 a).const_mul _)]
  simp_rw [integral_const_mul, he]
  unfold second
  rw [show (0-m*a)*(0-m*a) = m^2*a^2 by ring,
      show (0-m*a)*(a-m*a) = -(m*(1-m))*a^2 by ring,
      show (a-m*a)*(a-m*a) = (1-m)^2*a^2 by ring]


private theorem phi_gap (hm : m ∈ Ioc 0 1) (a : ℝ) :
    phiMu m a - m^2*a^2/2 ≤ second m a - 1 := by
  have hp := (mixRatio_lp m a).integrable (by norm_num)
  have hi : MemLp (fun x => log (shiftRatio (m*a) x)) 2 nullNormal := by
    simp_rw [shiftRatio, log_exp]
    exact ((memLp_id_gaussianReal' 2 (by norm_num)).const_mul _).sub (memLp_const _)
  have hc : Integrable (fun x => mixRatio m a x * log (shiftRatio (m*a) x)) nullNormal :=
    (mixRatio_lp m a).integrable_mul hi
  obtain ⟨hs,he⟩ := mix_second m a
  have h : (∫ x, mixRatio m a x * log (mixRatio m a x) - mixRatio m a x *
      log (shiftRatio (m*a) x) ∂nullNormal) ≤
      ∫ x, mixRatio m a x ^ 2 / shiftRatio (m*a) x - mixRatio m a x ∂nullNormal := by
    apply integral_mono ((phi_integrable hm a).sub hc) (hs.sub hp)
    intro x
    simp only [Pi.sub_apply]
    have h₀ := mixRatio_pos hm a x
    have h₁ : 0 < shiftRatio (m*a) x := exp_pos _
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h₀ h₁)) h₀.le
    rw [log_div h₀.ne' h₁.ne', mul_sub, mul_sub, mul_one, ← mul_div_assoc, ← sq] at h
    exact h
  rw [integral_sub (phi_integrable hm a) hc, integral_sub hs hp, mix_cross, he, mix_mean] at h
  unfold phiMu
  linarith

private theorem exp_bound (ha : a ∈ Icc 0 1) {t : ℝ} (ht : |t| ≤ 1) :
    exp (t*a^2) ≤ 1 + t*a^2 + a^4 := by
  have h : |t*a^2| ≤ a^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    exact mul_le_of_le_one_left (sq_nonneg _) ht
  have hle : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (h.trans hle))
  nlinarith [sq_abs (t*a^2), abs_nonneg (t*a^2)]

/-- A uniform, non-asymptotic remainder for the mixture KL expansion. -/
theorem phi_remainder (hm : m ∈ Ioc 0 1) (ha : a ∈ Icc 0 1) :
    |phiMu m a - m^2*a^2/2| ≤ a^4 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (phi_bounds hm ha.1).1)]
  refine (phi_gap hm a).trans ?_
  have h₀ := hm.1
  have h₁ := hm.2
  have h := sub_nonneg.mpr h₁
  have h2 : m^2 ≤ 1 := by nlinarith
  have h3 : (1-m)^2 ≤ 1 := by nlinarith
  have h4 : m*(1-m) ≤ 1 := by nlinarith
  have hu := mul_le_mul_of_nonneg_left (exp_bound ha (t := m^2)
    (by rwa [abs_of_nonneg (sq_nonneg _)])) (sq_nonneg (1-m))
  have hv := mul_le_mul_of_nonneg_left (exp_bound ha (t := (1-m)^2)
    (by rwa [abs_of_nonneg (sq_nonneg _)])) (sq_nonneg m)
  have hw := mul_le_mul_of_nonneg_left (exp_bound ha (t := -(m*(1-m)))
    (by rw [abs_neg, abs_of_nonneg (mul_nonneg h₀.le h)]; exact h4))
      (show 0 ≤ 2*m*(1-m) by positivity)
  unfold second
  linarith only [hu,hv,hw]


/-- Proposition 2(3), with explicit relative error constant 4/m⁴. -/
theorem mixture_expansions (hm : m ∈ Ioc 0 1) :
    (fun a => phiMu m a - m^2*a^2/2) =O[𝓝[>] (0:ℝ)] (fun a => a^4) ∧
    (fun δ => phiRoot m δ / (Real.sqrt (2*δ)/m) - 1) =O[𝓝[>] (0:ℝ)] (fun δ => δ) := by
  constructor
  · apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with a ha hu
    have h : a ∈ Icc 0 1 := ⟨le_of_lt ha, le_of_lt hu⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    exact (phi_remainder hm h).trans (le_abs_self _)
  · apply IsBigO.of_bound (4/m^4)
    have hm0 := hm.1
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by positivity : 0 < m^2/2))] with δ hd hd'
    change 0 < δ at hd
    change δ < m^2/2 at hd'
    let r := phiRoot m δ
    let s := Real.sqrt (2*δ)
    obtain ⟨hr,he⟩ : 0 < r ∧ phiMu m r = δ := phiRoot_spec hm hd
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs2 : s^2 = 2*δ := Real.sq_sqrt (by positivity)
    have hb := (phi_bounds hm hr.le).1.trans_eq he
    have hr2 : r^2 ≤ 2*δ/m^2 := (le_div_iff₀ (by positivity : 0 < m^2)).mpr (by nlinarith)
    have hr1 : r ≤ 1 := by
      have h : 2*δ/m^2 ≤ 1 := (div_le_one (by positivity : 0 < m^2)).mpr (by linarith)
      nlinarith

    have hgap := (le_abs_self _).trans (phi_remainder hm ⟨hr.le,hr1⟩)
    rw [he] at hgap
    let u := r / (s/m)
    have hu : 0 < u := by unfold u; positivity
    have hu2 : u^2 = m^2*r^2/(2*δ) := by
      unfold u
      rw [div_pow, div_pow, hs2]
      field_simp
    have hu1 : u ≤ 1 := by
      have h : u^2 ≤ 1 := by
        rw [hu2, div_le_iff₀ (by positivity : 0 < 2*δ)]
        linarith
      nlinarith
    change ‖u - 1‖ ≤ 4/m^4 * ‖δ‖
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hu1), Real.norm_of_nonneg hd.le]
    calc
      _ ≤ 1 - u^2 := by nlinarith
      _ = (δ - m^2*r^2/2)/δ := by rw [hu2]; field_simp
      _ ≤ (2*δ/m^2)^2 / δ := by
        apply div_le_div_of_nonneg_right _ hd.le
        refine hgap.trans ?_
        convert pow_le_pow_left₀ (sq_nonneg _) hr2 2 using 1
        ring
      _ = _ := by field_simp; ring


run_cmd do
  for result in #[``phi_remainder, ``mixture_expansions] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
