import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MixtureKL

/-! The positive inverse of the average-error divergence and its continuity. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {m δ : ℝ}

theorem phi_unique (hm : m ∈ Ioc 0 1) (hd : 0 < δ) :
    ∃! a : ℝ, 0 < a ∧ phiMu m a = δ := by
  let u := Real.sqrt (2*δ) / m
  have hu : 0 < u := div_pos (sqrt_pos.mpr (by positivity)) hm.1
  have he : m^2*u^2/2 = δ := by
    unfold u
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have h : 0 < m := hm.1
    field_simp
  have hc : ContinuousOn (phiMu m) (Icc 0 u) :=
    phi_continuous.comp (f := fun a => (m,a)) (by fun_prop) fun _ ha => ⟨hm,ha.1⟩
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc hu.le hc
    (show δ ∈ Icc (phiMu m 0) (phiMu m u) from
      ⟨by rw [phi_zero]; exact hd.le, he ▸ (phi_bounds hm hu.le).1⟩)
  have hne : 0 < a := ha.1.lt_of_ne fun h => by subst a; rw [phi_zero] at heq; linarith
  exact ⟨a,⟨hne,heq⟩, fun b hb => (phi_strictMono hm).injOn hb.1.le ha.1 (hb.2.trans heq.symm)⟩

/-- Unique positive root, extended by zero off the parameter domain. -/
noncomputable def phiRoot (m δ : ℝ) : ℝ := by
  classical
  exact if h : m ∈ Ioc 0 1 ∧ 0 < δ then (phi_unique h.1 h.2).exists.choose else 0

theorem phiRoot_spec (hm : m ∈ Ioc 0 1) (hd : 0 < δ) :
    0 < phiRoot m δ ∧ phiMu m (phiRoot m δ) = δ := by
  unfold phiRoot
  rw [dite_eq_left (And.intro hm hd)]
  exact (phi_unique hm hd).exists.choose_spec

theorem phiRoot_one (hd : 0 < δ) : phiRoot 1 δ = Real.sqrt (2*δ) := by
  obtain ⟨h,h'⟩ := phiRoot_spec (m := 1) (by simp) hd
  rw [phi_one] at h'
  exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr (by nlinarith) |>.symm

theorem phiRoot_bracket (hm : m ∈ Ioo 0 1) (hd : 0 < δ) :
    Real.sqrt (2*δ/m) < phiRoot m δ ∧ phiRoot m δ < Real.sqrt (2*δ)/m := by
  obtain ⟨h,h'⟩ := phiRoot_spec ⟨hm.1,hm.2.le⟩ hd
  obtain ⟨hl,hu⟩ := phi_strict hm h
  rw [h'] at hl hu
  constructor
  · exact (Real.sqrt_lt' h).mpr ((div_lt_iff₀ hm.1).mpr (by nlinarith))
  · rw [lt_div_iff₀ hm.1]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)


set_option maxHeartbeats 450000 in
theorem phiRoot_continuous :
    ContinuousOn (fun p : ℝ × ℝ => phiRoot p.1 p.2) (Ioc 0 1 ×ˢ Ioi 0) := by
  let D : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioi 0
  intro p hp
  obtain ⟨hr,he⟩ := phiRoot_spec hp.1 hp.2
  have hc (x : ℝ) (hx : 0 ≤ x) :
      ContinuousWithinAt (fun q : ℝ × ℝ => phiMu q.1 x - q.2) D p := by
    have h : ContinuousOn (fun q : ℝ × ℝ => phiMu q.1 x) D :=
      phi_continuous.comp (s := D) (f := fun q : ℝ × ℝ => (q.1,x))
        (continuous_fst.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq.1,hx⟩)
    exact (h p hp).sub continuous_snd.continuousWithinAt
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : 0 ≤ x
    · have hlt : phiMu p.1 x - p.2 < 0 := sub_neg.mpr
        ((phi_strictMono hp.1 h hr.le hx).trans_eq he)
      filter_upwards [self_mem_nhdsWithin, (hc x h).eventually (gt_mem_nhds hlt)] with q hq hq'
      obtain ⟨hqr,hqe⟩ := phiRoot_spec hq.1 hq.2
      exact ((phi_strictMono hq.1).lt_iff_lt h hqr.le).mp
        ((sub_neg.mp hq').trans_eq hqe.symm)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (lt_of_not_ge h).trans (phiRoot_spec hq.1 hq.2).1
  · intro x hx
    have h := (hr.trans hx).le
    have hlt : 0 < phiMu p.1 x - p.2 := sub_pos.mpr
      (he.symm.trans_lt (phi_strictMono hp.1 hr.le h hx))
    filter_upwards [self_mem_nhdsWithin, (hc x h).eventually (lt_mem_nhds hlt)] with q hq hq'
    obtain ⟨hqr,hqe⟩ := phiRoot_spec hq.1 hq.2
    exact ((phi_strictMono hq.1).lt_iff_lt hqr.le h).mp
      (hqe.trans_lt (sub_pos.mp hq'))


run_cmd do
  for result in #[``phi_unique, ``phiRoot_spec, ``phiRoot_one, ``phiRoot_bracket, ``phiRoot_continuous] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
