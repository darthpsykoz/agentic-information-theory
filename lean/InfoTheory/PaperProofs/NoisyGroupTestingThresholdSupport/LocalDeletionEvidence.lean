import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.VanishingStrongScores

/-! Incidence counting and the finite success split for the local evidence converse. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- The decoder's success probability for the paper's modified experiment. -/
noncomputable def modifiedDecoderSuccess {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p : ℝ) (H : Finset (Fin n)) (pool : Test → Finset (Fin n)) (k : ℕ)
    (D : Finset (Fin n) → (Finset (Fin n) × (Test → Bool)) → ℝ) : ℝ :=
  (∑ S ∈ supports k, ∑ o, modifiedObservationMass p H pool S o * D S o)/(n.choose k : ℝ)

/-- Exact expectation of a statistic of the uniformly sampled subset. -/
theorem completionSample_integral {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (U : Finset V) (k : ℕ) (f : Finset V → ℝ) :
    (∫ S, f S ∂completionSample U k) = (∑ S ∈ U.powersetCard k, f S)/(U.card.choose k : ℝ) := by
  unfold completionSample Measure.uniformOfFinset
  have h (S : Finset V) (hS : S ∈ U.powersetCard k) :
      Integrable f ((↑(U.powersetCard k).card : ℝ≥0∞)⁻¹ • Measure.dirac S) := by
    apply Integrable.of_finite.smul_measure
    have hcard := Finset.card_pos.mpr ⟨S,hS⟩
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hcard.ne')
  rw [integral_finsetSum_measure h]
  simp only [integral_smul_measure, integral_dirac, Finset.card_powersetCard, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

set_option maxHeartbeats 700000 in
/-- Exact decomposition into successful weak decisions and the strong event,
using the true finite channel law and the uniform support prior. -/
theorem modifiedDecoderSuccess_le_weak_add_strong {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {Test : Type*} [Fintype Test] [DecidableEq Test] (pool : Test → Finset (Fin n))
    (H : Finset (Fin n)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ)
    (D : Finset (Fin n) → (Finset (Fin n) × (Test → Bool)) → ℝ)
    (hD : ∀ S o, 0 ≤ D S o) (hDsum : ∀ o, ∑ S ∈ supports k, D S o ≤ 1) :
    modifiedDecoderSuccess p H pool k D ≤
      Real.exp t*(n.choose (k-1) : ℝ)/(n.choose k : ℝ) +
      ∫ S, allStrongProbability pool H S p hp t ∂completionSample Finset.univ k := by
  classical
  let M := modifiedObservationMass p H pool
  let e S o := ∃ i ∈ S \ H, deletionLogLikelihood p H pool S i o ≤ t
  have hp' : p < 1 := hp.2.trans (by norm_num)
  have hweak := modifiedObservation_weakDeletion_probability_le H pool hk (by simpa using hkn)
    hp.1 hp' D hD hDsum t
  simp only [Fintype.card_fin] at hweak
  have hS (S : Finset (Fin n)) :
      (∑ o, if e S o then 0 else M S o) = allStrongProbability pool H S p hp t := by
    let P := Measure.infinitePi (conditionalTestLaw p hp.1.le hp'.le pool S)
    let E : Set (Test → Bool) :=
      {y | ∀ i ∈ S \ H, t < deletionLogLikelihood p H pool S i (S ∩ H,y)}
    let B : Finset (Test → Bool) := Finset.univ.filter fun y => y ∈ E
    rw [Fintype.sum_prod_type]
    have hb :
        (∑ h : Finset (Fin n), ∑ y : Test → Bool, if e S (h,y) then 0 else M S (h,y)) =
          ∑ y : Test → Bool, if y ∈ E then M S (S ∩ H,y) else 0 := by
      rw [Finset.sum_eq_single_of_mem (S ∩ H) (Finset.mem_univ _)]
      · apply Finset.sum_congr rfl
        intro y _
        have he : ¬ e S (S ∩ H,y) ↔ y ∈ E := by simp [e, E, not_le]
        by_cases hy : y ∈ E
        · simp [hy, he.mpr hy]
        · have hh : e S (S ∩ H, y) := not_not.mp (fun l => hy (he.mp l))
          simp [hy, hh]
      · intro h _ hh
        apply Finset.sum_eq_zero
        intro y _
        simp [M, modifiedObservationMass, hh]
    rw [hb, ← Finset.sum_filter]
    change (∑ y ∈ B, M S (S ∩ H,y)) = P.real E
    have hmass (y : Test → Bool) : M S (S ∩ H,y) = P.real {y} := by
      change modifiedObservationMass p H pool S (S ∩ H,y) = P.real {y}
      rw [← modifiedObservationMass_eq_real_probability p hp.1.le hp'.le H S pool]
      rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have he : (fun z : Test → Bool => (S ∩ H,z)) ⁻¹' {(S ∩ H,y)} = {y} := by ext z; simp
      rw [he]
    simp_rw [hmass, measureReal_def, ← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
      sum_measure_singleton]
    congr 2
    ext y
    simp [B]
  have hsplit (S : Finset (Fin n)) (hS : S ∈ supports k) (o) :
      M S o*D S o ≤ (if e S o then M S o*D S o else 0) + (if e S o then 0 else M S o) := by
    by_cases he : e S o
    · simp [he]
    · have hd : D S o ≤ 1 := (Finset.single_le_sum (f := fun S => D S o)
        (fun _ _ => hD _ o) hS).trans (hDsum o)
      have hM : 0 ≤ M S o := by
        change 0 ≤ modifiedObservationMass p H pool S o
        rw [← modifiedObservationMass_eq_real_probability p hp.1.le hp'.le H S pool]
        exact measureReal_nonneg
      simpa [he] using mul_le_of_le_one_right hM hd
  rw [modifiedDecoderSuccess, completionSample_integral, Finset.card_univ, Fintype.card_fin]
  change (∑ S ∈ supports k, ∑ o, M S o*D S o)/(n.choose k : ℝ) ≤
    Real.exp t*(n.choose (k-1) : ℝ)/(n.choose k : ℝ) +
      (∑ S ∈ supports k, allStrongProbability pool H S p hp t)/(n.choose k : ℝ)
  calc
    _ ≤ ((∑ S ∈ supports k, ∑ o, if e S o then M S o*D S o else 0) +
        ∑ S ∈ supports k, ∑ o, if e S o then 0 else M S o)/(n.choose k : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun o _ => hsplit S hS o
    _ ≤ _ := by
      rw [add_div]
      simp_rw [hS]
      refine add_le_add ?_ le_rfl
      convert hweak using 2
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro o _
      by_cases he : e S o
      · have h : ∃ i ∈ S \ H, deletionLogLikelihood p H pool S i o ≤ t := he
        simp only [if_pos he, if_pos h, M]
      · have h : ¬ ∃ i ∈ S \ H, deletionLogLikelihood p H pool S i o ≤ t := he
        simp only [if_neg he, if_neg h]

/-- Sum a weight over item-row incidences in either order. -/
theorem cavityCost_sum {n : ℕ} {Test : Type*} [Fintype Test] (pool : Test → Finset (Fin n))
    (H : Finset (Fin n)) (hpool : ∀ j, pool j ⊆ Hᶜ) (w : Test → ℝ) :
    (∑ i ∈ Hᶜ, ∑ j ∈ incidentRows pool i, w j) = ∑ j, ((pool j).card : ℝ)*w j := by
  classical
  simp only [incidentRows, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  have hh : Hᶜ.filter (fun i => i ∈ pool j) = pool j := Finset.filter_mem_eq_inter.trans
    (Finset.inter_eq_right.mpr (hpool j))
  rw [hh, Finset.sum_const, nsmul_eq_mul]

/-- Finite Markov selection of a linear-size set of eligible items. -/
theorem cavityCost_select {n : ℕ} (H : Finset (Fin n)) (v : Fin n → ℝ)
    {δ L : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1/3)) (hL : 0 < L)
    (hv : ∀ i, 0 ≤ v i)
    (havg : (∑ i ∈ Hᶜ, v i) ≤ (1-2*δ)*n*L)
    (hH : (H.card : ℝ) ≤ δ/(2*(1-δ))*n) :
    let J := Hᶜ.filter (fun i => v i ≤ (1-δ)*L)
    δ/(2*(1-δ))*n ≤ (J.card : ℝ) := by
  classical
  intro J
  let B := Hᶜ.filter (fun i => (1-δ)*L < v i)
  have hB : (B.card : ℝ)*((1-δ)*L) ≤ (∑ i ∈ Hᶜ, v i) := by
    calc
      _ = ∑ _i ∈ B, (1-δ)*L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, v i := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hv i)
  have hpos : 0 < (1-δ)*L := mul_pos (by linarith [hδ.2]) hL
  have hbound : (B.card : ℝ) ≤ (1-2*δ)/(1-δ)*n := by
    calc
      _ ≤ (1-2*δ)*n*L/((1-δ)*L) := (le_div_iff₀ hpos).mpr (hB.trans havg)
      _ = _ := by field_simp
  have hcard : B.card+J.card = n-H.card := by
    have he := Finset.card_filter_add_card_filter_not (s := Hᶜ) (p := fun i => (1-δ)*L < v i)
    simp only [not_lt] at he
    simpa [B,J, Finset.card_compl] using he
  have hcard' : (B.card : ℝ)+(J.card : ℝ) = n-H.card := by
    have hnH : H.card ≤ n := by simpa using H.card_le_univ
    rw [← Nat.cast_sub hnH]
    exact_mod_cast hcard
  have hcoef : (1-2*δ)/(1-δ) + 2*(δ/(2*(1-δ))) = 1 := by
    field_simp [show 1-δ ≠ 0 by linarith [hδ.2]]
    ring
  linarith [congrArg (fun x : ℝ => x*(n : ℝ)) hcoef]

private theorem choose_pred_ratio {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (n.choose (k-1) : ℝ)/(n.choose k : ℝ) = (k : ℝ)/(n-k+1) := by
  have hk1 : k-1 ≤ k := Nat.sub_le _ _
  have hs : k-(k-1) = 1 := by omega
  have h1 : k.choose (k-1) = k := by rw [Nat.choose_symm hk, Nat.choose_one_right]
  have h := Nat.choose_mul (n := n) hk1
  rw [h1, hs, Nat.choose_one_right, show n-(k-1) = n-k+1 by omega] at h
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hR : (n.choose k : ℝ)*k = (n.choose (k-1) : ℝ)*((n : ℝ)-k+1) := by
    rw [← Nat.cast_sub hkn, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    exact_mod_cast h
  apply (div_eq_div_iff (by exact_mod_cast Nat.choose_ne_zero hkn)
    (show (n : ℝ)-k+1 ≠ 0 by linarith)).mpr
  linarith [hR]

/-- The successful weak-deletion term tends to zero at every positive slack. -/
theorem weakDeletion_error_vanishes {θ η : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      let k := ⌊(n : ℝ)^θ⌋₊
      Real.exp ((1-θ-η)*Real.log n)*(n.choose (k-1) : ℝ)/(n.choose k : ℝ)) atTop (𝓝 0) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow := ((tendsto_rpow_atTop hθ.1).comp hN).eventually_ge_atTop 1
  have hsm := (tendsto_rpow_neg_atTop (sub_pos.mpr hθ.2)).comp hN
  have hsm' : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(θ-1) ≤ 1/2 := by
    simpa only [Function.comp_def, neg_sub] using hsm.eventually_le_const (show (0 : ℝ) < 1/2 by norm_num)
  have hl : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hu : Tendsto (fun n : ℕ => 2*(n : ℝ)^(-η)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη).comp hN).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (Eventually.of_forall fun n => ?_) ?_
  · dsimp only
    positivity
  filter_upwards [eventually_gt_atTop (0 : ℕ), hpow, hsm'] with n hn hpow hsm
  let k := ⌊(n : ℝ)^θ⌋₊
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hk : 0 < k := Nat.floor_pos.mpr hpow
  have hkn : (k : ℝ) ≤ (n : ℝ)^θ := Nat.floor_le (by positivity)
  have hsmall : (n : ℝ)^θ ≤ (n : ℝ)/2 := by
    rw [Real.rpow_sub hn₀, Real.rpow_one, div_le_iff₀ hn₀] at hsm
    linarith
  have hkn' : k ≤ n := by
    exact_mod_cast (show (k : ℝ) ≤ n from hkn.trans (hsmall.trans (by linarith)))
  have hratio : (k : ℝ)/((n : ℝ)-k+1) ≤ 2*(n : ℝ)^θ/n := by
    calc
      _ ≤ (n : ℝ)^θ/((n : ℝ)-k+1) :=
        div_le_div_of_nonneg_right hkn (by linarith [hkn.trans hsmall])
      _ ≤ (n : ℝ)^θ/((n : ℝ)/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hkn.trans hsmall])
      _ = _ := by ring
  change Real.exp ((1-θ-η)*Real.log n)*(n.choose (k-1) : ℝ)/(n.choose k : ℝ) ≤ _
  rw [mul_div_assoc, choose_pred_ratio hk hkn']
  calc
    _ ≤ Real.exp ((1-θ-η)*Real.log n)*(2*(n : ℝ)^θ/n) :=
      mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
    _ = 2*(n : ℝ)^(-η) := by
      rw [mul_comm (1-θ-η), ← Real.rpow_def_of_pos hn₀]
      have h := (Real.rpow_add hn₀ (1-θ-η) θ).symm
      rw [show 1-θ-η+θ = -η+1 by ring, Real.rpow_add_one hn₀.ne'] at h
      field_simp
      nlinarith [h]

open Lean in
run_cmd do
  for decl in #[``modifiedDecoderSuccess, ``completionSample_integral, ``modifiedDecoderSuccess_le_weak_add_strong,
      ``cavityCost_sum, ``cavityCost_select, ``weakDeletion_error_vanishes] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
