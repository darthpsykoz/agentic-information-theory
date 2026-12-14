import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.CompletionEstimates
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.WeakEvidenceConcentration

/-! The asymptotic all-strong probability bound of Lemma 5. -/

open Filter Asymptotics Set MeasureTheory
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private theorem tendsto_logPow_div_rpow_nat (j : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (Real.log n)^j/(n : ℝ)^a) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (j : ℝ) ha).tendsto_div_nhds_zero
  simpa only [Function.comp_def, Real.rpow_natCast] using h.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Lemma 5 of the paper. For a deterministic linear-sized set of eligible items
in the trimmed design, the all-strong receiver event has probability (o(1))
under the uniform defective support and the channel noise. -/
theorem uniform_allStrong_probability_vanishes {p θ δ η c : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Ioo (0 : ℝ) (1/3)) (hη : η ∈ Ioo (0 : ℝ) (min (1-θ) (δ*θ/2)))
    (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ) (pool : Fin T → Finset (Fin n)) (H J : Finset (Fin n)),
      J ⊆ Hᶜ → c*n ≤ J.card →
      let L := Real.log n
      let k := ⌊(n : ℝ)^θ⌋₊
      let D := ⌈L^4⌉₊
      let ρ := (k : ℝ)/n*(1-1/L)
      (∀ j, ((pool j).card : ℝ) ≤ 4*n*L/k) →
      (∀ i, (incidentRows pool i).card ≤ D) →
      (∀ i ∈ J, (∑ j ∈ incidentRows pool i,
        deletionTiltMaximum θ p ((1-ρ)^((pool j).card-1))) ≤ (1-δ)*L) →
      (∫ S, allStrongProbability pool H S p hp ((1-θ-η)*L) ∂completionSample Finset.univ k) ≤ ε := by
  let γ := δ*θ/3
  have hγ : 0 < γ := by dsimp [γ]; positivity [hδ.1, hθ.1]
  have hbase := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := (Real.tendsto_log_atTop.comp hbase).eventually_ge_atTop 1
  have hpow := ((tendsto_rpow_atTop hθ.1).comp hbase).eventually_ge_atTop 2
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(θ-1) ≤ 1/2 := by
    have hh := tendsto_rpow_neg_atTop (sub_pos.mpr hθ.2)
    simp only [neg_sub] at hh
    exact (hh.comp hbase).eventually_le_const (by norm_num)
  have hterms : Tendsto (fun n : ℕ => 116*((Real.log n)^5/(n : ℝ)^γ) +
      8*((Real.log n)^2/(n : ℝ)^θ)) atTop (𝓝 0) := by
    simpa using ((tendsto_logPow_div_rpow_nat 5 hγ).const_mul 116).add
      ((tendsto_logPow_div_rpow_nat 2 hθ.1).const_mul 8)
  filter_upwards [weakEvidenceWeight_sum_mean_lower hp hθ hδ hη hc, hL, hpow, hsmall,
    hterms.eventually_le_const hε, eventually_ge_atTop (1 : ℕ)] with
    n hn hlog hpow hsmall hεn hn₁ T pool H J hJ hcJ L k D ρ hR hD hcost
  change 1 ≤ L at hlog
  change 2 ≤ (n : ℝ)^θ at hpow
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hLpos : 0 < L := zero_lt_one.trans_le hlog
  have hk' : (n : ℝ)^θ/2 ≤ k := by
    have h := Nat.lt_floor_add_one ((n : ℝ)^θ)
    change (n : ℝ)^θ < (k : ℝ)+1 at h
    linarith
  have hkpos : (0 : ℝ) < k := (by positivity : 0 < (n : ℝ)^θ/2).trans_le hk'
  have hkpow : (k : ℝ) ≤ (n : ℝ)^θ := Nat.floor_le (by positivity)
  have hk : k ≤ n := by
    have h : (n : ℝ)^θ ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hθ.2.le
    exact_mod_cast hkpow.trans h
  have hρ : ρ ∈ Icc (0 : ℝ) (1/2) := by
    have hminus : 0 ≤ 1-1/L := sub_nonneg.mpr ((div_le_iff₀ hLpos).mpr (by simpa using hlog))
    have hminus' : 1-1/L ≤ 1 := sub_le_self _ (div_nonneg zero_le_one hLpos.le)
    refine ⟨mul_nonneg (by positivity) hminus, ?_⟩
    calc
      _ ≤ ((k : ℝ)/n)*1 := mul_le_mul_of_nonneg_left hminus' (by positivity)
      _ ≤ (n : ℝ)^(θ-1) := by
        rw [mul_one, Real.rpow_sub hnpos, Real.rpow_one]
        exact div_le_div_of_nonneg_right hkpow hnpos.le
      _ ≤ _ := hsmall
  have hρ' : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1,hρ.2.trans (by norm_num)⟩
  let P := backgroundCubeMeasure (Fin n) ρ hρ'
  let t := (1-θ-η)*L
  let X := weakEvidenceWeight pool (convexMinorant D (signedWalkSurvival p hp t))
  let F := fun x => ∑ i ∈ J, X i x
  let μ := ∫ x, F x ∂P
  have hμ : (n : ℝ)^(1-θ+γ) ≤ μ := by
    rw [show μ = bernoulliCubeExpect (fun _ => ρ) F from backgroundCubeMeasure_integral ρ hρ' F]
    exact hn T pool J ρ hρ hcJ (fun i _ => hD i) hcost
  have hμpos := (Real.rpow_pos_of_pos hnpos (1-θ+γ)).trans_le hμ
  let R := ⌊4*(n : ℝ)*L/k⌋₊
  have hR' (j : Fin T) : (pool j).card ≤ R := Nat.le_floor (hR j)
  have hRbound : (R : ℝ) ≤ 8*(n : ℝ)^(1-θ)*L := by
    calc
      _ ≤ 4*(n : ℝ)*L/k := Nat.floor_le (by positivity)
      _ ≤ (4*(n : ℝ)*L)/((n : ℝ)^θ/2) := div_le_div_of_nonneg_left (by positivity)
        (by positivity) hk'
      _ = _ := by rw [Real.rpow_sub hnpos, Real.rpow_one]; ring
  have hDbound : (D : ℝ) ≤ 2*L^4 := by
    have hD₀ := (Nat.ceil_lt_add_one (a := L^4) (by positivity)).le
    change (D : ℝ) ≤ _ at hD₀
    have hL4 : 1 ≤ L^4 := one_le_pow₀ hlog
    linarith
  have hK : ((1+D*R : ℕ) : ℝ) ≤ 17*(n : ℝ)^(1-θ)*L^5 := by
    have hnr : 1 ≤ (n : ℝ)^(1-θ) := Real.one_le_rpow hn' (sub_nonneg.mpr hθ.2.le)
    have hL5 : 1 ≤ L^5 := one_le_pow₀ hlog
    have h1 : 1 ≤ (n : ℝ)^(1-θ)*L^5 := one_le_mul_of_one_le_of_one_le hnr hL5
    have h2 := mul_le_mul hDbound hRbound (by positivity : 0 ≤ (R : ℝ))
      (by positivity : 0 ≤ 2*L^4)
    push_cast
    nlinarith [h1,h2]
  let b := ((k : ℝ)-(n : ℝ)*ρ)/2
  let a := b*μ/(2*(n : ℝ))
  have hbval : b = (k : ℝ)/(2*L) := by dsimp [b, ρ]; field_simp; ring
  have hb : 0 < b := by rw [hbval]; positivity
  have hlower : (n : ℝ)^γ/(8*L) ≤ a := by
    dsimp only [a]
    rw [hbval]
    calc
      _ = (((n : ℝ)^θ/2)/(2*L))*((n : ℝ)^(1-θ+γ))/(2*n) := by
        have hr : (n : ℝ)^θ*(n : ℝ)^(1-θ+γ) = (n : ℝ)^γ*n := by
          rw [← Real.rpow_add hnpos, show θ+(1-θ+γ) = γ+1 by ring,
            Real.rpow_add_one hnpos.ne']
        field_simp
        nlinarith [hr]
      _ ≤ _ := by gcongr
  have hap : 0 < a := (by positivity : 0 < (n : ℝ)^γ/(8*L)).trans_le hlower
  have hstrong := uniform_allStrong_probability_bound (show 0 < n by omega) hk
    pool H J hJ hp t D R hD hR' hρ' hb hμpos
  refine hstrong.trans ?_
  have hA : 4*((1+D*R : ℕ) : ℝ)/μ ≤ 68*(L^5/(n : ℝ)^γ) := by
    calc
      _ ≤ (4*(17*(n : ℝ)^(1-θ)*L^5))/((n : ℝ)^(1-θ+γ)) := by gcongr
      _ = _ := by
        rw [Real.rpow_add hnpos]
        field_simp
        ring
  have hB : (n : ℝ)*ρ*(1-ρ)/b^2 ≤ 8*(L^2/(n : ℝ)^θ) := by
    have hN : (n : ℝ)*ρ ≤ k := by
      have hmul : (n : ℝ)*ρ = k*(1-1/L) := by dsimp [ρ]; field_simp
      rw [hmul]
      simpa using mul_le_mul_of_nonneg_left (by linarith [div_nonneg zero_le_one hLpos.le] :
        1-1/L ≤ 1) hkpos.le
    have hu : 1-ρ ≤ 1 := sub_le_self _ hρ.1
    have hNv : (n : ℝ)*ρ*(1-ρ) ≤ k := by
      simpa only [mul_one] using mul_le_mul hN hu (sub_nonneg.mpr hρ'.2) hkpos.le
    calc
      _ ≤ (k : ℝ)/b^2 := div_le_div_of_nonneg_right hNv (sq_nonneg _)
      _ = 4*L^2/k := by rw [hbval]; field_simp; ring
      _ ≤ 4*L^2/((n : ℝ)^θ/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hk'
      _ = _ := by ring
  have hC : 4/a ≤ 32*(L/(n : ℝ)^γ) := by
    calc
      _ ≤ 4/((n : ℝ)^γ/(8*L)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlower
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have hE : Real.exp (-(a/2)) ≤ 16*(L/(n : ℝ)^γ) := by
    have ha' : (a/2) ≤ Real.exp (a/2) := by linarith [Real.add_one_le_exp (a/2)]
    calc
      _ = (Real.exp (a/2))⁻¹ := Real.exp_neg _
      _ ≤ (a/2)⁻¹ := inv_anti₀ (by positivity) ha'
      _ = 2/a := by ring
      _ ≤ 2/((n : ℝ)^γ/(8*L)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlower
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have hlogpow : L/(n : ℝ)^γ ≤ L^5/(n : ℝ)^γ := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [pow_one] using pow_le_pow_right₀ hlog (show 1 ≤ 5 by norm_num)
  have hε' : 116*(L^5/(n : ℝ)^γ)+8*(L^2/(n : ℝ)^θ) ≤ ε := hεn
  change (4*((1+D*R : ℕ) : ℝ)/μ + (n : ℝ)*ρ*(1-ρ)/b^2) + (4/a + Real.exp (-(a/2))) ≤ ε
  linarith

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``uniform_allStrong_probability_vanishes
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "uniform_allStrong_probability_vanishes depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
