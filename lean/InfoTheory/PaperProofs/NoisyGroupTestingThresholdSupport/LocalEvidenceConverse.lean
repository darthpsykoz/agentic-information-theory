import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.LocalDeletionEvidence

/-! The local deletion evidence lower bound from the trimmed experiment. -/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private theorem rowDeletion_zero (θ p : ℝ) : rowDeletion θ p 0 = 0 := by
  unfold rowDeletion
  have himage :
      (fun s : ℝ => 0 * logMoment p s (Real.exp (-0)) / (θ + s*(1-θ))) ''
        Set.Icc (0 : ℝ) (1/2) = {(0 : ℝ)} := by
    ext y
    constructor
    · rintro ⟨s,_,rfl⟩
      simp
    · intro h
      exact ⟨0, ⟨le_rfl, by norm_num⟩, by simpa using (Set.mem_singleton_iff.mp h).symm⟩
  rw [himage, csSup_singleton]

private theorem deletionTiltMaximum_nonneg' {θ p q : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hq : q ∈ Icc (0 : ℝ) 1) :
    0 ≤ deletionTiltMaximum θ p q := by
  have h := deletionTiltBudget_bounds hθ.1 hθ.2 hp (fun _ : Fin 1 => ⟨q,hq⟩)
    (s := 0) ⟨le_rfl, by norm_num⟩
  have hzero : logMoment p 0 q = 0 := by
    have hg : tiltGain p 0 = 0 := by simp [tiltGain]
    simp [logMoment, hg]
  simp [hzero] at h
  exact nonneg_of_mul_nonneg_right h hθ.1

set_option maxHeartbeats 800000 in
/-- Proposition 3. Every sequence of trimmed experiments having a fixed
positive success lower bound must satisfy the manuscript's local row-sum
bound. The constants give exactly its asymptotic row and hub budgets. -/
theorem modifiedDecoder_localDeletionEvidence_lower {θ p : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    {C₀ C₁ γ ε : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁) (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ) (pool : Fin T → Finset (Fin n)) (H : Finset (Fin n))
      (decoder : Finset (Fin n) → (Finset (Fin n) × (Fin T → Bool)) → ℝ),
      let L := Real.log n
      let k := ⌊(n : ℝ)^θ⌋₊
      let D := ⌈L^4⌉₊
      (T : ℝ) ≤ C₀*k*L → (H.card : ℝ) ≤ C₁*n/L^2 →
      (∀ j, ((pool j).card : ℝ) ≤ 4*n*L/k) →
      (∀ j, pool j ⊆ Hᶜ) → (∀ i, (incidentRows pool i).card ≤ D) →
      (∀ S o, 0 ≤ decoder S o) → (∀ o, ∑ S ∈ supports k, decoder S o ≤ 1) →
      γ ≤ modifiedDecoderSuccess p H pool k decoder →
      (1-ε)*k*L ≤ ∑ j, rowDeletion θ p (normalizedPool n k (pool j).card) := by
  let δ := min (ε/3) (1/6)
  have hδ : δ ∈ Ioo (0 : ℝ) (1/3) :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hδε : 3*δ ≤ ε := by linarith [min_le_left (ε/3) (1/6 : ℝ)]
  let η := (min (1-θ) (δ*θ/2))/2
  have hη' : 0 < min (1-θ) (δ*θ/2) :=
    lt_min (sub_pos.mpr hθ.2) (by positivity [hδ.1, hθ.1])
  have hη : η ∈ Ioo (0 : ℝ) (min (1-θ) (δ*θ/2)) := ⟨by dsimp [η]; positivity, by dsimp [η]; linarith⟩
  let c := δ/(2*(1-δ))
  have hc : 0 < c := div_pos hδ.1 (by linarith [hδ.2])
  let ζ := δ/C₀
  have hζ : 0 < ζ := div_pos hδ.1 hC₀
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (C₁/c+1)
  have hpow := ((tendsto_rpow_atTop hθ.1).comp hN).eventually_ge_atTop 1
  have hweak := (weakDeletion_error_vanishes hθ hη.1).eventually_le_const (show 0 < γ/3 by positivity)
  have hstrong := uniform_allStrong_probability_vanishes hp hθ hδ hη hc (show 0 < γ/3 by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog, hpow, hweak, hstrong,
    uniformRowDeletion θ p hθ.1 hθ.2 hp.1 hp.2 ζ hζ] with
      n hn hlog hpow hweak hstrong happrox T pool H decoder L k D hT hHub hR hpool hD hdecoder hdsum hsucc
  change C₁/c+1 ≤ L at hlog
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk₀ : 0 < k := Nat.floor_pos.mpr hpow
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk₀
  have hkn : k ≤ n := by
    have h : (n : ℝ)^θ ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn₁ hθ.2.le
    exact Nat.floor_le_of_le h
  have hLC : 0 ≤ C₁/c := div_nonneg hC₁ hc.le
  have hL : 1 ≤ L := by linarith
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hH : (H.card : ℝ) ≤ c*n := by
    have hcL : C₁/c ≤ L^2 := by nlinarith
    have hcL' : C₁ ≤ c*L^2 := by nlinarith [(div_le_iff₀ hc).mp hcL]
    calc
      _ ≤ C₁*n/L^2 := hHub
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hLpos)).mpr (by
        calc
          _ ≤ (c*L^2)*(n : ℝ) := mul_le_mul_of_nonneg_right hcL' hn₀.le
          _ = _ := by ring)
  let ρ := (k : ℝ)/n*(1-1/L)
  have hρ : ρ ∈ Icc (0 : ℝ) 1 := by
    have ha : (k : ℝ)/n ≤ 1 := (div_le_one hn₀).mpr (by exact_mod_cast hkn)
    have hb : 1-1/L ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_one hLpos).mpr hL), sub_le_self _ (by positivity)⟩
    exact ⟨mul_nonneg (by positivity) hb.1, by
      simpa only [one_mul] using (mul_le_mul ha hb.2 hb.1 zero_le_one)⟩
  let w (j : Fin T) := deletionTiltMaximum θ p ((1-ρ)^((pool j).card-1))
  let v (i : Fin n) := ∑ j ∈ incidentRows pool i, w j
  have hv (i : Fin n) : 0 ≤ v i := by
    apply Finset.sum_nonneg
    intro j _
    refine deletionTiltMaximum_nonneg' hθ hp ⟨pow_nonneg (sub_nonneg.mpr hρ.2) _, ?_⟩
    exact pow_le_one₀ (sub_nonneg.mpr hρ.2) (sub_le_self _ hρ.1)
  let x (j : Fin T) := normalizedPool n k (pool j).card
  have hx (j : Fin T) : x j*w j ≤ rowDeletion θ p (x j)+ζ := by
    by_cases h : (pool j).card = 0
    · simp [x, normalizedPool, h, rowDeletion_zero, hζ.le]
    · have hb := happrox (pool j).card (Nat.pos_of_ne_zero h)
      change |x j * deletionTiltMaximum θ p ((1-(1-1/L)*((k : ℝ)/n))^((pool j).card-1)) -
        rowDeletion θ p (x j)| < ζ at hb
      rw [mul_comm (1-1/L)] at hb
      simpa only [add_comm ζ] using (sub_lt_iff_lt_add.mp (abs_lt.mp hb).2).le
  by_contra hnot
  have hrow : (∑ j, rowDeletion θ p (x j)) ≤ (1-3*δ)*k*L := by
    have hfirst : (∑ j, rowDeletion θ p (x j)) ≤ (1-ε)*k*L := (lt_of_not_ge hnot).le
    exact hfirst.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) hkpos.le) hLpos.le)
  have hrows : (∑ j, x j*w j) ≤ (1-2*δ)*k*L := by
    have ha : (T : ℝ)*ζ ≤ δ*k*L := by
      have h := mul_le_mul_of_nonneg_right hT hζ.le
      have he : C₀*(k : ℝ)*L*ζ = δ*k*L := by dsimp [ζ]; field_simp
      rwa [he] at h
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hx j)
    rw [Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith [hrow, ha]
  have hid : ((k : ℝ)/n)*(∑ i ∈ Hᶜ, v i) = ∑ j, x j*w j := by
    rw [show (∑ i ∈ Hᶜ, v i) = _ from cavityCost_sum pool H hpool w, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [x, normalizedPool]
    ring
  have hvsum : (∑ i ∈ Hᶜ, v i) ≤ (1-2*δ)*n*L := by
    apply le_of_mul_le_mul_left _ (div_pos hkpos hn₀)
    rw [hid]
    convert hrows using 1
    field_simp
  let J := Hᶜ.filter (fun i => v i ≤ (1-δ)*L)
  have hJ : J ⊆ Hᶜ := Finset.filter_subset _ _
  have hJcard : c*n ≤ (J.card : ℝ) := cavityCost_select H v hδ hLpos hv hvsum hH
  have hJcost (i : Fin n) (hi : i ∈ J) : v i ≤ (1-δ)*L := (Finset.mem_filter.mp hi).2
  have hs := hstrong T pool H J hJ hJcard hR hD hJcost
  have hDresult := modifiedDecoderSuccess_le_weak_add_strong hk₀ hkn pool H hp
    ((1-θ-η)*L) decoder hdecoder hdsum
  change Real.exp ((1-θ-η)*L)*(n.choose (k-1) : ℝ)/(n.choose k : ℝ) ≤ γ/3 at hweak
  linarith [hDresult.trans (add_le_add hweak hs)]

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``modifiedDecoder_localDeletionEvidence_lower
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "modifiedDecoder_localDeletionEvidence_lower depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
