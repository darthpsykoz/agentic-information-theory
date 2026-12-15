import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TrimmingGeometry

/-! The simulated original channel and the randomized decoder after trimming. -/

open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private noncomputable def simulateTrimmedRow {n : ℕ} {Test : Type*}
    (p cap : ℝ) (pool : Test → Finset (Fin n)) (h : Finset (Fin n)) (j : Test)
    (y z : Bool) : ℝ :=
  if cap < (pool j).card ∨ ((pool j) ∩ h).Nonempty then
    if z then 1-p else p
  else if z = y then 1 else 0

/-- The independent row simulator used by the modified decoder. -/
noncomputable def trimSimulatorMass {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p cap : ℝ) (pool : Test → Finset (Fin n)) (o : Finset (Fin n) × (Test → Bool))
    (z : Test → Bool) : ℝ :=
  ∏ j, simulateTrimmedRow p cap pool o.1 j (o.2 j) (z j)

private theorem trimSimulatorMass_nonneg {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (cap : ℝ) (pool : Test → Finset (Fin n))
    (o : Finset (Fin n) × (Test → Bool)) (z : Test → Bool) :
    0 ≤ trimSimulatorMass p cap pool o z := by
  apply Finset.prod_nonneg
  intro j _
  unfold simulateTrimmedRow
  split_ifs <;> linarith [hp.1, hp.2]

theorem trimSimulatorMass_sum {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p cap : ℝ) (pool : Test → Finset (Fin n)) (o : Finset (Fin n) × (Test → Bool)) :
    ∑ z, trimSimulatorMass p cap pool o z = 1 := by
  unfold trimSimulatorMass
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  apply Finset.prod_eq_one
  intro j _
  rw [Fintype.sum_bool]
  by_cases h : cap < (pool j).card ∨ ((pool j) ∩ o.1).Nonempty
  · simp [simulateTrimmedRow, h]
  · cases hy : o.2 j <;> simp [simulateTrimmedRow, h, hy]

private theorem noisyRowMass_sum_bits {n : ℕ} (p : ℝ) (R S : Finset (Fin n)) :
    ∑ y, noisyRowMass p R S y = 1 := by
  rw [Fintype.sum_bool]
  cases h : decide (R ∩ S).Nonempty <;> simp [noisyRowMass, h]

private theorem trimming_row_simulated {n : ℕ} {Test : Type*}
    (p cap : ℝ) (pool : Test → Finset (Fin n)) (H S : Finset (Fin n)) (j : Test)
    (hbig : cap < (pool j).card → (pool j ∩ S).Nonempty) (z : Bool) :
    let Q := eraseTrimmingHubs (trimLargeRows pool cap) H
    (∑ y, noisyRowMass p (Q j) S y * simulateTrimmedRow p cap pool (S ∩ H) j y z) =
      noisyRowMass p (pool j) S z := by
  classical
  intro Q
  by_cases hr : cap < (pool j).card ∨ ((pool j) ∩ (S ∩ H)).Nonempty
  · have htrue : (pool j ∩ S).Nonempty := by
      rcases hr with h | ⟨i,hi⟩
      · exact hbig h
      · exact ⟨i, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
          (Finset.mem_inter.mp (Finset.mem_inter.mp hi).2).1⟩⟩
    simp only [simulateTrimmedRow, if_pos hr, ← Finset.sum_mul, noisyRowMass_sum_bits, one_mul]
    cases z <;> simp [noisyRowMass, htrue]
  · have hnBig : ¬ cap < (pool j).card := fun h => hr (Or.inl h)
    have hHub : ¬ (pool j ∩ (S ∩ H)).Nonempty := fun h => hr (Or.inr h)
    have hQS : Q j ∩ S = pool j ∩ S := by
      ext i
      simp only [Q, eraseTrimmingHubs, trimLargeRows, if_neg hnBig, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, fun hh =>
        hHub ⟨i, Finset.mem_inter.mpr ⟨h.1, Finset.mem_inter.mpr ⟨h.2,hh⟩⟩⟩⟩,h.2⟩⟩
    rw [Fintype.sum_bool]
    cases z <;> simp [simulateTrimmedRow, hr, noisyRowMass, hQS]

/-- On a support hitting all large rows, the simulator exactly reproduces
the original product channel at every received word. -/
theorem trimSimulator_pushforward {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p cap : ℝ) (pool : Test → Finset (Fin n)) (H S : Finset (Fin n))
    (hbig : ∀ j, cap < (pool j).card → (pool j ∩ S).Nonempty) (z : Test → Bool) :
    let Q := eraseTrimmingHubs (trimLargeRows pool cap) H
    (∑ o, modifiedObservationMass p H Q S o * trimSimulatorMass p cap pool o z) =
      ∏ j, noisyRowMass p (pool j) S (z j) := by
  classical
  intro Q
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (S ∩ H) (Finset.mem_univ _)]
  · simp only [modifiedObservationMass, Prod.fst, Prod.snd, ite_true, trimSimulatorMass,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset
      (g := fun j y => noisyRowMass p (Q j) S y * simulateTrimmedRow p cap pool (S ∩ H) j y (z j))]
    exact Finset.prod_congr rfl fun j _ => trimming_row_simulated p cap pool H S j (hbig j) (z j)
  · intro h _ hh
    simp [modifiedObservationMass, hh]

/-- Compose the original decoder with the randomized trimming simulator. -/
noncomputable def trimDecoder {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p cap : ℝ) (pool : Test → Finset (Fin n))
    (decoder : Finset (Fin n) → (Test → Bool) → ℝ)
    (S : Finset (Fin n)) (o : Finset (Fin n) × (Test → Bool)) : ℝ :=
  ∑ z, trimSimulatorMass p cap pool o z * decoder S z

theorem trimDecoder_kernel {n k : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test] {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (cap : ℝ) (pool : Test → Finset (Fin n))
    (decoder : Finset (Fin n) → (Test → Bool) → ℝ) (hd : ∀ S y, 0 ≤ decoder S y)
    (hpD : ∀ y, ∑ S ∈ supports k, decoder S y ≤ 1) :
    (∀ S o, 0 ≤ trimDecoder p cap pool decoder S o) ∧
      ∀ o, ∑ S ∈ supports k, trimDecoder p cap pool decoder S o ≤ 1 := by
  constructor
  · intro S o
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (trimSimulatorMass_nonneg hp cap pool o y) (hd S y))
  · intro o
    unfold trimDecoder
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ y, trimSimulatorMass p cap pool o y * 1 := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hpD y) (trimSimulatorMass_nonneg hp cap pool o y)
      _ = 1 := by simp [trimSimulatorMass_sum]

/-- Per-support success under the original experiment. -/
noncomputable def originalSuccessAt {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p : ℝ) (pool : Test → Finset (Fin n))
    (decoder : Finset (Fin n) → (Test → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ z, (∏ j, noisyRowMass p (pool j) S (z j)) * decoder S z

/-- Success probability under the original uniform support experiment. -/
noncomputable def originalDecoderSuccess {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p : ℝ) (pool : Test → Finset (Fin n)) (k : ℕ)
    (decoder : Finset (Fin n) → (Test → Bool) → ℝ) : ℝ :=
  (∑ S ∈ supports k, originalSuccessAt p pool decoder S)/(n.choose k : ℝ)

private theorem trimDecoder_success_at_good {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p cap : ℝ) (pool : Test → Finset (Fin n)) (H S : Finset (Fin n))
    (decoder : Finset (Fin n) → (Test → Bool) → ℝ)
    (hbig : ∀ j, cap < (pool j).card → (pool j ∩ S).Nonempty) :
    let Q := eraseTrimmingHubs (trimLargeRows pool cap) H
    (∑ o, modifiedObservationMass p H Q S o * trimDecoder p cap pool decoder S o) =
      originalSuccessAt p pool decoder S := by
  intro Q
  simp only [trimDecoder, Finset.mul_sum, originalSuccessAt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have he := trimSimulator_pushforward p cap pool H S hbig z
  change (∑ o, modifiedObservationMass p H Q S o * trimSimulatorMass p cap pool o z) = _ at he
  simp only [← mul_assoc, ← Finset.sum_mul, he]

/-- Trimming preserves normalization of an actual Markov-kernel decoder. -/
theorem trimDecoder_normalized {n k : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p cap : ℝ) (pool : Test → Finset (Fin n))
    (decoder : Finset (Fin n) → (Test → Bool) → ℝ)
    (hd : ∀ y, ∑ S ∈ supports k, decoder S y = 1) (o : Finset (Fin n) × (Test → Bool)) :
    (∑ S ∈ supports k, trimDecoder p cap pool decoder S o) = 1 := by
  unfold trimDecoder
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hd, mul_one, trimSimulatorMass_sum]

private theorem originalSuccessAt_le_one {n k : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (pool : Test → Finset (Fin n))
    (decoder : Finset (Fin n) → (Test → Bool) → ℝ)
    (hd : ∀ S y, 0 ≤ decoder S y) (hnorm : ∀ y, ∑ S ∈ supports k, decoder S y ≤ 1)
    (S : Finset (Fin n)) (hS : S ∈ supports k) :
    originalSuccessAt p pool decoder S ≤ 1 := by
  unfold originalSuccessAt
  have h (z : Test → Bool) : decoder S z ≤ 1 :=
    (Finset.single_le_sum (f := fun S => decoder S z) (fun _ _ => hd _ _) hS).trans (hnorm z)
  calc
    _ ≤ ∑ z : Test → Bool, ∏ j, noisyRowMass p (pool j) S (z j) := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_of_le_one_right _ (h z)
      exact Finset.prod_nonneg fun j _ => by unfold noisyRowMass; split <;> linarith [hp.1,hp.2]
    _ = _ := by
      rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
      simp_rw [noisyRowMass_sum_bits, Finset.prod_const_one]

/-- The success lost by the actual randomized simulator is at most the
uniform probability that some trimmed row was originally empty. -/
theorem trimDecoder_success_loss {n k : ℕ} (hn : 0 < n) (hk₀ : 0 < k) (hk : k ≤ n)
    {Test : Type*} [Fintype Test] [DecidableEq Test]
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (pool : Test → Finset (Fin n)) (H : Finset (Fin n))
    (decoder : Finset (Fin n) → (Test → Bool) → ℝ)
    (hd : ∀ S y, 0 ≤ decoder S y) (hnorm : ∀ y, ∑ S ∈ supports k, decoder S y ≤ 1) :
    let cap := (4 : ℝ)*n*Real.log n/k
    let Q := eraseTrimmingHubs (trimLargeRows pool cap) H
    originalDecoderSuccess p pool k decoder - (Fintype.card Test : ℝ)/(n : ℝ)^4 ≤
      modifiedDecoderSuccess p H Q k (trimDecoder p cap pool decoder) := by
  classical
  intro cap Q
  let R := Finset.univ.filter (fun j => cap < (pool j).card)
  let E : Set (Finset (Fin n)) := {S | ∃ j ∈ R, Disjoint S (pool j)}
  let g (S : Finset (Fin n)) := ∑ o, modifiedObservationMass p H Q S o *
    trimDecoder p cap pool decoder S o
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le.trans (by norm_num)⟩
  have hnon : ∀ S o, 0 ≤ trimDecoder p cap pool decoder S o :=
    (trimDecoder_kernel hp' cap pool decoder hd hnorm).1
  have hs (S : Finset (Fin n)) (hS : S ∈ supports k) :
      originalSuccessAt p pool decoder S ≤ g S + (if S ∈ E then 1 else 0) := by
    by_cases h : S ∈ E
    · have hg : 0 ≤ g S := by
        apply Finset.sum_nonneg
        intro o _
        apply mul_nonneg _ (hnon S o)
        rw [← modifiedObservationMass_eq_real_probability p hp'.1 hp'.2 H S Q o]
        exact measureReal_nonneg
      simpa [h] using (originalSuccessAt_le_one p hp' pool decoder hd hnorm S hS).trans (by linarith)
    · have hbig (j : Test) (hj : cap < (pool j).card) : (pool j ∩ S).Nonempty := by
        apply Finset.not_disjoint_iff_nonempty_inter.mp
        intro he
        exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩, he.symm⟩
      simpa [h, g, Q] using (trimDecoder_success_at_good p cap pool H S decoder hbig).ge
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib] at hsum
  have hE :
      (∑ S ∈ supports k, (if S ∈ E then (1 : ℝ) else 0))/(n.choose k : ℝ) =
        (completionSample Finset.univ k).real E := by
    rw [completionSample, measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_filter]
    simp [supports]
    apply congrArg (fun s : Finset (Finset (Fin n)) => (s.card : ℝ)/(n.choose k : ℝ))
    ext S
    simp
  have hbound := trimmedBigRows_fail_bound hn hk₀ hk pool
  change (completionSample Finset.univ k).real E ≤ (Fintype.card Test : ℝ)/(n : ℝ)^4 at hbound
  have hfinal := div_le_div_of_nonneg_right hsum (show 0 ≤ (n.choose k : ℝ) by positivity)
  rw [add_div, hE] at hfinal
  change originalDecoderSuccess p pool k decoder ≤
    modifiedDecoderSuccess p H Q k (trimDecoder p cap pool decoder) +
      (completionSample Finset.univ k).real E at hfinal
  linarith

set_option maxHeartbeats 800000 in
/-- Lemma 1. The paper's exact trimming and hub revelation give the printed
row and column bounds and a randomized decoder losing only a vanishing
amount of success. -/
theorem trim_rows_reveal_hubs {θ p C γ ε : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ) (pool : Fin T → Finset (Fin n))
      (decoder : Finset (Fin n) → (Fin T → Bool) → ℝ),
      let L := Real.log n
      let k := ⌊(n : ℝ)^θ⌋₊
      let D := ⌈L^4⌉₊
      let cap := 4*(n : ℝ)*L/k
      let P := trimLargeRows pool cap
      let H := trimmingHubs P D
      let Q := eraseTrimmingHubs P H
      (T : ℝ) ≤ C*k*L →
      (∀ S y, 0 ≤ decoder S y) → (∀ y, ∑ S ∈ supports k, decoder S y = 1) →
      γ ≤ originalDecoderSuccess p pool k decoder →
      (H.card : ℝ) ≤ 4*C*n/L^2 ∧ (∀ j, ((Q j).card : ℝ) ≤ cap) ∧
      (∀ j, normalizedPool n k (Q j).card ∈ Icc (0 : ℝ) (4*L)) ∧ (∀ j, Q j ⊆ Hᶜ) ∧
      (∀ i, (incidentRows Q i).card ≤ D) ∧ (∀ i ∈ H, (incidentRows Q i).card = 0) ∧
      ∃ decoderMod : Finset (Fin n) → (Finset (Fin n) × (Fin T → Bool)) → ℝ,
        (∀ S o, 0 ≤ decoderMod S o) ∧ (∀ o, ∑ S ∈ supports k, decoderMod S o = 1) ∧
        γ-ε ≤ modifiedDecoderSuccess p H Q k decoderMod := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  have hpow := ((tendsto_rpow_atTop hθ.1).comp hN).eventually_ge_atTop 1
  have hbig := hN.eventually_ge_atTop (C/ε+1)
  filter_upwards [hlog, hpow, hbig, eventually_ge_atTop (1 : ℕ)] with
    n hlog hpow hbig hn T pool decoder L k D cap P H Q hT hd hnorm hγ
  change 1 ≤ L at hlog
  change 1 ≤ (n : ℝ)^θ at hpow
  have hnpos : 0 < n := by omega
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hk : 0 < k := Nat.floor_pos.mpr hpow
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkn : k ≤ n := by
    have h : (n : ℝ)^θ ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn₁ hθ.2.le
    exact Nat.floor_le_of_le h
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  obtain ⟨hQ, hQH, hD, hH0, hH⟩ := trimming_incidence_bounds (D := D) pool hcap
  have hD' : L^4 ≤ (D : ℝ) := Nat.le_ceil _
  have hHT : (H.card : ℝ)*L^4 ≤ 4*C*n*L^2 := by
    calc
      _ ≤ (H.card : ℝ)*D := mul_le_mul_of_nonneg_left hD' (by positivity)
      _ ≤ (T : ℝ)*cap := by simpa using hH
      _ ≤ C*k*L*cap := mul_le_mul_of_nonneg_right hT hcap
      _ = _ := by dsimp [cap]; field_simp
  have hHT' : (H.card : ℝ) ≤ 4*C*n/L^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hL)
    calc
      _ = (H.card : ℝ)*L^4 := by ring
      _ ≤ _ := hHT.trans_eq (by ring)
  have hX (j : Fin T) : normalizedPool n k (Q j).card ∈ Icc (0 : ℝ) (4*L) := by
    constructor
    · unfold normalizedPool; positivity
    · unfold normalizedPool
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hQ j) hk₀.le) hn₀.le).trans_eq ?_
      dsimp [cap]
      field_simp
  let decoderMod := trimDecoder p cap pool decoder
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le.trans (by norm_num)⟩
  have hdn : ∀ y, ∑ S ∈ supports k, decoder S y ≤ 1 := fun y => (hnorm y).le
  have hnon : ∀ S o, 0 ≤ decoderMod S o := (trimDecoder_kernel hp' cap pool decoder hd hdn).1
  have hnorm' (o) : (∑ S ∈ supports k, decoderMod S o) = 1 :=
    trimDecoder_normalized p cap pool decoder hnorm o
  have hLn : L ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn₀).trans (sub_le_self _ zero_le_one)
  have hTn : (T : ℝ) ≤ C*n^2 := by
    calc
      _ ≤ C*(k : ℝ)*L := hT
      _ ≤ C*(n : ℝ)*(n : ℝ) := mul_le_mul (mul_le_mul_of_nonneg_left hkn' hC) hLn
        hL.le (by positivity)
      _ = _ := by ring
  have hCn : C ≤ ε*(n : ℝ) := by
    change C/ε+1 ≤ (n : ℝ) at hbig
    have hc := (div_le_iff₀ hε).mp (show C/ε ≤ (n : ℝ) by linarith)
    linarith
  have hsmall : (T : ℝ)/(n : ℝ)^4 ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^4)).mpr
    calc
      _ ≤ C*(n : ℝ)^2 := hTn
      _ ≤ (ε*(n : ℝ))*(n : ℝ)^2 := mul_le_mul_of_nonneg_right hCn (by positivity)
      _ = ε*(n : ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn₁ (by norm_num)) hε.le
  have himp := trimDecoder_success_loss hnpos hk hkn hp pool H decoder hd hdn
  simp only [Fintype.card_fin] at himp
  change originalDecoderSuccess p pool k decoder-(T : ℝ)/(n : ℝ)^4 ≤
    modifiedDecoderSuccess p H Q k decoderMod at himp
  exact ⟨hHT',hQ,hX,hQH,hD,hH0,decoderMod,hnon,hnorm',by linarith⟩

open Lean in
run_cmd do
  for decl in #[``trimSimulatorMass, ``trimSimulatorMass_sum, ``trimSimulator_pushforward,
      ``trimDecoder, ``trimDecoder_kernel, ``originalSuccessAt, ``originalDecoderSuccess,
      ``trimDecoder_success_at_good, ``trimDecoder_normalized, ``trimDecoder_success_loss, ``trim_rows_reveal_hubs] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
