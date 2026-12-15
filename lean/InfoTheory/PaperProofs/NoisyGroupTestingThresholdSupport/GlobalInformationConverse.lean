import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationUniformEstimates

/-! The global information-spectrum constraint for the trimmed design. -/

open Set MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private theorem revealedInformation_nonneg {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    (H S : Finset (Fin n)) : 0 ≤ revealedInformation (k := k) H S := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hk₀.trans hk
  have hq : (k : ℝ)/n ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hk₀) hn, (div_lt_one hn).mpr (by exact_mod_cast hk)⟩
  apply Finset.sum_nonneg
  intro i _
  unfold revealedBitInformation
  split_ifs
  · exact neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2.le)
  · exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hq.2.le) (sub_le_self _ hq.1.le))

/-- The finite Verdú–Han inequality with Markov for revelation and
Chebyshev for the full test term. -/
theorem modifiedSuccess_le_informationDeviation {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {Test : Type*} [Fintype Test] [DecidableEq Test] (pool : Test → Finset (Fin n)) (H : Finset (Fin n))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (decoder : Finset (Fin n) → (Finset (Fin n) × (Test → Bool)) → ℝ)
    (hD : ∀ S o, 0 ≤ decoder S o) (hDsum : ∀ o, ∑ S ∈ supports k, decoder S o ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let P := supportTestLaw k p hp pool
    let F := fun z => testInformation k p pool z.1 z.2
    let m := ∑ j, (binaryEntropy (testReferenceZero k p (pool j))-binaryEntropy p)
    modifiedDecoderSuccess p H pool k decoder ≤
      Real.exp (m+a+b)/(n.choose k : ℝ) +
        ((H.card : ℝ)*binaryEntropy ((k : ℝ)/n)/a + variance F P/b^2) := by
  intro P F m
  letI : IsProbabilityMeasure P := supportTestLaw_probability hk.le hp pool
  let R := fun (z : Finset (Fin n) × (Test → Bool)) => revealedInformation (k := k) H z.1
  have hr : (∫ z, R z ∂P) = (H.card : ℝ)*binaryEntropy ((k : ℝ)/n) := by
    rw [supportTestLaw_integral hk.le hp]
    simp only [R, integral_const, probReal_univ, one_smul]
    exact revealedInformation_integral hk.le H
  have hm : (∫ z, F z ∂P) = m := testInformation_mean hk.le hp pool
  let badR : Set _ := {z | a ≤ R z}
  let badF : Set _ := {z | b ≤ |F z-m|}
  have hR : P.real badR ≤ (H.card : ℝ)*binaryEntropy ((k : ℝ)/n)/a := by
    have hnon : 0 ≤ᵐ[P] R := Filter.Eventually.of_forall fun z => revealedInformation_nonneg hk₀ hk H z.1
    have h := mul_meas_ge_le_integral_of_nonneg hnon Integrable.of_finite a
    change a*P.real badR ≤ ∫ z, R z ∂P at h
    rw [hr] at h
    exact (le_div_iff₀ ha).mpr (by linarith)
  have hF : P.real badF ≤ variance F P/b^2 := by
    have h := completion_chebyshev (completion_memLp_two (P := P) F) hb
    rw [hm] at h
    exact h
  have hsub : {z | m+a+b < R z+F z} ⊆ badR ∪ badF := by
    intro z hz
    by_contra hh
    have hR' : R z < a := lt_of_not_ge (fun h => hh (Or.inl h))
    have hF' : |F z-m| < b := lt_of_not_ge (fun h => hh (Or.inr h))
    change m+a+b < R z+F z at hz
    linarith [le_abs_self (F z-m)]
  have htail : P.real {z | m+a+b < R z+F z} ≤
      (H.card : ℝ)*binaryEntropy ((k : ℝ)/n)/a + variance F P/b^2 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le badR badF).trans (add_le_add hR hF))
  exact (modifiedSuccess_le_informationTail hk₀ hk hp pool H decoder hD hDsum _).trans
    (add_le_add le_rfl htail)

set_option maxHeartbeats 1200000 in
/-- Proposition 2. Positive modified-decoder success requires the global
information-spectrum row-sum bound uniformly over the trimmed designs. -/
theorem modifiedDecoder_globalInformation_lower {θ p : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    {C₀ C₁ γ ε : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁) (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ) (pool : Fin T → Finset (Fin n)) (H : Finset (Fin n))
      (decoder : Finset (Fin n) → (Finset (Fin n) × (Fin T → Bool)) → ℝ),
      let L := Real.log n
      let k := ⌊(n : ℝ)^θ⌋₊
      let D := ⌈L^4⌉₊
      (T : ℝ) ≤ C₀*k*L → (H.card : ℝ) ≤ C₁*n/L^2 →
      (∀ j, ((pool j).card : ℝ) ≤ 4*n*L/k) →
      (∀ i, (incidentRows pool i).card ≤ D) →
      (∀ S o, 0 ≤ decoder S o) → (∀ o, ∑ S ∈ supports k, decoder S o ≤ 1) →
      γ ≤ modifiedDecoderSuccess p H pool k decoder →
      (1-θ-ε)*k*L ≤ ∑ j, rowInformation p (normalizedPool n k (pool j).card) := by
  let σ := ε/6
  let ell := logLikelihoodStep p
  let cV := 2*(64+C₀)*ell^2/σ^2
  let cR := 2*C₁/σ
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hcV : 0 ≤ cV := by dsimp [cV]; positivity
  have hcR : 0 ≤ cR := by dsimp [cR]; positivity
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (cR/(γ/4)+1)
  have hpow := ((tendsto_rpow_atTop hθ.1).comp hN).eventually_ge_atTop (max 2 (16/(ε*γ)))
  have hVratio : Tendsto (fun n : ℕ => cV*((Real.log n)^6/(n : ℝ)^θ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) hθ.1).tendsto_div_nhds_zero
    rw [show (6 : ℝ) = (6 : ℕ) by norm_num] at h
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using (h.comp hN).const_mul cV
  filter_upwards [uniformTestInformation_mean hθ hp (show 0 < σ/C₀ by positivity),
    hlog,hpow,hVratio.eventually_le_const (show 0 < γ/4 by positivity),eventually_ge_atTop (2 : ℕ)] with
    n happ hLbig hpb hvs hn T pool H decoder L k D hT hHub hrow hD hdec hnorm hsucc
  change cR/(γ/4)+1 ≤ L at hLbig
  change max 2 (16/(ε*γ)) ≤ (n : ℝ)^θ at hpb
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn₁
  have hL : 1 ≤ L := by linarith [div_nonneg hcR (show 0 ≤ γ/4 by positivity)]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hk' : (n : ℝ)^θ/2 ≤ k := by
    have hfloor := Nat.lt_floor_add_one ((n : ℝ)^θ)
    change (n : ℝ)^θ < (k : ℝ)+1 at hfloor
    linarith only [hfloor,(le_max_left (2 : ℝ) (16/(ε*γ))).trans hpb]
  have hkpos : (0 : ℝ) < k := (by positivity : 0 < (n : ℝ)^θ/2).trans_le hk'
  have hk₀ : 0 < k := by exact_mod_cast hkpos
  have hk : k < n := by
    have h : (n : ℝ)^θ < (n : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hn₁ hθ.2
    exact_mod_cast (show (k : ℝ) < n from (Nat.floor_le (by positivity)).trans_lt h)
  let A := ∑ j, rowInformation p (normalizedPool n k (pool j).card)
  let m := ∑ j, (binaryEntropy (testReferenceZero k p (pool j))-binaryEntropy p)
  let d := σ*(k : ℝ)*L
  have hd : 0 < d := by dsimp [d]; positivity
  have hmean : m ≤ A+d := by
    have he (j : Fin T) : binaryEntropy (testReferenceZero k p (pool j))-binaryEntropy p ≤
        rowInformation p (normalizedPool n k (pool j).card)+σ/C₀ :=
      by linarith [(abs_lt.mp (happ (pool j) (hrow j))).2]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    have htd : (T : ℝ)*(σ/C₀) ≤ d := by
      have h := mul_le_mul_of_nonneg_right hT (div_nonneg hσ.le hC₀.le)
      convert h using 1
      dsimp [d]
      field_simp
    exact hh.trans (add_le_add le_rfl htd)
  have hReveal : (H.card : ℝ)*binaryEntropy ((k : ℝ)/n)/d ≤ γ/4 := by
    have hEntropy := revealedEntropy_le hk₀ hk hL
    calc
      _ ≤ ((C₁*n/L^2) * (2*((k : ℝ)/n)*L))/d :=
        div_le_div_of_nonneg_right (mul_le_mul hHub hEntropy (by
          have hq : (k : ℝ)/n ∈ Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hn₀).mpr (by exact_mod_cast hk.le)⟩
          have h1 := Real.log_nonpos hq.1 hq.2
          have h2 := Real.log_nonpos (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1)
          unfold binaryEntropy
          exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq.2) h2)
            (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hq.1) h1)))
          (by positivity)) hd.le
      _ = cR/L^2 := by dsimp [d,cR]; field_simp
      _ ≤ _ := by
        apply (div_le_iff₀ (sq_pos_of_pos hL₀)).mpr
        have h := (div_le_iff₀ (show 0 < γ/4 by positivity)).mp
          (show cR/(γ/4) ≤ L^2 by nlinarith)
        linarith
  let F := fun z : Finset (Fin n) × (Fin T → Bool) => testInformation k p pool z.1 z.2
  let P := supportTestLaw k p hp pool
  have hVar : variance F P/d^2 ≤ γ/4 := by
    have hb := testInformation_variance_le hk.le hp pool D hD
    have hD₁ : (D : ℝ) ≤ 2*L^4 := by
      have h := (Nat.ceil_lt_add_one (a := L^4) (by positivity)).le
      change (D : ℝ) ≤ _ at h
      linarith [one_le_pow₀ (n := 4) hL]
    have hL8 : L ≤ L^8 := by simpa only [pow_one] using pow_le_pow_right₀ hL (by norm_num : 1 ≤ 8)
    have hTh : (T : ℝ) ≤ C₀*k*L^8 := hT.trans
      (mul_le_mul_of_nonneg_left hL8 (by positivity))
    have hDs : (D : ℝ)^2 ≤ 4*L^8 := by
      have he := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ)) hD₁ 2
      nlinarith only [he]
    have hV : variance F P ≤ (64+C₀)*ell^2*k*L^8 := by
      have h₁ := mul_le_mul_of_nonneg_left hDs (by positivity : 0 ≤ 16*ell^2*(k : ℝ))
      have h₂ := mul_le_mul_of_nonneg_right hTh (sq_nonneg ell)
      simp only [Fintype.card_fin] at hb
      change variance F P ≤ 16*ell^2*(k : ℝ)*(D : ℝ)^2+(T : ℝ)*ell^2 at hb
      nlinarith only [hb,h₁,h₂]
    calc
      _ ≤ ((64+C₀)*ell^2*(k : ℝ)*L^8)/d^2 := div_le_div_of_nonneg_right hV (sq_nonneg _)
      _ = ((64+C₀)*ell^2/σ^2)*(L^6/k) := by dsimp [d]; field_simp
      _ ≤ ((64+C₀)*ell^2/σ^2)*(L^6/((n : ℝ)^θ/2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hk') (by positivity)
      _ = cV*(L^6/(n : ℝ)^θ) := by dsimp [cV]; ring
      _ ≤ _ := hvs
  by_contra hnot
  have hA : A ≤ (1-θ-ε)*(k : ℝ)*L := (lt_of_not_ge hnot).le
  have hu : m+d+d ≤ (1-θ)*(k : ℝ)*L-(ε/2)*(k : ℝ)*L := by
    dsimp only [d,σ] at hmean ⊢
    linarith only [hA,hmean]
  have hs := logSupportCount_lower hθ (show 1 ≤ n by omega)
  change (1-θ)*(k : ℝ)*L ≤ Real.log (n.choose k : ℝ) at hs
  have hnchoose : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hb : (16/(ε*γ)) ≤ (n : ℝ)^θ := (le_max_right (2 : ℝ) _).trans hpb
  have hexp : Real.exp (m+d+d)/(n.choose k : ℝ) ≤ γ/4 := by
    let r := (ε/2)*(k : ℝ)*L
    have hr : 0 < r := by dsimp [r]; positivity
    have hlow : 4/γ ≤ r := by
      have hN₀ := (div_le_iff₀ (mul_pos hε hγ)).mp hb
      have hN₁ := mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ ε*γ)
      have hkL := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (ε/2)*(k : ℝ))
      apply (div_le_iff₀ hγ).mpr
      dsimp [r]
      nlinarith only [hN₀,hN₁,mul_le_mul_of_nonneg_right hkL hγ.le]
    calc
      _ = Real.exp (m+d+d-Real.log (n.choose k : ℝ)) := by
        rw [Real.exp_sub, Real.exp_log hnchoose]
      _ ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by dsimp [r]; linarith only [hu,hs])
      _ ≤ r⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hr (by linarith [Real.add_one_le_exp r])
      _ ≤ (4/γ)⁻¹ := inv_anti₀ (by positivity) hlow
      _ = _ := by rw [inv_div]
  have hbound := modifiedSuccess_le_informationDeviation hk₀ hk pool H hp decoder hdec hnorm hd hd
  change modifiedDecoderSuccess p H pool k decoder ≤ Real.exp (m+d+d)/(n.choose k : ℝ) +
    ((H.card : ℝ)*binaryEntropy ((k : ℝ)/n)/d+variance F P/d^2) at hbound
  linarith only [hbound,hsucc,hexp,hReveal,hVar,hγ]

open Lean in
run_cmd do
  for decl in #[``modifiedSuccess_le_informationDeviation, ``modifiedDecoder_globalInformation_lower] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
