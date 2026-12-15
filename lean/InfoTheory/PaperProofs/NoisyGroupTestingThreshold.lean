import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexDuality
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltOptimizer
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.RowDeletion
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ConvexMinorant
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ReadBoundVariance
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.DeletionIndependence
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltedSurvival
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.UniformCompletion
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ExchangeableCompletion
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.WeakEvidenceMean
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.WeakEvidenceConcentration
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.VanishingStrongScores
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.LocalEvidenceConverse
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TrimmingSimulator
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.OptimizedDeletionDerivatives
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationRowMean
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ReferenceInformationDensity
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.GlobalInformationConverse
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SupportCountRate
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.DummyPadding
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.PaddingSparsity
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRecovery
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.PhaseRegimes
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.PhaseBoundaries
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.NoiselessPhase
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ChenScarlettRecovery
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-! The finite aggregation step in the noisy group-testing converse. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

open MeasureTheory Filter
open scoped Topology

noncomputable def threshold (θ p : ℝ) : ℝ :=
  sSup ((fun x => min (rowInformation p x / (1 - θ)) (rowDeletion θ p x)) ''
    Set.Icc (Real.log 2) 1)

private theorem clip_mem (x : ℝ) : clip x ∈ Set.Icc (Real.log 2) 1 := by
  have h : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

/-- Finite Jensen aggregation from the proof of Theorem 1(1), using the exact
single-letter functions. Its analytic hypotheses are the clipping and concavity
assertions of Proposition 4 and boundedness of the threshold objective. -/
theorem aggregateConverse {ι : Type*} (rows : Finset ι) (hrows : rows.Nonempty)
    (x : ι → ℝ) (hx : ∀ j ∈ rows, 0 ≤ x j)
    (θ p : ℝ) (hθ : θ < 1)
    (hclipI : ∀ y, 0 ≤ y → rowInformation p y ≤ rowInformation p (clip y))
    (hclipF : ∀ y, 0 ≤ y → rowDeletion θ p y ≤ rowDeletion θ p (clip y))
    (hconcI : ConcaveOn ℝ (Set.Icc (Real.log 2) 1) (rowInformation p))
    (hconcF : ConcaveOn ℝ (Set.Icc (Real.log 2) 1) (rowDeletion θ p))
    (hbounded : BddAbove ((fun y => min (rowInformation p y / (1 - θ))
      (rowDeletion θ p y)) '' Set.Icc (Real.log 2) 1)) :
    min ((∑ j ∈ rows, rowInformation p (x j)) / (1 - θ))
      (∑ j ∈ rows, rowDeletion θ p (x j)) ≤ (rows.card : ℝ) * threshold θ p := by
  have hT : 0 < (rows.card : ℝ) := Nat.cast_pos.mpr hrows.card_pos
  let w : ι → ℝ := fun _ => (rows.card : ℝ)⁻¹
  let y : ι → ℝ := fun j => clip (x j)
  let z : ℝ := ∑ j ∈ rows, w j • y j
  have hw₀ : ∀ j ∈ rows, 0 ≤ w j := fun _ _ => inv_nonneg.mpr hT.le
  have hw₁ : ∑ j ∈ rows, w j = 1 := by
    simp [w, nsmul_eq_mul, hT.ne']
  have hy : ∀ j ∈ rows, y j ∈ Set.Icc (Real.log 2) 1 := fun j _ => clip_mem (x j)
  have hz : z ∈ Set.Icc (Real.log 2) 1 := (convex_Icc _ _).sum_mem hw₀ hw₁ hy
  have hmean (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Icc (Real.log 2) 1) f) :
      (∑ j ∈ rows, f (y j)) ≤ (rows.card : ℝ) * f z := by
    have h := hf.le_map_sum hw₀ hw₁ hy
    change (∑ j ∈ rows, (rows.card : ℝ)⁻¹ * f (y j)) ≤ f z at h
    rw [← Finset.mul_sum, ← div_eq_inv_mul, div_le_iff₀ hT] at h
    simpa [mul_comm] using h
  have hI : (∑ j ∈ rows, rowInformation p (x j)) / (1 - θ) ≤
      (rows.card : ℝ) * (rowInformation p z / (1 - θ)) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hθ.le)
    exact (Finset.sum_le_sum fun j hj => hclipI _ (hx j hj)).trans (hmean _ hconcI)
  have hF : (∑ j ∈ rows, rowDeletion θ p (x j)) ≤
      (rows.card : ℝ) * rowDeletion θ p z :=
    (Finset.sum_le_sum fun j hj => hclipF _ (hx j hj)).trans (hmean _ hconcF)
  have hmax : min (rowInformation p z / (1 - θ)) (rowDeletion θ p z) ≤ threshold θ p :=
    le_csSup hbounded ⟨z, hz, rfl⟩
  calc
    _ ≤ min ((rows.card : ℝ) * (rowInformation p z / (1 - θ)))
          ((rows.card : ℝ) * rowDeletion θ p z) := min_le_min hI hF
    _ = (rows.card : ℝ) * min (rowInformation p z / (1 - θ)) (rowDeletion θ p z) := by
          rw [mul_min_of_nonneg _ _ hT.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax hT.le

/-- Proposition 4. Both exact single-letter quantities improve under clipping
and are twice continuously differentiable and strictly concave on the whole
closed clipping interval, with negative second derivatives. -/
theorem rowObjectives_clipping_concavity {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) :
    let S := Set.Icc (Real.log 2) 1
    (∀ x, 0 ≤ x → rowInformation p x ≤ rowInformation p (clip x) ∧
      rowDeletion θ p x ≤ rowDeletion θ p (clip x)) ∧
    ContDiffOn ℝ 2 (rowInformation p) S ∧ ContDiffOn ℝ 2 (rowDeletion θ p) S ∧
    StrictConcaveOn ℝ S (rowInformation p) ∧ StrictConcaveOn ℝ S (rowDeletion θ p) ∧
    (∀ x ∈ S, deriv (deriv (rowInformation p)) x < 0 ∧ deriv (deriv (rowDeletion θ p)) x < 0) := by
  obtain ⟨hI, hIconc⟩ := rowInformation_concave hp
  obtain ⟨hF, hFneg, hFconc⟩ := rowDeletion_concave hθ hp
  exact ⟨fun x hx => ⟨rowInformation_le_clip hp hx, rowDeletion_le_clip hθ hp hx⟩,
    hI, hF, hIconc, hFconc, fun x hx => ⟨rowInformation_deriv2_neg hp hx, hFneg x hx⟩⟩

/-- Finite Jensen aggregation in Theorem 1 with all single-letter shape
and boundedness requirements discharged. -/
theorem aggregateConverse_verified {ι : Type*} (rows : Finset ι) (hrows : rows.Nonempty)
    (x : ι → ℝ) (hx : ∀ j ∈ rows, 0 ≤ x j) {θ p : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) :
    min ((∑ j ∈ rows, rowInformation p (x j)) / (1 - θ))
      (∑ j ∈ rows, rowDeletion θ p (x j)) ≤ (rows.card : ℝ)*threshold θ p := by
  obtain ⟨hclip,_,hF,hIconc,hFconc,_⟩ := rowObjectives_clipping_concavity hθ hp
  refine aggregateConverse rows hrows x hx θ p hθ.2 (fun y hy => (hclip y hy).1)
    (fun y hy => (hclip y hy).2) hIconc.concaveOn hFconc.concaveOn ?_
  obtain ⟨c,hc⟩ := isCompact_Icc.bddAbove_image hF.continuousOn
  refine ⟨c, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (min_le_right _ _).trans (hc ⟨y,hy,rfl⟩)

private theorem threshold_pos {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) : 0 < threshold θ p := by
  let x := Real.log 2
  have hx : 0 < x := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hxc : x ∈ Set.Icc (Real.log 2) 1 :=
    ⟨le_rfl, by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
  have hI : 0 < rowInformation p x := by
    have hbc (z : ℝ) : binaryEntropy z = Real.binEntropy z := by
      simp only [binaryEntropy,Real.binEntropy,Real.log_inv]
      ring
    have hInner : p+(1-2*p)*Real.exp (-x) = 1/2 := by
      dsimp [x]
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      ring
    unfold rowInformation
    rw [hInner,hbc,hbc]
    apply sub_pos.mpr
    exact Real.binEntropy_strictMonoOn ⟨hp.1.le, by simpa [one_div] using hp.2.le⟩
      (by norm_num) hp.2
  let q := Real.exp (-x)
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩
  have hg := tiltGain_half_pos hp
  have hg' := tiltGain_mem_Ico hp (show (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) (1/2) by norm_num)
  have hLog : 0 < logMoment p (1/2) q := by
    have hl : 0 < 1-q*tiltGain p (1/2) := sub_pos.mpr
      ((mul_le_of_le_one_left hg.le hq.2.le).trans_lt hg'.2)
    exact neg_pos.mpr (Real.log_neg hl (sub_lt_self (1 : ℝ) (mul_pos hq.1 hg)))
  have hMoment := deletionTiltBudget_bounds hθ.1 hθ.2 hp
    (fun _ : Fin 1 => ⟨q,⟨hq.1.le,hq.2.le⟩⟩) (s := 1/2) (by norm_num)
  simp only [Fin.sum_univ_one] at hMoment
  have hden : 0 < θ+(1/2)*(1-θ) := add_pos_of_pos_of_nonneg hθ.1
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hθ.2.le))
  have hM : 0 < deletionTiltMaximum θ p q :=
    (div_pos hLog hden).trans_le ((div_le_iff₀ hden).mpr (by rwa [mul_comm]))
  have hF : 0 < rowDeletion θ p x := by
    rw [rowDeletion_eq_mul_max hθ.1 hθ.2 hp.1 hp.2 hx.le]
    exact mul_pos hx hM
  have hbounded : BddAbove ((fun y => min (rowInformation p y/(1-θ)) (rowDeletion θ p y)) ''
      Set.Icc (Real.log 2) 1) := by
    obtain ⟨h,_,_⟩ := rowDeletion_concave hθ hp
    obtain ⟨c,hc⟩ := isCompact_Icc.bddAbove_image h.continuousOn
    refine ⟨c,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (min_le_right _ _).trans (hc ⟨y,hy,rfl⟩)
  exact (lt_min (div_pos hI (sub_pos.mpr hθ.2)) hF).trans_le
    (le_csSup hbounded ⟨x,hxc,rfl⟩)

set_option maxHeartbeats 1200000 in
/-- Theorem 1(1) for deterministic non-adaptive designs: exact recovery
probability tends uniformly to zero below the printed threshold. -/
theorem strongConverse_deterministic {θ p ε : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (T : ℕ) (pool : Fin T → Finset (Fin n))
      (decoder : Finset (Fin n) → (Fin T → Bool) → ℝ),
      let k := ⌊(n : ℝ)^θ⌋₊
      (T : ℝ) ≤ (1-ε)*k*Real.log n/threshold θ p →
      (∀ S y, 0 ≤ decoder S y) → (∀ y, ∑ S ∈ supports k, decoder S y = 1) →
      originalDecoderSuccess p pool k decoder ≤ γ := by
  let B := threshold θ p
  let C := 1/B
  let α := ε*(1-θ)/2
  let δ := ε/2
  have hB : 0 < B := threshold_pos hθ hp
  have hC : 0 < C := div_pos one_pos hB
  have hτ : 0 < 1-θ := sub_pos.mpr hθ.2
  have hα : 0 < α := by dsimp [α]; positivity [hε.1]
  have hδ : 0 < δ := by dsimp [δ]; positivity [hε.1]
  have hγ' : 0 < γ/2 := by positivity
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [trim_rows_reveal_hubs hθ hp hC.le (γ := γ) hγ',
    modifiedDecoder_localDeletionEvidence_lower hθ hp hC (show 0 ≤ 4*C by positivity) hγ' hδ,
    modifiedDecoder_globalInformation_lower hθ hp hC (show 0 ≤ 4*C by positivity) hγ' hα,
    hL,eventually_ge_atTop (1 : ℕ)] with
      n htrim hlocal hglobal hnL hn T pool decoder k hT hd hnorm
  let L := Real.log n
  change 1 ≤ L at hnL
  have hL₀ : 0 < L := zero_lt_one.trans_le hnL
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk₀ : 0 < k := Nat.floor_pos.mpr (Real.one_le_rpow hn₁ hθ.1.le)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk₀
  have hT' : (T : ℝ) ≤ C*k*L := by
    change (T : ℝ) ≤ (1-ε)*(k : ℝ)*L/B at hT
    calc
      _ ≤ (1-ε)*(k : ℝ)*L/B := hT
      _ ≤ (1 : ℝ)*(k : ℝ)*L/B := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hε.1]) hkpos.le) hL₀.le) hB.le
      _ = _ := by dsimp [C]; ring
  by_contra hnot
  have hStart : γ ≤ originalDecoderSuccess p pool k decoder := (lt_of_not_ge hnot).le
  let D := ⌈L^4⌉₊
  let cap := 4*(n : ℝ)*L/k
  let H := trimmingHubs (trimLargeRows pool cap) D
  let Q := eraseTrimmingHubs (trimLargeRows pool cap) H
  obtain ⟨hHub,hRow,_,hQH,hDeg,_,decoderMod,hmd,hmnorm,hsuccess⟩ :=
    htrim T pool decoder hT' hd hnorm hStart
  have hs : γ/2 ≤ modifiedDecoderSuccess p H Q k decoderMod := by
    change γ-γ/2 ≤ modifiedDecoderSuccess p H Q k decoderMod at hsuccess
    linarith only [hsuccess]
  have hi := hglobal T Q H decoderMod hT' hHub hRow hDeg hmd (fun _ => (hmnorm _).le) hs
  have hf := hlocal T Q H decoderMod hT' hHub hRow hQH hDeg hmd (fun _ => (hmnorm _).le) hs
  let z (j : Fin T) := normalizedPool n k (Q j).card
  have hT₀ : 0 < T := by
    by_contra hnT
    have hzero : T = 0 := by omega
    have hsum : ∑ j, rowDeletion θ p (z j) = 0 := by
      haveI : IsEmpty (Fin T) := by rw [hzero]; infer_instance
      exact Finset.sum_of_isEmpty _
    change (1-δ)*(k : ℝ)*L ≤ ∑ j, rowDeletion θ p (z j) at hf
    rw [hsum] at hf
    exact (not_le_of_gt (mul_pos (mul_pos (by dsimp [δ]; linarith [hε.2]) hkpos) hL₀)) hf
  have hmin : (1-δ)*(k : ℝ)*L ≤
      min ((∑ j, rowInformation p (z j))/(1-θ)) (∑ j, rowDeletion θ p (z j)) := by
    apply le_min _ hf
    apply (le_div_iff₀ hτ).mpr
    have he : (1-δ)*(k : ℝ)*L*(1-θ) = (1-θ-α)*(k : ℝ)*L := by dsimp [δ,α]; ring
    rw [he]
    exact hi
  have hAgg := aggregateConverse_verified (Finset.univ : Finset (Fin T))
    ⟨⟨0,hT₀⟩,Finset.mem_univ _⟩ z (fun _ _ => by dsimp [z, normalizedPool]; positivity) hθ hp
  simp only [Finset.card_univ, Fintype.card_fin] at hAgg
  have hHigh : (T : ℝ)*B ≤ (1-ε)*(k : ℝ)*L := (le_div_iff₀ hB).mp hT
  have hLow : (1-δ)*(k : ℝ)*L ≤ (1-ε)*(k : ℝ)*L := hmin.trans (hAgg.trans hHigh)
  have hg : 0 < (ε-δ)*(k : ℝ)*L := mul_pos (mul_pos (by dsimp [δ]; linarith [hε.1]) hkpos) hL₀
  nlinarith only [hLow,hg]

/-- The same uniform strong converse for randomized designs with a
design-dependent randomized decoder. -/
theorem strongConverse_randomized {θ p ε : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (T : ℕ)
      (μ : MeasureTheory.Measure (Fin T → Finset (Fin n))) [MeasureTheory.IsProbabilityMeasure μ]
      (decoder : (Fin T → Finset (Fin n)) → Finset (Fin n) → (Fin T → Bool) → ℝ),
      let k := ⌊(n : ℝ)^θ⌋₊
      (T : ℝ) ≤ (1-ε)*k*Real.log n/threshold θ p →
      (∀ pool S y, 0 ≤ decoder pool S y) → (∀ pool y, ∑ S ∈ supports k, decoder pool S y = 1) →
      (∫ pool, originalDecoderSuccess p pool k (decoder pool) ∂μ) ≤ γ := by
  filter_upwards [strongConverse_deterministic hθ hp hε hγ] with n hn T μ hμ decoder k hT hd hnorm
  calc
    _ ≤ ∫ _pool, γ ∂μ := MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite (fun pool => hn T pool (decoder pool) hT (hd pool) (hnorm pool))
    _ = _ := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- The single-letter optimum is attained. -/
theorem threshold_attained {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) :
    ∃ x ∈ Set.Icc (Real.log 2) 1,
      threshold θ p = min (rowInformation p x/(1-θ)) (rowDeletion θ p x) := by
  let f := fun x => min (rowInformation p x/(1-θ)) (rowDeletion θ p x)
  have hS : (Set.Icc (Real.log 2) 1).Nonempty :=
    ⟨Real.log 2, le_rfl, (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)⟩
  obtain ⟨_,hI,hF,_,_,_⟩ := rowObjectives_clipping_concavity hθ hp
  have hc : ContinuousOn f (Set.Icc (Real.log 2) 1) :=
    (hI.continuousOn.div_const (1-θ)).inf' hF.continuousOn
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn hS hc
  have hb : BddAbove (f '' Set.Icc (Real.log 2) 1) :=
    ⟨f x, by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
  exact ⟨x,hx, le_antisymm
    (csSup_le (hS.image f) (fun _ ⟨y,hy,hy'⟩ => hy' ▸ hmax hy))
    (le_csSup hb ⟨x,hx,rfl⟩)⟩

/-- Any fixed multiplier strictly above the reciprocal optimum meets both
SPEX inequalities at the same normalized pool size, with positive slack
in the multiplier. -/
theorem threshold_spex_parameters {θ p β : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (hβ : 1/threshold θ p < β) :
    ∃ x ∈ Set.Icc (Real.log 2) 1, ∃ β' ∈ Set.Ioo (1/threshold θ p) β,
      0 < β' ∧ 1-θ < β'*rowInformation p x ∧ spexLocalStrict θ p x β' := by
  obtain ⟨x,hx,he⟩ := threshold_attained hθ hp
  let B := threshold θ p
  have hB := threshold_pos hθ hp
  let β' := (1/B+β)/2
  have hβ' : β' ∈ Set.Ioo (1/B) β := ⟨by dsimp [β']; linarith, by dsimp [β']; linarith⟩
  have hb' : 0 < β' := (one_div_pos.mpr hB).trans hβ'.1
  have hmul : 1 < β'*B := (div_lt_iff₀ hB).mp hβ'.1
  have hI : B ≤ rowInformation p x/(1-θ) := he.trans_le (min_le_left _ _)
  have hF : B ≤ rowDeletion θ p x := he.trans_le (min_le_right _ _)
  have hτ := sub_pos.mpr hθ.2
  have hInf : 1-θ < β'*rowInformation p x := by
    have hg := mul_lt_mul_of_pos_right hmul hτ
    have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ hτ).mp hI) hb'.le
    linarith only [hg,hm]
  have hf : 0 < rowDeletion θ p x := hB.trans_le hF
  have hd : 1/rowDeletion θ p x < β' :=
    (div_lt_iff₀ hf).mpr (hmul.trans_le (mul_le_mul_of_nonneg_left hF hb'.le))
  have hx₀ : 0 < x := (Real.log_pos (by norm_num)).trans_le hx.1
  exact ⟨x,hx,β',hβ',hb',hInf,(spex_local_threshold_iff hθ.1 hθ.2 hp.1 hp.2 hx₀ hb').mpr hd⟩

/-- The printed rate constraint is uniformly below the strong-converse
budget for every fixed rate above the proposed capacity. -/
theorem rateBudget_strongConverseSlack {θ p R : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (hR : (1-θ)*threshold θ p/Real.log 2 < R) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      let k := ⌊(n : ℝ)^θ⌋₊
      Real.log (n.choose k : ℝ)/Real.log 2/R ≤ (1-ε)*k*Real.log n/threshold θ p := by
  let B := threshold θ p
  let b := (1-θ)/Real.log 2
  have hB : 0 < B := threshold_pos hθ hp
  have hb : 0 < b := div_pos (sub_pos.mpr hθ.2) (Real.log_pos (by norm_num))
  have hRB : b*B < R := by simpa [b,B,mul_div_right_comm] using hR
  have hR₀ : 0 < R := (mul_pos hb hB).trans hRB
  let ε := (1-b*B/R)/2
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by
    have hQ := (div_lt_one hR₀).mpr hRB
    have hQ₀ := div_pos (mul_pos hb hB) hR₀
    exact ⟨by dsimp [ε]; linarith,by dsimp [ε]; linarith⟩
  have hcut : b < R*(1-ε)/B := by
    apply (lt_div_iff₀ hB).mpr
    have hEq : R*(1-ε) = (R+b*B)/2 := by
      dsimp [ε]
      field_simp
      <;> ring
    rw [hEq]
    linarith
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨ε,hε,?_⟩
  filter_upwards [(supportCount_bits_normalization hθ).eventually_lt_const hcut,
    eventually_ge_atTop (1 : ℕ),hL.eventually_ge_atTop 1] with n h hn hLn k
  have hk : (0 : ℝ) < k := by
    exact_mod_cast Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) hθ.1.le)
  have hpositive := mul_pos hk (zero_lt_one.trans_le hLn)
  have h' := (div_lt_iff₀ hpositive).mp h
  apply (div_le_iff₀ hR₀).mpr
  change Real.log (n.choose k : ℝ)/Real.log 2 <
    R*(1-ε)/B*((k : ℝ)*Real.log n) at h'
  convert h'.le using 1
  ring

/-- The actual floor-sparse recovery problem admits every fixed multiplier
above the threshold, conditional on the published statistical guarantee. -/
theorem groupTesting_above_threshold {θ p β ε : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (cited : CitedSpexFixedSlackSuccess θ p)
    (hβ : 1/threshold θ p < β) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ D : RecoveryDesign n ⌊(n : ℝ)^θ⌋₊,
      (D.tests : ℝ) ≤ β*⌊(n : ℝ)^θ⌋₊*Real.log n ∧ 1-ε ≤ D.success p := by
  obtain ⟨x,hx,β',hβ',hb',hI,hLocal⟩ := threshold_spex_parameters hθ hp hβ
  have hx₀ : 0 < x := (Real.log_pos (by norm_num)).trans_le hx.1
  exact spex_floor_recovery_at_budget hθ hp cited hx₀ hb' hβ'.2 hI hLocal hε

/-- Vanishing statistical error above each fixed test multiplier. -/
def StatisticalRecoveryAboveThreshold (θ p : ℝ) : Prop :=
  ∀ β ε : ℝ, 1/threshold θ p < β → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ D : RecoveryDesign n ⌊(n : ℝ)^θ⌋₊,
      (D.tests : ℝ) ≤ β*⌊(n : ℝ)^θ⌋₊*Real.log n ∧ 1-ε ≤ D.success p

/-- Every positive rate below the formula is achieved by a single sequence
of designs and decoders whenever recovery is available above each fixed
test multiplier. -/
theorem groupTesting_rate_achievable_of_above_threshold {θ p R : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (available : StatisticalRecoveryAboveThreshold θ p)
    (hR : 0 < R) (hbelow : R < (1-θ)*threshold θ p/Real.log 2) :
    GroupTestingRateAchievable θ p R := by
  let B := threshold θ p
  let b := (1-θ)/Real.log 2
  let k (n : ℕ) := ⌊(n : ℝ)^θ⌋₊
  let budget (n : ℕ) := Real.log (n.choose (k n) : ℝ)/Real.log 2/R
  let A (n : ℕ) := {D : RecoveryDesign n (k n) // (D.tests : ℝ) ≤ budget n}
  have hB : 0 < B := threshold_pos hθ hp
  have hR' : R < b*B := by simpa [B,b,mul_div_right_comm] using hbelow
  have hbr : 1/B < b/R := (div_lt_div_iff₀ hB hR).mpr (by simpa using hR')
  obtain ⟨β,hβ,hbβ⟩ := exists_between hbr
  have hβb : β*R < b := (lt_div_iff₀ hR).mp hbβ
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hevent : ∀ᶠ n : ℕ in atTop, β*(k n : ℝ)*Real.log n ≤ budget n := by
    filter_upwards [(supportCount_bits_normalization hθ).eventually_const_lt hβb,
      hL.eventually_ge_atTop 1,eventually_ge_atTop (1 : ℕ)] with n h hh hn
    have hk : (0 : ℝ) < k n := by
      change (0 : ℝ) < (⌊(n : ℝ)^θ⌋₊ : ℝ)
      exact_mod_cast Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) hθ.1.le)
    have h' := (lt_div_iff₀ (mul_pos hk (zero_lt_one.trans_le hh))).mp h
    apply (le_div_iff₀ hR).mpr
    change β*R*((k n : ℝ)*Real.log n) < Real.log (n.choose (k n) : ℝ)/Real.log 2 at h'
    convert h'.le using 1
    ring
  have hne (n : ℕ) : Nonempty (A n) := by
    obtain ⟨D,hD⟩ := exists_zero_test_design (floorSparsity_le hθ n)
    refine ⟨⟨D,?_⟩⟩
    rw [hD,Nat.cast_zero]
    have hpos : (1 : ℝ) ≤ n.choose (k n) := by exact_mod_cast Nat.choose_pos (floorSparsity_le hθ n)
    exact div_nonneg (div_nonneg (Real.log_nonneg hpos) (Real.log_nonneg (by norm_num))) hR.le
  let cost := fun n (D : A n) => 1-D.1.success p
  have hnn (n) (D : A n) : 0 ≤ cost n D :=
    sub_nonneg.mpr (D.1.success_le_one ⟨hp.1.le,hp.2.le.trans (by norm_num)⟩ (floorSparsity_le hθ n))
  have htol (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ D, cost n D ≤ ε := by
    filter_upwards [hevent,available β ε hβ hε] with n hh hD
    obtain ⟨D,hT,hS⟩ := hD
    exact ⟨⟨D,hT.trans hh⟩, by change 1-D.success p ≤ ε; linarith only [hS]⟩
  obtain ⟨D,hD⟩ := select_vanishing_cost hne cost hnn htol
  refine ⟨hR,fun n => (D n).1.pointMass,fun n => (D n).2,?_⟩
  simpa [cost] using (tendsto_const_nhds (x := (1 : ℝ))).sub hD

/-- Statistical achievability under the named SPEX premise. -/
theorem groupTesting_rate_achievable {θ p R : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (cited : CitedSpexFixedSlackSuccess θ p)
    (hR : 0 < R) (hbelow : R < (1-θ)*threshold θ p/Real.log 2) :
    GroupTestingRateAchievable θ p R :=
  groupTesting_rate_achievable_of_above_threshold hθ hp
    (fun _ _ => groupTesting_above_threshold hθ hp cited) hR hbelow

/-- The full strong converse gives the operational capacity upper bound. -/
theorem groupTesting_rate_le_limit {θ p R : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (h : GroupTestingRateAchievable θ p R) :
    R ≤ (1-θ)*threshold θ p/Real.log 2 := by
  obtain ⟨_,D,hD,hT⟩ := h
  by_contra! hR
  obtain ⟨ε,hε,hevent⟩ := rateBudget_strongConverseSlack hθ hp hR
  have hhigh := hT.eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num)
  have hlow := strongConverse_randomized hθ hp hε (show 0 < (1/2 : ℝ) by norm_num)
  obtain ⟨n,hn,hl,hh⟩ := (hevent.and (hlow.and hhigh)).exists
  let d := D n
  letI := d.probability
  exact (not_lt_of_ge (hl d.tests d.law d.decoder ((hD n).trans hn) d.nonneg d.normalized)) hh

/-- Exact statistical capacity given recovery above each fixed test multiplier. -/
theorem groupTesting_capacity_of_above_threshold {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (available : StatisticalRecoveryAboveThreshold θ p) :
    groupTestingCapacity θ p = (1-θ)*threshold θ p/Real.log 2 := by
  let C := (1-θ)*threshold θ p/Real.log 2
  let rates := {R | GroupTestingRateAchievable θ p R}
  have hC : 0 < C := div_pos (mul_pos (sub_pos.mpr hθ.2) (threshold_pos hθ hp))
      (Real.log_pos (by norm_num))
  have hbound (R : ℝ) (hR : R ∈ rates) : R ≤ C := groupTesting_rate_le_limit hθ hp hR
  have hne : rates.Nonempty :=
    ⟨C/2,groupTesting_rate_achievable_of_above_threshold hθ hp available (by positivity) (by linarith)⟩
  have hb : BddAbove rates := ⟨C,hbound⟩
  apply le_antisymm (csSup_le hne hbound)
  apply le_of_not_gt
  intro h
  obtain ⟨r,hr,hcr⟩ := exists_between (show max (sSup rates) 0 < C from max_lt h hC)
  have hr₀ : 0 < r := (le_max_right _ _).trans_lt hr
  have hmem : r ∈ rates := groupTesting_rate_achievable_of_above_threshold hθ hp available hr₀ hcr
  exact (not_lt_of_ge (le_csSup hb hmem)) ((le_max_left _ _).trans_lt hr)

/-- Exact statistical capacity under the named SPEX premise. -/
theorem groupTesting_capacity {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (cited : CitedSpexFixedSlackSuccess θ p) :
    groupTestingCapacity θ p = (1-θ)*threshold θ p/Real.log 2 :=
  groupTesting_capacity_of_above_threshold hθ hp
    (fun _ _ => groupTesting_above_threshold hθ hp cited)

/-- Every successful sequence eventually exceeds every smaller fixed test
multiplier. The conclusion applies to randomized designs. -/
theorem groupTesting_exactRecovery_tests_lower {θ p β : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (hβ : β < 1/threshold θ p)
    (D : ∀ n : ℕ, RandomizedRecoveryDesign n ⌊(n : ℝ)^θ⌋₊)
    (hD : Tendsto (fun n => (D n).success p) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop,
      β < ((D n).tests : ℝ)/((⌊(n : ℝ)^θ⌋₊ : ℝ)*Real.log n) := by
  let B := threshold θ p
  have hB : 0 < B := threshold_pos hθ hp
  have hmul : β*B < 1 := (lt_div_iff₀ hB).mp hβ
  let ε := min (1/2) ((1-β*B)/2)
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hβ' : β < (1-ε)/B := (lt_div_iff₀ hB).mpr
    (by linarith only [hmul,min_le_right (1/2 : ℝ) ((1-β*B)/2)])
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [strongConverse_randomized hθ hp hε (show (0 : ℝ) < 1/2 by norm_num),
    hD.eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℕ),hL.eventually_ge_atTop 1] with n hn hS hn₁ hLn
  let d := D n
  letI := d.probability
  let k := ⌊(n : ℝ)^θ⌋₊
  have hk : (0 : ℝ) < k := by
    change (0 : ℝ) < (⌊(n : ℝ)^θ⌋₊ : ℝ)
    exact_mod_cast Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn₁) hθ.1.le)
  have hden := mul_pos hk (zero_lt_one.trans_le hLn)
  by_contra! h
  have hT : (d.tests : ℝ) ≤ (1-ε)*k*Real.log n/B := by
    calc
      _ ≤ β*((k : ℝ)*Real.log n) := (div_le_iff₀ hden).mp h
      _ ≤ (1-ε)/B*((k : ℝ)*Real.log n) := mul_le_mul_of_nonneg_right hβ'.le hden.le
      _ = _ := by ring
  exact (not_lt_of_ge (hn d.tests d.law d.decoder hT d.nonneg d.normalized)) hS

/-- There is a single successful sequence whose test count has the
optimal first-order coefficient. -/
theorem groupTesting_exactRecovery_tests_sharp_of_above_threshold {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (available : StatisticalRecoveryAboveThreshold θ p) :
    ∃ D : ∀ n : ℕ, RecoveryDesign n ⌊(n : ℝ)^θ⌋₊,
      Tendsto (fun n => (D n).success p) atTop (𝓝 1) ∧
        Tendsto (fun n => ((D n).tests : ℝ)/((⌊(n : ℝ)^θ⌋₊ : ℝ)*Real.log n))
          atTop (𝓝 (1/threshold θ p)) := by
  let C := 1/threshold θ p
  let k (n : ℕ) := ⌊(n : ℝ)^θ⌋₊
  let A (n : ℕ) := RecoveryDesign n (k n)
  let t := fun n (D : A n) => (D.tests : ℝ)/((k n : ℝ)*Real.log n)
  let cost := fun n (D : A n) => max (1-D.success p) (t n D-C)
  have hne (n : ℕ) : Nonempty (A n) := by
    obtain ⟨D,_⟩ := exists_zero_test_design (floorSparsity_le hθ n)
    exact ⟨D⟩
  have herror (n : ℕ) (D : A n) : 0 ≤ 1-D.success p :=
    sub_nonneg.mpr (D.success_le_one ⟨hp.1.le,hp.2.le.trans (by norm_num)⟩ (floorSparsity_le hθ n))
  have hnn (n) (D : A n) : 0 ≤ cost n D := (herror n D).trans (le_max_left _ _)
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htol (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ D, cost n D ≤ ε := by
    filter_upwards [available (C+ε) ε (show C < C+ε by linarith) hε,
      eventually_ge_atTop (1 : ℕ),hL.eventually_ge_atTop 1] with n hD hn hLn
    obtain ⟨D,hT,hS⟩ := hD
    have hk : (0 : ℝ) < k n := by
      change (0 : ℝ) < (⌊(n : ℝ)^θ⌋₊ : ℝ)
      exact_mod_cast Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) hθ.1.le)
    have hden := mul_pos hk (zero_lt_one.trans_le hLn)
    have ht : t n D ≤ C+ε := (div_le_iff₀ hden).mpr (by simpa only [mul_assoc] using hT)
    exact ⟨D,max_le (by linarith only [hS]) (by linarith only [ht])⟩
  obtain ⟨D,hD⟩ := select_vanishing_cost hne cost hnn htol
  have h0 : Tendsto (fun n => 1-(D n).success p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
      (fun n => herror n (D n)) (fun n => le_max_left _ _)
  have h1 : Tendsto (fun n => (D n).success p) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hr : Tendsto (fun n => ((D n).pointMass).success p) atTop (𝓝 1) := by simpa using h1
  refine ⟨D,h1,tendsto_order.mpr ⟨fun β hβ => groupTesting_exactRecovery_tests_lower hθ hp hβ
    (fun n => (D n).pointMass) hr,?_⟩⟩
  intro β hβ
  filter_upwards [hD.eventually_lt_const (sub_pos.mpr hβ)] with n hn
  have ht : t n (D n)-C ≤ cost n (D n) := le_max_right _ _
  change t n (D n) < β
  linarith only [ht,hn]

/-- Sharp statistical test count under the named SPEX premise. -/
theorem groupTesting_exactRecovery_tests_sharp {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (cited : CitedSpexFixedSlackSuccess θ p) :
    ∃ D : ∀ n : ℕ, RecoveryDesign n ⌊(n : ℝ)^θ⌋₊,
      Tendsto (fun n => (D n).success p) atTop (𝓝 1) ∧
        Tendsto (fun n => ((D n).tests : ℝ)/((⌊(n : ℝ)^θ⌋₊ : ℝ)*Real.log n))
          atTop (𝓝 (1/threshold θ p)) :=
  groupTesting_exactRecovery_tests_sharp_of_above_threshold hθ hp
    (fun _ _ => groupTesting_above_threshold hθ hp cited)

private theorem threshold_eq_of_pool_max {θ p x : ℝ} (hx : x ∈ Set.Icc (Real.log 2) 1)
    (hmax : ∀ y ∈ Set.Icc (Real.log 2) 1,
      min (rowInformation p y/(1-θ)) (rowDeletion θ p y) ≤
        min (rowInformation p x/(1-θ)) (rowDeletion θ p x)) :
    threshold θ p = min (rowInformation p x/(1-θ)) (rowDeletion θ p x) := by
  refine IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hmax y hy

/-- The information-limited branch of Proposition 1. -/
theorem groupTesting_phase_information {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1/2))
    (θ : Set.Ioo (0 : ℝ) 1) (h : θ ≤ informationCriticalExponent hp) :
    (1-(θ : ℝ))*threshold θ p/Real.log 2 = 1-binaryEntropy p/Real.log 2 ∧
      ∀ x ∈ Set.Icc (Real.log 2) 1, x ≠ Real.log 2 →
        min (rowInformation p x/(1-θ)) (rowDeletion θ p x) < threshold θ p := by
  have hsign := (criticalExponents_signs hp θ).1.mp h
  obtain ⟨hv,hs⟩ := rowObjective_information_limited θ.2 hp (sub_nonneg.mp hsign)
  have hl : Real.log 2 ∈ Set.Icc (Real.log 2) 1 :=
    ⟨le_rfl,(Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)⟩
  have hB := threshold_eq_of_pool_max (θ := θ) (p := p) hl (fun y hy => by
    by_cases he : y = Real.log 2
    · rw [he]
    · exact (hs y hy he).le)
  refine ⟨?_,fun y hy he => (hs y hy he).trans_eq hB.symm⟩
  rw [hB.trans hv,rowInformation_at_balanced]
  have hτ := sub_pos.mpr θ.2.2
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  field_simp [hτ.ne',hL.ne']

/-- The balanced branch has exactly one crossing on the rising deletion
segment and a unique optimal normalized pool size. -/
theorem groupTesting_phase_balanced {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1/2))
    (θ : Set.Ioo (0 : ℝ) 1)
    (h₀ : informationCriticalExponent hp < θ) (h₁ : θ < deletionCriticalExponent hp) :
    ∃ x ∈ Set.Ioo (Real.log 2) (deletionOptimizer hp θ : ℝ),
      rowInformation p x/(1-θ) = rowDeletion θ p x ∧
      (∀ y ∈ Set.Icc (Real.log 2) (deletionOptimizer hp θ : ℝ),
        rowInformation p y/(1-θ) = rowDeletion θ p y → y = x) ∧
      threshold θ p = rowInformation p x/(1-θ) ∧
      (1-(θ : ℝ))*threshold θ p/Real.log 2 < 1-binaryEntropy p/Real.log 2 ∧
      ∀ y ∈ Set.Icc (Real.log 2) 1, y ≠ x →
        min (rowInformation p y/(1-θ)) (rowDeletion θ p y) < threshold θ p := by
  obtain ⟨_,hleft,hright,_⟩ := criticalExponents_signs hp θ
  obtain ⟨hxF,_,hz⟩ := deletionOptimizer_spec hp θ
  obtain ⟨x,hx,he,hunique,hlow,hs⟩ := rowObjective_balanced θ.2 hp hxF hz
    (sub_neg.mp (hleft.mp h₀)) (sub_pos.mp (hright.mp h₁))
  have hx' : x ∈ Set.Icc (Real.log 2) 1 := ⟨hx.1.le,hx.2.le.trans hxF.2.le⟩
  have hB := threshold_eq_of_pool_max (θ := θ) (p := p) hx' (fun y hy => by
    by_cases h : y = x
    · rw [h]
    · exact (hs y hy h).le)
  have hBI := hB.trans (min_eq_left he.le)
  refine ⟨x,hx,he,hunique,hBI,?_,fun y hy h => (hs y hy h).trans_eq hB.symm⟩
  have hτ := sub_pos.mpr θ.2.2
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlt : threshold θ p < rowInformation p (Real.log 2)/(1-θ) := hB.trans_lt hlow
  have h' := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hτ) hL
  rw [rowInformation_at_balanced] at h'
  convert h' using 1
  field_simp [hτ.ne',hL.ne']

/-- The deletion-limited branch of Proposition 1. -/
theorem groupTesting_phase_deletion {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1/2))
    (θ : Set.Ioo (0 : ℝ) 1) (h : deletionCriticalExponent hp ≤ θ) :
    let x := (deletionOptimizer hp θ : ℝ)
    x ∈ Set.Ioo (Real.log 2) 1 ∧ threshold θ p = rowDeletion θ p x ∧
      (1-(θ : ℝ))*threshold θ p/Real.log 2 < 1-binaryEntropy p/Real.log 2 ∧
      ∀ y ∈ Set.Icc (Real.log 2) 1, y ≠ x →
        min (rowInformation p y/(1-θ)) (rowDeletion θ p y) < threshold θ p := by
  intro x
  obtain ⟨hx,hm,_⟩ := deletionOptimizer_spec hp θ
  have hsign := sub_nonpos.mp ((criticalExponents_signs hp θ).2.2.2.mp h)
  obtain ⟨he,hlow,hs⟩ := rowObjective_deletion_limited θ.2 hp hx hm hsign
  have hB := threshold_eq_of_pool_max (θ := θ) (p := p) (show x ∈ Set.Icc (Real.log 2) 1 from ⟨hx.1.le,hx.2.le⟩)
    (fun y hy => by
      by_cases he : y = x
      · rw [he]
      · exact (hs y hy he).le)
  refine ⟨hx,hB.trans he,?_,fun y hy he => (hs y hy he).trans_eq hB.symm⟩
  have hτ := sub_pos.mpr θ.2.2
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlt := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hB.trans_lt hlow) hτ) hL
  rw [rowInformation_at_balanced] at hlt
  convert hlt using 1
  field_simp [hτ.ne',hL.ne']

/-- A decoder in the printed model may output a set of any cardinality.
Its restriction to the true support size has total mass at most one.
Completing that family retains the strong converse. -/
theorem strongConverse_randomized_subprobability {θ p ε : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ)
      (μ : MeasureTheory.Measure (Fin T → Finset (Fin n))) [MeasureTheory.IsProbabilityMeasure μ]
      (decoder : (Fin T → Finset (Fin n)) → Finset (Fin n) → (Fin T → Bool) → ℝ),
      let k := ⌊(n : ℝ)^θ⌋₊
      (T : ℝ) ≤ (1-ε)*k*Real.log n/threshold θ p →
      (∀ pool S y, 0 ≤ decoder pool S y) → (∀ pool y, ∑ S ∈ supports k, decoder pool S y ≤ 1) →
      (∫ pool, originalDecoderSuccess p pool k (decoder pool) ∂μ) ≤ γ := by
  classical
  filter_upwards [strongConverse_randomized hθ hp hε hγ] with n hn T μ hμ decoder k hT hd hnorm
  have hk : k ≤ n := floorSparsity_le hθ n
  have hne : (supports k : Finset (Finset (Fin n))).Nonempty := by
    apply Finset.card_pos.mp
    simpa [supports] using Nat.choose_pos hk
  obtain ⟨A,hA⟩ := hne
  let completed := fun pool => fillDecoder k A (decoder pool)
  have hK pool := fillDecoder_kernel hA (hd pool) (hnorm pool)
  have hmono : (∫ pool, originalDecoderSuccess p pool k (decoder pool) ∂μ) ≤
      ∫ pool, originalDecoderSuccess p pool k (completed pool) ∂μ :=
    MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite
      (fun pool => originalDecoderSuccess_mono ⟨hp.1.le,hp.2.le.trans (by norm_num)⟩ pool (hK pool).1)
  exact hmono.trans (hn T μ completed hT (fun pool => (hK pool).2.1) (fun pool => (hK pool).2.2))

/-- The threshold tends to the exact noiseless expression. -/
theorem groupTesting_threshold_tendsto_noiseless {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (threshold θ) (𝓝[>] (0 : ℝ))
      (𝓝 (min (Real.log 2/(1-θ)) ((Real.log 2)^2/θ))) :=
  threshold_tendsto_noiseless_formula hθ

/-- Both critical sparsity exponents tend to the same printed noiseless
transition. -/
theorem groupTesting_criticalExponents_tendsto_noiseless :
    Tendsto (criticalExponentExtension (@informationCriticalExponent)) (𝓝[>] 0)
        (𝓝 (Real.log 2/(1+Real.log 2))) ∧
      Tendsto (criticalExponentExtension (@deletionCriticalExponent)) (𝓝[>] 0)
        (𝓝 (Real.log 2/(1+Real.log 2))) := by
  let l := Real.log 2
  have hl : l ∈ Set.Icc (Real.log 2) 1 :=
    ⟨le_rfl,(Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)⟩
  have hp₀ : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
  have hp₁ : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  apply criticalExponents_tendsto_of_margins
  · intro θ
    have ⟨hI,hD⟩ := noiseless_balance_margins_along θ.2 (x := fun _ => l)
      tendsto_const_nhds (Eventually.of_forall (fun _ => hl))
    exact hD.sub hI
  · intro θ
    let x := fun p : ℝ =>
      if hp : p ∈ Set.Ioo (0 : ℝ) (1/2) then (deletionOptimizer hp θ : ℝ) else l
    have hOpt : ∀ᶠ p : ℝ in 𝓝[>] 0,
        x p ∈ Set.Icc (Real.log 2) 1 ∧
          IsMaxOn (rowDeletion θ p) (Set.Icc (Real.log 2) 1) (x p) := by
      filter_upwards [hp₀,hp₁] with p hp₀ hp₁
      have hp : p ∈ Set.Ioo (0 : ℝ) (1/2) := ⟨hp₀,hp₁⟩
      rw [show x p = deletionOptimizer hp θ by simp only [x,dif_pos hp]]
      exact ⟨(deletionOptimizer hp θ).2,(deletionOptimizer_spec hp θ).2.1⟩
    have hx := deletion_maximizer_tendsto_log_two θ.2 x hOpt
    have ⟨hI,hF⟩ := noiseless_balance_margins_along θ.2 hx (hOpt.mono (fun _ h => h.1))
    have hm : Tendsto (fun p => phaseMargin p θ (x p)) (𝓝[>] 0) (𝓝 (noiselessPhaseMargin θ)) :=
      hF.sub hI
    apply hm.congr'
    filter_upwards [hp₀,hp₁] with p hp₀ hp₁
    have hp : p ∈ Set.Ioo (0 : ℝ) (1/2) := ⟨hp₀,hp₁⟩
    simp only [x,dif_pos hp]

/-- The information, balanced and deletion phase values apply to the
actual operational capacity when recovery is available above the threshold. -/
theorem groupTesting_operational_phase_values_of_above_threshold {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1/2))
    (θ : Set.Ioo (0 : ℝ) 1) (available : StatisticalRecoveryAboveThreshold θ p) :
    (θ ≤ informationCriticalExponent hp →
      groupTestingCapacity θ p = 1-binaryEntropy p/Real.log 2) ∧
    (informationCriticalExponent hp < θ → θ < deletionCriticalExponent hp →
      groupTestingCapacity θ p < 1-binaryEntropy p/Real.log 2) ∧
    (deletionCriticalExponent hp ≤ θ →
      groupTestingCapacity θ p = (1-(θ : ℝ))*rowDeletion θ p (deletionOptimizer hp θ)/Real.log 2 ∧
        groupTestingCapacity θ p < 1-binaryEntropy p/Real.log 2) := by
  rw [groupTesting_capacity_of_above_threshold θ.2 hp available]
  refine ⟨fun h => (groupTesting_phase_information hp θ h).1,?_,?_⟩
  · intro h₀ h₁
    obtain ⟨_,_,_,_,_,h,_⟩ := groupTesting_phase_balanced hp θ h₀ h₁
    exact h
  · intro h
    obtain ⟨_,he,hlt,_⟩ := groupTesting_phase_deletion hp θ h
    exact ⟨by rw [he],hlt⟩

/-- Independent statistical achievability from Chen–Scarlett's
near-constant tests-per-item maximum-likelihood theorem. -/
theorem groupTesting_chenScarlett_above_threshold {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (cited : CitedChenScarlettNearConstantSuccess θ p) :
    StatisticalRecoveryAboveThreshold θ p := by
  intro β ε hβ hε
  obtain ⟨x,hx,β',hβ',hb',hI,hLocal⟩ := threshold_spex_parameters hθ hp hβ
  have hx₀ : 0 < x := (Real.log_pos (by norm_num)).trans_le hx.1
  have hF := (spex_local_threshold_iff hθ.1 hθ.2 hp.1 hp.2 hx₀ hb').mp hLocal
  have hI' : 1-θ < β*rowInformation p x :=
    hI.trans (mul_lt_mul_of_pos_right hβ'.2 (rowInformation_positive hp hx.1))
  exact chenScarlett_floor_recovery_at_budget hθ hp cited hx₀ (hb'.trans hβ'.2) hI'
    (hF.trans hβ'.2) hε

theorem groupTesting_rate_achievable_chenScarlett {θ p R : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (cited : CitedChenScarlettNearConstantSuccess θ p)
    (hR : 0 < R) (hbelow : R < (1-θ)*threshold θ p/Real.log 2) :
    GroupTestingRateAchievable θ p R :=
  groupTesting_rate_achievable_of_above_threshold hθ hp
    (groupTesting_chenScarlett_above_threshold hθ hp cited) hR hbelow

theorem groupTesting_capacity_chenScarlett {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (cited : CitedChenScarlettNearConstantSuccess θ p) :
    groupTestingCapacity θ p = (1-θ)*threshold θ p/Real.log 2 :=
  groupTesting_capacity_of_above_threshold hθ hp (groupTesting_chenScarlett_above_threshold hθ hp cited)

theorem groupTesting_exactRecovery_tests_chenScarlett {θ p : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) (1/2)) (cited : CitedChenScarlettNearConstantSuccess θ p) :
    ∃ D : ∀ n : ℕ, RecoveryDesign n ⌊(n : ℝ)^θ⌋₊,
      Tendsto (fun n => (D n).success p) atTop (𝓝 1) ∧
        Tendsto (fun n => ((D n).tests : ℝ)/((⌊(n : ℝ)^θ⌋₊ : ℝ)*Real.log n))
          atTop (𝓝 (1/threshold θ p)) :=
  groupTesting_exactRecovery_tests_sharp_of_above_threshold hθ hp
    (groupTesting_chenScarlett_above_threshold hθ hp cited)

theorem groupTesting_operational_phase_values_chenScarlett {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1/2))
    (θ : Set.Ioo (0 : ℝ) 1) (cited : CitedChenScarlettNearConstantSuccess θ p) :
    (θ ≤ informationCriticalExponent hp →
      groupTestingCapacity θ p = 1-binaryEntropy p/Real.log 2) ∧
    (informationCriticalExponent hp < θ → θ < deletionCriticalExponent hp →
      groupTestingCapacity θ p < 1-binaryEntropy p/Real.log 2) ∧
    (deletionCriticalExponent hp ≤ θ →
      groupTestingCapacity θ p = (1-(θ : ℝ))*rowDeletion θ p (deletionOptimizer hp θ)/Real.log 2 ∧
        groupTestingCapacity θ p < 1-binaryEntropy p/Real.log 2) :=
  groupTesting_operational_phase_values_of_above_threshold hp θ
    (groupTesting_chenScarlett_above_threshold θ.2 hp cited)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.NoisyGroupTestingThreshold
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
