import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GrayWynerLaws
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SourcePipeReallocation
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SuperpositionAchievability

/-! Matching the published lossless source codes to the actual common/private
channel indices, including zero-rate faces. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

section Budgets

private theorem sourceCount_mul_le {k m₁ m₂ : ℕ} {r₁ r₂ : ℝ}
    (h₁ : (m₁ : ℝ) ≤ (2 : ℝ)^((k : ℝ)*r₁)) (h₂ : (m₂ : ℝ) ≤ (2 : ℝ)^((k : ℝ)*r₂)) :
    ((m₁*m₂ : ℕ) : ℝ) ≤ (2 : ℝ)^((k : ℝ)*(r₁+r₂)) := by
  rw [Nat.cast_mul, mul_add, Real.rpow_add (by norm_num)]
  exact mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)

private theorem sourceCount_le_channelCount {n k m : ℕ} {ρ d R : ℝ}
    (hk : (k : ℝ) ≤ ρ * n) (hd : 0 ≤ d) (hR : ρ*d ≤ R)
    (hm : (m : ℝ) ≤ (2 : ℝ)^((k : ℝ)*d)) : m ≤ messageCount n R := by
  apply le_trans _ (le_max_right _ _)
  apply Nat.le_floor
  refine hm.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  calc
    (k : ℝ)*d ≤ (ρ*n)*d := mul_le_mul_of_nonneg_right hk hd
    _ = n*(ρ*d) := by ring
    _ ≤ n*R := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)

private theorem slack_lt_scaled_rates {r : Rates} {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < ρ') (hr : ∀ i, 0 ≤ r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, 0 < r i → ρ*(r i + 3*δ) < ρ'*r i := by
  let d (i : Fin 3) := if r i = 0 then 1 else (ρ'-ρ)*r i/(6*ρ)
  have hd (i : Fin 3) : 0 < d i := by
    dsimp only [d]
    split_ifs with hn
    · norm_num
    · exact div_pos (mul_pos (sub_pos.mpr hρ') (lt_of_le_of_ne (hr i) (Ne.symm hn))) (by positivity)
  let δ := min (d 0) (min (d 1) (d 2))
  have hδ (i : Fin 3) : δ ≤ d i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min (hd 0) (lt_min (hd 1) (hd 2)),fun i hi => ?_⟩
  have he := hδ i
  dsimp only [d] at he
  rw [ite_eq_right hi.ne'] at he
  have hm := (le_div_iff₀ (show 0 < 6*ρ by positivity)).mp he
  nlinarith only [hm,mul_pos (sub_pos.mpr hρ') hi]

private theorem exists_channel_rate_for_active_pipes {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] (W : BroadcastChannel X Y₁ Y₂)
    {r : Rates} {ρ ρ' δ : ℝ} (hcap : ρ' • r ∈ commonPrivateCapacity W)
    (hδ : ∀ i, 0 < r i → ρ*(r i+3*δ) < ρ'*r i) :
    ∃ R : Rates, IsCommonPrivateAchievable W R ∧ ∀ i, 0 < r i → ρ*(r i+3*δ) ≤ R i := by
  let I := {i : Fin 3 // 0 < r i}
  let S : Set Rates := ⋂ i : I, {R | ρ*(r i+3*δ) < R i}
  have hS : IsOpen S := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply (i : Fin 3))
  have hm : ρ' • r ∈ S := Set.mem_iInter.mpr fun i => hδ i i.property
  obtain ⟨R,hR,hach⟩ := mem_closure_iff_nhds.mp hcap S (hS.mem_nhds hm)
  exact ⟨R,hach,fun i hi => (Set.mem_iInter.mp hR ⟨i,hi⟩).le⟩

end Budgets

section Coding

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V]

/-- The lossless source convention preceding Theorem 14.3 of El Gamal and Kim
(2011), using the same integer message counts as the channel-side rate model. -/
def IsGrayWynerBlockAchievable (P : ProbDist (U × V)) (r : Rates) : Prop :=
  (∀ j, 0 ≤ r j) ∧ ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
    ∃ S : GrayWynerCode U V k (messageCount k (r 0)) (messageCount k (r 1))
      (messageCount k (r 2)), S.error P ≤ ε

/-- CITED: the direct part of El Gamal and Kim (2011), Network Information
Theory, Theorem 14.3, pp. 345–346, chapter DOI 10.1017/CBO9781139030687.016.
The proof applies to each finite auxiliary. The operational notion on p. 345
uses joint block reconstruction error, and the achievable region is
closed in rate space. This assumption supplies only source codes. -/
def CitedElGamalKim2011GrayWynerDirect (P : ProbDist (U × V)) : Prop :=
  grayWynerAuxiliaryRates P ⊆ closure {r | IsGrayWynerBlockAchievable P r}

private theorem source_codes_with_slack (P : ProbDist (U × V))
    (cite : CitedElGamalKim2011GrayWynerDirect P) {r : Rates} (hr : r ∈ grayWynerRegion P)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∃ (m : Fin 3 → ℕ), (∀ i, 0 < m i) ∧
      (∀ i, (m i : ℝ) ≤ (2 : ℝ)^((k : ℝ)*(r i+δ))) ∧
      ∃ S : GrayWynerCode U V k (m 0) (m 1) (m 2), S.error P ≤ ε := by
  have hc : r ∈ closure {s | IsGrayWynerBlockAchievable P s} := by
    rw [grayWynerRegion_eq_closure] at hr
    exact closure_minimal cite isClosed_closure hr
  let T : Set Rates := ⋂ i : Fin 3, {s | s i < r i + δ}
  have hT : IsOpen T := isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hmem : r ∈ T := Set.mem_iInter.mpr fun i => lt_add_of_pos_right _ hδ
  obtain ⟨s,hs,hsource⟩ := mem_closure_iff_nhds.mp hc T (hT.mem_nhds hmem)
  obtain ⟨N,hN⟩ := hsource.2 ε hε
  refine ⟨N,fun k hk => ?_⟩
  let m (i : Fin 3) := messageCount k (s i)
  have hm (i : Fin 3) : (m i : ℝ) ≤ (2 : ℝ)^((k : ℝ)*(r i+δ)) := by
    have hs' : s i ≤ r i+δ := (Set.mem_iInter.mp hs i).le
    have hm' : (m i : ℝ) ≤ (2 : ℝ)^((k : ℝ)*s i) := by
      simp only [m,messageCount,Nat.cast_max,Nat.cast_one,max_le_iff]
      exact ⟨Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hsource.1 i)),
        Nat.floor_le (by positivity)⟩
    exact hm'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg k)))
  exact ⟨m, fun _ => Nat.zero_lt_one.trans_le (le_max_left _ _),hm,hN k hk⟩

private theorem source_nonnegative_rates (P : ProbDist (U × V)) {r : Rates} (hr : r ∈ grayWynerRegion P)
    (cite : CitedElGamalKim2011GrayWynerDirect P) : ∀ i, 0 ≤ r i := by
  have hc : r ∈ closure {s | IsGrayWynerBlockAchievable P s} := by
    rw [grayWynerRegion_eq_closure] at hr
    exact closure_minimal cite isClosed_closure hr
  intro i
  have h : {s : Rates | IsGrayWynerBlockAchievable P s} ⊆ {s : Rates | 0 ≤ s i} :=
    fun _ hs => hs.1 i
  exact closure_minimal h (isClosed_le continuous_const (continuous_apply i)) hc

private theorem source_payloads_fit {r : Rates} {ρ δ : ℝ} {n k : ℕ}
    (hk : (k : ℝ) ≤ ρ*n) (hδ : 0 ≤ δ) (hr : ∀ i, 0 ≤ r i)
    (m : Fin 3 → ℕ) (hm : ∀ i, (m i : ℝ) ≤ (2 : ℝ)^((k : ℝ)*(r i+δ)))
    (R : Rates) (hR : ∀ i, 0 < r i → ρ*(r i+3*δ) ≤ R i) :
    (r 0 > 0 →
      m 0 * (movedSourceCount (decide (0 < r 1)) (m 1) *
        movedSourceCount (decide (0 < r 2)) (m 2)) ≤ messageCount n (R 0)) ∧
    (∀ i, retainedSourceCount (decide (0 < r i)) (m i) ≤ messageCount n (R i)) ∧
    (r 0 = 0 → ∀ i, 0 < r i → m 0*m i ≤ messageCount n (R i)) := by
  have hδpow {i : Fin 3} :
      (movedSourceCount (decide (0 < r i)) (m i) : ℝ) ≤ (2 : ℝ)^((k : ℝ)*δ) := by
    by_cases hi : 0 < r i
    · simpa [movedSourceCount,hi] using
        (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg (Nat.cast_nonneg k) hδ))
    · have he : r i = 0 := (le_of_not_gt hi).antisymm (hr i)
      simpa [movedSourceCount,hi,he] using hm i
  have hlarge {i : Fin 3} (hi : 0 < r i) (x : ℕ)
      (hx : (x : ℝ) ≤ (2 : ℝ)^((k : ℝ)*(r i+3*δ))) : x ≤ messageCount n (R i) :=
    sourceCount_le_channelCount hk (add_nonneg (hr i) (by positivity)) (hR i hi) hx
  have he {i : Fin 3} {r' : ℝ} (h : r' ≤ r i+3*δ) :
      (2 : ℝ)^((k : ℝ)*r') ≤ (2 : ℝ)^((k : ℝ)*(r i+3*δ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  refine ⟨?_,?_,?_⟩
  · intro hc
    apply hlarge hc
    exact (sourceCount_mul_le (hm 0) (sourceCount_mul_le hδpow hδpow)).trans
      (he (by ring_nf; exact le_rfl))
  · intro i
    by_cases hi : 0 < r i
    · simpa [retainedSourceCount,hi] using hlarge hi (m i) ((hm i).trans (he (by linarith)))
    · simp only [retainedSourceCount,decide_eq_false_iff_not.mpr hi,Bool.false_eq_true,ite_false]
      exact le_max_left _ _
  · intro hzero i hi
    have hz : (m 0 : ℝ) ≤ (2 : ℝ)^((k : ℝ)*δ) := by simpa only [hzero,zero_add] using hm 0
    exact hlarge hi _ ((sourceCount_mul_le hz (hm i)).trans (he (by linarith)))

/-- Source-channel matching for every positive rate strictly below a feasible
separation rate. Zero-rate pipe handling uses only finite index reassignment
and the two Gray–Wyner marginal entropy cuts. -/
theorem isBcTransmissibleAtRatio_of_strictly_lower_feasible
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (cite : CitedElGamalKim2011GrayWynerDirect P)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ')
    (h : ρ' ∈ feasibleRatios (grayWynerRegion P) (commonPrivateCapacity W)) :
    IsBcTransmissibleAtRatio P W ρ := by
  obtain ⟨_,r,hr,hcap⟩ := h
  have hr₀ := source_nonnegative_rates P hr cite
  obtain ⟨δ,hδ,hmargin⟩ := slack_lt_scaled_rates hρ hρ' hr₀
  obtain ⟨R,hach,hR⟩ := exists_channel_rate_for_active_pipes W hcap hmargin
  apply isBcTransmissibleAtRatio_of_matching_codes P W hρ.le
  intro ε hε
  obtain ⟨K,hK⟩ := source_codes_with_slack P cite hr hδ hε
  obtain ⟨N,hN⟩ := hach.2 ε hε
  obtain ⟨N',hN'⟩ := exists_nat_ge ((K : ℝ)/ρ)
  refine ⟨max N N',fun n hn => ?_⟩
  let k := ⌊ρ*n⌋₊
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnN' : ((K : ℝ)/ρ) ≤ (n : ℝ) :=
    hN'.trans (by exact_mod_cast ((le_max_right N N').trans hn))
  have hkn : K ≤ k := Nat.le_floor (by
    have h' := (div_le_iff₀ hρ).mp hnN'
    simpa only [mul_comm] using h')
  have hk : (k : ℝ) ≤ ρ*n := Nat.floor_le (mul_nonneg hρ.le (Nat.cast_nonneg n))
  obtain ⟨m,hmpos,hm,S,hS⟩ := hK k hkn
  obtain ⟨C,hC⟩ := hN n hnN
  let M (i : Fin 3) := messageCount n (R i)
  have hMpos (i : Fin 3) : 0 < M i := Nat.zero_lt_one.trans_le (le_max_left _ _)
  let : NeZero (m 0) := ⟨(hmpos 0).ne'⟩
  let : NeZero (m 1) := ⟨(hmpos 1).ne'⟩
  let : NeZero (m 2) := ⟨(hmpos 2).ne'⟩
  let : NeZero (M 0) := ⟨(hMpos 0).ne'⟩
  let : NeZero (M 1) := ⟨(hMpos 1).ne'⟩
  let : NeZero (M 2) := ⟨(hMpos 2).ne'⟩
  obtain ⟨hcommon,hretain,hprivate⟩ := source_payloads_fit hk hδ.le hr₀ m hm R hR
  suffices ∃ T : GrayWynerCode U V k (M 0) (M 1) (M 2), T.error P ≤ S.error P by
    obtain ⟨T,hT⟩ := this
    exact ⟨M 0,M 1,M 2,hMpos 0,hMpos 1,hMpos 2,T,C,hT.trans hS,hC⟩
  by_cases h : 0 < r 0
  · exact sourceCode_reallocateToCommon P S (decide (0 < r 1)) (decide (0 < r 2))
      (hcommon h) (hretain 1) (hretain 2)
  · have hr0 : r 0 = 0 := (le_of_not_gt h).antisymm (hr₀ 0)
    obtain ⟨hu,hv⟩ := grayWyner_marginal_cuts P hr
    rw [hr0,zero_add] at hu hv
    apply sourceCode_reallocateToPrivate P S
    · by_cases h₁ : 0 < r 1
      · exact Or.inl (hprivate hr0 1 h₁)
      · exact Or.inr (sourceFirstWord_deterministic_of_entropy_zero P
          ((hu.trans (le_of_not_gt h₁)).antisymm (shannonEntropy_nonneg P.fst)))
    · by_cases h₂ : 0 < r 2
      · exact Or.inl (hprivate hr0 2 h₂)
      · exact Or.inr (sourceSecondWord_deterministic_of_entropy_zero P
          ((hv.trans (le_of_not_gt h₂)).antisymm (shannonEntropy_nonneg P.snd)))

/-- The operational comparison of Proposition 1, conditional only on the
published block-error Gray–Wyner direct theorem. -/
theorem separationRatio_le_optimalBcTransmissionRatio [Nonempty U] [Nonempty V] [Nonempty X]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (cite : CitedElGamalKim2011GrayWynerDirect P) :
    separationRatio P W ≤ optimalBcTransmissionRatio P W := by
  have hbdd := bcTransmissibleRates_bddAbove P W hH
  have hzero := zero_transmissible P W
  have hnonneg : 0 ≤ optimalBcTransmissionRatio P W := le_csSup hbdd hzero
  have hfeas : (0 : ℝ) ∈ feasibleRatios (grayWynerRegion P) (commonPrivateCapacity W) := by
    refine ⟨le_rfl,trivialVertices P 0,trivialSplitRegion_subset_grayWynerRegion P
      (trivialVertex_mem_trivialSplitRegion P 0),?_⟩
    simpa only [zero_smul] using zero_mem_commonPrivateCapacity W
  apply csSup_le ⟨0,hfeas⟩
  intro ρ' hρ'
  by_contra! hn
  let ρ := (optimalBcTransmissionRatio P W + ρ')/2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hlt : ρ < ρ' := by dsimp [ρ]; linarith
  have hach := isBcTransmissibleAtRatio_of_strictly_lower_feasible P W cite hρ hlt hρ'
  have hb : ρ ≤ optimalBcTransmissionRatio P W := le_csSup hbdd hach
  dsimp [ρ] at hb
  linarith

/-- Proposition 1 with the published lossless source coding implication
stated explicitly as a hypothesis. -/
theorem separation_operational_order [Nonempty U] [Nonempty V] [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (cite : CitedElGamalKim2011GrayWynerDirect P) :
    trivialSeparationRatio P W ≤ separationRatio P W ∧
      separationRatio P W ≤ optimalBcTransmissionRatio P W :=
  ⟨trivialSeparationRatio_le P W hH, separationRatio_le_optimalBcTransmissionRatio P W hH cite⟩

/-- The complete three-comparison chain in Theorem 5(1). -/
theorem superposition_separation_order [Nonempty U] [Nonempty V] [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (source : CitedElGamalKim2011GrayWynerDirect P)
    (channel : CitedKornerMarton1977Achievability W)
    (channelSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    max (superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0)
      (superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0) ≤
      trivialSeparationRatio P W ∧ trivialSeparationRatio P W ≤ separationRatio P W ∧
      separationRatio P W ≤ optimalBcTransmissionRatio P W :=
  ⟨max_superpositionGamma_le_trivialSeparationRatio P W hH channel channelSwap,
    separation_operational_order P W hH source⟩

/-- The additive sandwich in Theorem 5(3), including nonnegativity of the
gap between the two operational ratios. -/
theorem operationalSeparationGap_sandwich
    [Nonempty U] [Nonempty V] [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (source : CitedElGamalKim2011GrayWynerDirect P)
    (channel : CitedKornerMarton1977Achievability W)
    (channelSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    let R := optimalBcTransmissionRatio P W
    let G := max (superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0)
      (superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0)
    let D := min (moreCapableDefect (marginalFst W) (marginalSnd W))
      (moreCapableDefect (marginalSnd W) (marginalFst W))
    0 ≤ R - separationRatio P W ∧
      R - separationRatio P W ≤ R - G ∧ R - G ≤ D / shannonEntropy P :=
  ⟨sub_nonneg.mpr (separationRatio_le_optimalBcTransmissionRatio P W hH source),
    separationGap_le_superposition_and_defect P W hH channel channelSwap⟩

/-- Theorem 5(2) for a more-capable first marginal, obtained by combining
the operational converse and separation achievability. -/
theorem operationalSeparation_eq_superpositionGamma_of_moreCapable
    [Nonempty U] [Nonempty V] [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (hm : MoreCapable (marginalFst W) (marginalSnd W))
    (source : CitedElGamalKim2011GrayWynerDirect P)
    (channel : CitedKornerMarton1977Achievability W)
    (channelSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    let G := superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0
    optimalBcTransmissionRatio P W = G ∧ separationRatio P W = G ∧ trivialSeparationRatio P W = G := by
  let G := superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0
  have hu : optimalBcTransmissionRatio P W ≤ G := by
    simpa only [moreCapableDefect_eq_zero hm,zero_div,add_zero,G] using
      optimalBcTransmissionRatio_le_superpositionGamma_zero_add_defect P W hH
  obtain ⟨h₀,h₁,h₂⟩ := superposition_separation_order P W hH source channel channelSwap
  have hl : G ≤ trivialSeparationRatio P W := (le_max_left _ _).trans h₀
  exact ⟨hu.antisymm (hl.trans (h₁.trans h₂)),(h₂.trans hu).antisymm (hl.trans h₁),
    (h₁.trans (h₂.trans hu)).antisymm hl⟩

/-- Theorem 5(2) in the other receiver order, with the same channel and source
coding premises. -/
theorem operationalSeparation_eq_superpositionGamma_of_moreCapable_swap
    [Nonempty U] [Nonempty V] [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (hm : MoreCapable (marginalSnd W) (marginalFst W))
    (source : CitedElGamalKim2011GrayWynerDirect P)
    (channel : CitedKornerMarton1977Achievability W)
    (channelSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    let G := superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0
    optimalBcTransmissionRatio P W = G ∧ separationRatio P W = G ∧ trivialSeparationRatio P W = G := by
  let G := superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0
  have hH' : 0 < shannonEntropy (P.map Prod.swap) := by rwa [shannonEntropy_swap]
  have hu : optimalBcTransmissionRatio P W ≤ G := by
    simpa only [optimalBcTransmissionRatio_swap_receivers,shannonEntropy_swap,snd_map_swap,
      swapBroadcast_marginalFst,swapBroadcast_marginalSnd,moreCapableDefect_eq_zero hm,zero_div,add_zero,G] using
      optimalBcTransmissionRatio_le_superpositionGamma_zero_add_defect (P.map Prod.swap)
        (swapBroadcast W) hH'
  obtain ⟨h₀,h₁,h₂⟩ := superposition_separation_order P W hH source channel channelSwap
  have hl : G ≤ trivialSeparationRatio P W := (le_max_right _ _).trans h₀
  exact ⟨hu.antisymm (hl.trans (h₁.trans h₂)),(h₂.trans hu).antisymm (hl.trans h₁),
    (h₁.trans (h₂.trans hu)).antisymm hl⟩

end Coding

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
