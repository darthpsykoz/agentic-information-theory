import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.TwoPhaseExtraction
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RateMatching
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GrayWynerDirect

/-! The asymptotic operational limit for the two-phase common/private code. -/

open InfoTheory.Bridge Filter
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private noncomputable def firstPhaseLength (θ : ℝ) (n : ℕ) : ℕ := ⌊θ * (n : ℝ)⌋₊
private noncomputable def secondPhaseLength (θ : ℝ) (n : ℕ) : ℕ := n - firstPhaseLength θ n

private theorem firstPhaseLength_le {θ : ℝ} (hθ : θ ≤ 1) (n : ℕ) :
    firstPhaseLength θ n ≤ n := by
  have h : θ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hθ
  have hf := Nat.floor_mono h
  simpa [firstPhaseLength] using hf

private theorem phase_lengths_sum {θ : ℝ} (hθ : θ ≤ 1) (n : ℕ) :
    firstPhaseLength θ n + secondPhaseLength θ n = n :=
  Nat.add_sub_of_le (firstPhaseLength_le hθ n)

private theorem twoPhase_floors {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    let n₁ := firstPhaseLength θ n
    let n₂ := secondPhaseLength θ n
    |((⌊ρ * (n₁ : ℝ)⌋₊ : ℕ) : ℝ) - ρ * θ * (n : ℝ)| ≤ ρ+1 ∧
      |((⌊ρ * (n₂ : ℝ)⌋₊ : ℕ) : ℝ) - ρ * (1-θ) * (n : ℝ)| ≤ ρ+1 := by
  intro n₁ n₂
  have hn₁ : (n₁ : ℝ) ≤ θ * n := Nat.floor_le (mul_nonneg hθ.1 (Nat.cast_nonneg _))
  have hn₁' : θ * (n : ℝ) < (n₁ : ℝ)+1 := Nat.lt_floor_add_one _
  have hn₂eq : (n₂ : ℝ) = (n : ℝ) - (n₁ : ℝ) := by
    change ((n-firstPhaseLength θ n : ℕ) : ℝ) = _
    rw [Nat.cast_sub (firstPhaseLength_le hθ.2 n)]
  have h₁le : ((⌊ρ * (n₁ : ℝ)⌋₊ : ℕ) : ℝ) ≤ ρ*n₁ := Nat.floor_le (by positivity)
  have h₁gt : ρ*(n₁ : ℝ) < ((⌊ρ * (n₁ : ℝ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂le : ((⌊ρ * (n₂ : ℝ)⌋₊ : ℕ) : ℝ) ≤ ρ*n₂ := Nat.floor_le (by positivity)
  have h₂gt : ρ*(n₂ : ℝ) < ((⌊ρ * (n₂ : ℝ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul₁ := mul_le_mul_of_nonneg_left hn₁ hρ
  have hmul₂ := mul_le_mul_of_nonneg_left hn₁'.le hρ
  have hprod := congrArg (ρ * ·) hn₂eq
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem phase_rpow_term_small {ρ θ r H₁ H₂ ε : ℝ}
    (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (he : 0 < ε)
    (hgap : r = 0 ∨ r < ρ*(θ*H₁+(1-θ)*H₂)) :
    ∃ N : ℕ, ∀ n ≥ N,
      let k₁ := ⌊ρ * (firstPhaseLength θ n : ℝ)⌋₊
      let k₂ := ⌊ρ * (secondPhaseLength θ n : ℝ)⌋₊
      ((messageCount n r : ℝ)-1) * (2 : ℝ)^(-(k₁*H₁) - k₂*H₂) ≤ ε := by
  by_cases hz : r = 0
  · exact ⟨0,fun n _ => by simpa [hz] using he.le⟩
  have hd : 0 < ρ*(θ*H₁+(1-θ)*H₂)-r := sub_pos.mpr (hgap.resolve_left hz)
  let D := ρ*(θ*H₁+(1-θ)*H₂)-r
  let B := (ρ+1)*(|H₁|+|H₂|)
  obtain ⟨N,hN⟩ := exists_nat_ge ((B-log2 ε)/D)
  refine ⟨N,fun n hn => ?_⟩
  intro k₁ k₂
  have hlarge : (B-log2 ε)/D ≤ n := hN.trans (by exact_mod_cast hn)
  have hlarge' := (div_le_iff₀ hd).mp hlarge
  obtain ⟨hf₁,hf₂⟩ := twoPhase_floors hρ hθ n
  have hu₁ : |((k₁ : ℝ)-ρ*θ*n)*H₁| ≤ (ρ+1)*|H₁| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hf₁ (abs_nonneg _)
  have hu₂ : |((k₂ : ℝ)-ρ*(1-θ)*n)*H₂| ≤ (ρ+1)*|H₂| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hf₂ (abs_nonneg _)
  have hsum : -B ≤ ((k₁ : ℝ)-ρ*θ*n)*H₁ + ((k₂ : ℝ)-ρ*(1-θ)*n)*H₂ := by
    dsimp only [B]
    nlinarith only [(abs_le.mp hu₁).1,(abs_le.mp hu₂).1]
  have hbound : (n : ℝ)*r - k₁*H₁ - k₂*H₂ ≤ log2 ε := by
    change B - log2 ε ≤ (n : ℝ) * D at hlarge'
    dsimp only [D] at hlarge'
    linarith only [hlarge',hsum]
  have hM : (messageCount n r : ℝ) ≤ (2 : ℝ)^((n : ℝ)*r) := by
    unfold messageCount
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le ?_ (Nat.floor_le (by positivity))
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  calc
    _ ≤ (2 : ℝ)^((n : ℝ)*r) * (2 : ℝ)^(-(k₁*H₁)-k₂*H₂) :=
      mul_le_mul_of_nonneg_right ((sub_le_self _ (by norm_num)).trans hM) (by positivity)
    _ ≤ (2 : ℝ)^log2 ε := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [hbound]
    _ = ε := Real.rpow_logb (by norm_num) (by norm_num) he

private theorem twoPhase_lengths_large {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ ∧ θ < 1)
    (N K : ℕ) :
    ∃ L : ℕ, ∀ n ≥ L,
      let n₁ := firstPhaseLength θ n
      let n₂ := secondPhaseLength θ n
      N ≤ n₁ ∧ N ≤ n₂ ∧ K ≤ ⌊ρ*(n₁ : ℝ)⌋₊ ∧ K ≤ ⌊ρ*(n₂ : ℝ)⌋₊ := by
  obtain ⟨M,hM⟩ := exists_nat_ge ((K : ℝ)/ρ)
  let B := max N M
  obtain ⟨L₁,hL₁⟩ := exists_nat_ge ((B : ℝ)/θ)
  obtain ⟨L₂,hL₂⟩ := exists_nat_ge ((B : ℝ)/(1-θ))
  refine ⟨max L₁ L₂,fun n hn => ?_⟩
  intro n₁ n₂
  have hl₁ : (B : ℝ)/θ ≤ n := hL₁.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hl₂ : (B : ℝ)/(1-θ) ≤ n := hL₂.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn₁ : B ≤ n₁ := Nat.le_floor (by rw [mul_comm θ]; exact (div_le_iff₀ hθ.1).mp hl₁)
  have hn₂eq : (n₂ : ℝ) = (n : ℝ) - (n₁ : ℝ) := by
    change ((n-firstPhaseLength θ n : ℕ) : ℝ) = _
    rw [Nat.cast_sub (firstPhaseLength_le hθ.2.le n)]
  have hn₁' : (n₁ : ℝ) ≤ θ*n := Nat.floor_le (mul_nonneg hθ.1.le (Nat.cast_nonneg _))
  have hn₂ : B ≤ n₂ := by
    exact_mod_cast ((div_le_iff₀ (sub_pos.mpr hθ.2)).mp hl₂).trans
      (show (n : ℝ)*(1-θ) ≤ (n₂ : ℝ) by linarith)
  have hk (m : ℕ) (hm : B ≤ m) : K ≤ ⌊ρ*(m : ℝ)⌋₊ := by
    have hu : (K : ℝ)/ρ ≤ m := hM.trans (by exact_mod_cast (le_max_right _ _).trans hm)
    apply Nat.le_floor
    rw [mul_comm ρ]
    exact (div_le_iff₀ hρ).mp hu
  exact ⟨(le_max_left _ _).trans hn₁,(le_max_left _ _).trans hn₂,hk _ hn₁,hk _ hn₂⟩

section Interior

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]

private theorem two_phase_slack (P : ProbDist (U × V)) {ρ θ : ℝ} (r : Rates)
    (hρ : 0 < ρ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (h₀₁ : r 0 = 0 ∨ r 0 < ρ*(θ*shannonEntropy P.fst + (1-θ)*mutualInfo P))
    (h₀₂ : r 0 = 0 ∨ r 0 < ρ*(θ*mutualInfo P + (1-θ)*shannonEntropy P.snd))
    (h₁ : r 1 = 0 ∨ r 1 < ρ*((1-θ)*(shannonEntropy P-shannonEntropy P.snd)))
    (h₂ : r 2 = 0 ∨ r 2 < ρ*(θ*(shannonEntropy P-shannonEntropy P.fst))) :
    ∃ δ > 0,
      (r 0 = 0 ∨ r 0 < ρ*(θ*(shannonEntropy P.fst-δ) + (1-θ)*(mutualInfo P-3*δ))) ∧
      (r 0 = 0 ∨ r 0 < ρ*(θ*(mutualInfo P-3*δ) + (1-θ)*(shannonEntropy P.snd-δ))) ∧
      (r 1 = 0 ∨ r 1 < ρ*((1-θ)*(shannonEntropy P-shannonEntropy P.snd-2*δ))) ∧
      (r 2 = 0 ∨ r 2 < ρ*(θ*(shannonEntropy P-shannonEntropy P.fst-2*δ))) := by
  let A := if r 0 = 0 then 1 else
    min (ρ*(θ*shannonEntropy P.fst + (1-θ)*mutualInfo P)-r 0)
        (ρ*(θ*mutualInfo P + (1-θ)*shannonEntropy P.snd)-r 0)
  let B := if r 1 = 0 then 1 else ρ*((1-θ)*(shannonEntropy P-shannonEntropy P.snd))-r 1
  let C := if r 2 = 0 then 1 else ρ*(θ*(shannonEntropy P-shannonEntropy P.fst))-r 2
  have hA : 0 < A := by
    dsimp only [A]
    split_ifs with h
    · norm_num
    · exact lt_min (sub_pos.mpr (h₀₁.resolve_left h)) (sub_pos.mpr (h₀₂.resolve_left h))
  have hB : 0 < B := by
    dsimp only [B]
    split_ifs with h
    · norm_num
    · exact sub_pos.mpr (h₁.resolve_left h)
  have hC : 0 < C := by
    dsimp only [C]
    split_ifs with h
    · norm_num
    · exact sub_pos.mpr (h₂.resolve_left h)
  let δ := min A (min B C) / (6*ρ)
  have hδ : 0 < δ := div_pos (lt_min hA (lt_min hB hC)) (by positivity)
  have he : 6*ρ*δ = min A (min B C) := mul_div_cancel₀ _ (by positivity)
  have ha : 6*ρ*δ ≤ A := he.trans_le (min_le_left _ _)
  have hb : 6*ρ*δ ≤ B := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc : 6*ρ*δ ≤ C := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hd : 0 < ρ*δ := mul_pos hρ hδ
  have hθ₁ := mul_nonneg hd.le hθ.1
  have hθ₂ := mul_nonneg hd.le (sub_nonneg.mpr hθ.2)
  refine ⟨δ,hδ,?_,?_,?_,?_⟩
  · by_cases hz : r 0 = 0
    · exact Or.inl hz
    right
    dsimp only [A] at ha
    rw [ite_eq_right hz] at ha
    linarith only [ha.trans (min_le_left _ _),hd,hθ₁]
  · by_cases hz : r 0 = 0
    · exact Or.inl hz
    right
    dsimp only [A] at ha
    rw [ite_eq_right hz] at ha
    linarith only [ha.trans (min_le_right _ _),hd,hθ₂]
  · by_cases hz : r 1 = 0
    · exact Or.inl hz
    right
    dsimp only [B] at hb
    rw [ite_eq_right hz] at hb
    linarith only [hb,hd,hθ₁]
  · by_cases hz : r 2 = 0
    · exact Or.inl hz
    right
    dsimp only [C] at hc
    rw [ite_eq_right hz] at hc
    linarith only [hc,hd,hθ₂]

set_option maxHeartbeats 1800000 in
/-- Strictly admissible common/private rates for the two-phase construction. -/
theorem two_phase_interior_achievable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {ρ θ : ℝ} (r : Rates)
    (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hBC : IsBcTransmissibleAtRatio P W ρ)
    (hr : ∀ j, 0 ≤ r j)
    (h₀₁ : r 0 = 0 ∨ r 0 < ρ*(θ*shannonEntropy P.fst + (1-θ)*mutualInfo P))
    (h₀₂ : r 0 = 0 ∨ r 0 < ρ*(θ*mutualInfo P + (1-θ)*shannonEntropy P.snd))
    (h₁ : r 1 = 0 ∨ r 1 < ρ*((1-θ)*(shannonEntropy P-shannonEntropy P.snd)))
    (h₂ : r 2 = 0 ∨ r 2 < ρ*(θ*(shannonEntropy P-shannonEntropy P.fst))) :
    IsCommonPrivateAchievable W r := by
  let hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le,hθ.2.le⟩
  obtain ⟨δ,hδ,h₀₁',h₀₂',h₁',h₂'⟩ := two_phase_slack P r hρ hθ' h₀₁ h₀₂ h₁ h₂
  refine ⟨hr,fun ε hε => ?_⟩
  have hε₈ : 0 < ε/8 := by positivity
  have hε₄ : 0 < ε/4 := by positivity
  obtain ⟨K,hK⟩ := joint_aep_prob_tendsto_one P hδ (show 0 < ε/16 by positivity)
  obtain ⟨B,hB⟩ := hBC.2 (ε/8) hε₈
  obtain ⟨L,hL⟩ := twoPhase_lengths_large hρ ⟨hθ.1,hθ.2⟩ B K
  obtain ⟨L₀,hL₀⟩ := phase_rpow_term_small hρ.le hθ' (hr 0) hε₈ h₀₁'
  obtain ⟨L₁,hL₁⟩ := phase_rpow_term_small hρ.le hθ' (hr 0) hε₈ h₀₂'
  have h₁'' : r 1 = 0 ∨ r 1 < ρ*(θ*0 + (1-θ)*(shannonEntropy P-shannonEntropy P.snd-2*δ)) := by
    simpa only [mul_zero,zero_add] using h₁'
  have h₂'' : r 2 = 0 ∨ r 2 < ρ*(θ*(shannonEntropy P-shannonEntropy P.fst-2*δ) + (1-θ)*0) := by
    simpa only [mul_zero,add_zero] using h₂'
  obtain ⟨L₂,hL₂⟩ := phase_rpow_term_small hρ.le hθ' (hr 1) (show 0 < (ε/4)^2 by positivity) h₁''
  obtain ⟨L₃,hL₃⟩ := phase_rpow_term_small hρ.le hθ' (hr 2) (show 0 < (ε/4)^2 by positivity) h₂''
  refine ⟨max L (max L₀ (max L₁ (max L₂ L₃))), fun n hn => ?_⟩
  have hnL := (le_max_left L _).trans hn
  have hnR := (le_max_right L _).trans hn
  have hnL₀ := (le_max_left L₀ _).trans hnR
  have hnR₀ := (le_max_right L₀ _).trans hnR
  have hnL₁ := (le_max_left L₁ _).trans hnR₀
  have hnR₁ := (le_max_right L₁ _).trans hnR₀
  have hnL₂ := (le_max_left L₂ L₃).trans hnR₁
  have hnL₃ := (le_max_right L₂ L₃).trans hnR₁
  let n₁ := firstPhaseLength θ n
  let n₂ := secondPhaseLength θ n
  let k₁ := ⌊ρ*(n₁ : ℝ)⌋₊
  let k₂ := ⌊ρ*(n₂ : ℝ)⌋₊
  obtain ⟨hn₁,hn₂,hk₁,hk₂⟩ := hL n hnL
  obtain ⟨enc₁,d₁₁,d₁₂,herr₁⟩ := hB n₁ hn₁
  obtain ⟨enc₂,d₂₁,d₂₂,herr₂⟩ := hB n₂ hn₂
  let M₀ := messageCount n (r 0)
  let M₁ := messageCount n (r 1)
  let M₂ := messageCount n (r 2)
  have hM (x : ℝ) : (messageCount n x) ≠ 0 := (Nat.zero_lt_one.trans_le (le_max_left 1 _)).ne'
  let : NeZero M₀ := ⟨hM (r 0)⟩
  let : NeZero M₁ := ⟨hM (r 1)⟩
  let : NeZero M₂ := ⟨hM (r 2)⟩
  obtain ⟨C,hC⟩ := exists_twoPhase_code (M₀ := M₀) (M₁ := M₁) (M₂ := M₂)
    P W δ enc₁ enc₂ d₁₁ d₁₂ d₂₁ d₂₂
  have ht₁ := hK k₁ hk₁
  have ht₂ := hK k₂ hk₂
  have hp₀ := hL₀ n hnL₀
  have hp₁ := hL₁ n hnL₁
  have hp : ((M₀ : ℝ)-1) * twoPhasePackingBound P k₁ k₂ δ ≤ ε/4 := by
    unfold twoPhasePackingBound
    change ((M₀ : ℝ)-1) * (2 : ℝ)^(-(k₁*(shannonEntropy P.fst-δ))-k₂*(mutualInfo P-3*δ)) ≤ ε/8 at hp₀
    change ((M₀ : ℝ)-1) * (2 : ℝ)^(-(k₁*(mutualInfo P-3*δ))-k₂*(shannonEntropy P.snd-δ)) ≤ ε/8 at hp₁
    rw [show -(k₂*(shannonEntropy P.snd-δ)) - k₁*(mutualInfo P-3*δ) =
      -(k₁*(mutualInfo P-3*δ)) - k₂*(shannonEntropy P.snd-δ) by ring]
    linarith only [hp₀,hp₁]
  have hhash₁ := Real.sqrt_le_sqrt (hL₂ n hnL₂)
  have hhash₂ := Real.sqrt_le_sqrt (hL₃ n hnL₃)
  simp only [mul_zero,neg_zero,zero_sub,sub_zero,Real.sqrt_sq hε₄.le] at hhash₁ hhash₂
  change Real.sqrt (((M₁ : ℝ)-1) * (2 : ℝ)^(-(k₂*(shannonEntropy P-shannonEntropy P.snd-2*δ)))) ≤ ε/4 at hhash₁
  change Real.sqrt (((M₂ : ℝ)-1) * (2 : ℝ)^(-(k₁*(shannonEntropy P-shannonEntropy P.fst-2*δ)))) ≤ ε/4 at hhash₂
  have hC' : C.averageError ≤ ε := by
    change bcJsccError P W k₁ n₁ enc₁ d₁₁ d₁₂ ≤ ε/8 at herr₁
    change bcJsccError P W k₂ n₂ enc₂ d₂₁ d₂₂ ≤ ε/8 at herr₂
    linarith only [hC,herr₁,herr₂,ht₁,ht₂,hp,hhash₁,hhash₂]
  change ∃ C : CommonPrivateCode W n M₀ M₁ M₂, C.averageError ≤ ε
  rw [← phase_lengths_sum hθ.2.le n]
  exact ⟨C,hC'⟩

end Interior

section ClosedRegion

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] [Nonempty X]

set_option maxHeartbeats 1600000 in
/-- Lemma 1(b), including both endpoints of the phase fraction and all
zero-entropy or zero-rate coordinates. -/
theorem two_phase_ratePoint_mem_capacity (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let ρ := optimalBcTransmissionRatio P W
    let i := mutualInfo P
    let a := shannonEntropy P - shannonEntropy P.snd
    let b := shannonEntropy P - shannonEntropy P.fst
    ρ • twoPhasePoint i a b θ ∈ commonPrivateCapacity W := by
  intro ρ I a b
  have hi : 0 ≤ I := mutualInfo_nonneg P
  have ha : 0 ≤ a := condEntropy_nonneg P
  have hb : 0 ≤ b := by
    have h := condEntropy_nonneg (P.map Prod.swap)
    simpa only [condEntropy, shannonEntropy_swap, snd_map_swap] using h
  have h₁ : shannonEntropy P.fst = I+a := by dsimp only [I,a]; unfold mutualInfo; ring
  have h₂ : shannonEntropy P.snd = I+b := by dsimp only [I,b]; unfold mutualInfo; ring
  have hs : shannonEntropy P = I+a+b := by dsimp only [I,a,b]; unfold mutualInfo; ring
  have hzero : rates 0 0 0 = (0 : Rates) := by funext j; fin_cases j <;> rfl
  by_cases hp : shannonEntropy P = 0
  · have hi' : I = 0 := by linarith
    have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simpa [hi',ha',hb',twoPhasePoint,hzero] using zero_mem_commonPrivateCapacity W
  have hp' : 0 < shannonEntropy P := lt_of_le_of_ne (shannonEntropy_nonneg _) (Ne.symm hp)
  have hset : {s : ℝ | IsBcTransmissibleAtRatio P W s}.Nonempty := ⟨0,zero_transmissible P W⟩
  have hbd := bcTransmissibleRates_bddAbove P W hp'
  have hρ : 0 ≤ ρ := le_csSup hbd (zero_transmissible P W)
  rcases eq_or_lt_of_le hρ with hρz | hρp
  · rw [← hρz, zero_smul]
    exact zero_mem_commonPrivateCapacity W
  let F (t : ℝ) := ρ • twoPhasePoint I a b t
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp only [F,twoPhasePoint,rates,Pi.smul_apply] <;> fun_prop
  have ht : θ ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hθ
  have hf := mem_closure_image hF.continuousAt ht
  refine closure_minimal ?_ isClosed_closure hf
  rintro _ ⟨t,ht,rfl⟩
  let x := twoPhasePoint I a b t
  have hx (j : Fin 3) : 0 ≤ x j := by
    fin_cases j <;> simp [x,twoPhasePoint,rates]
    · exact add_nonneg hi (le_min (mul_nonneg ht.1.le ha) (mul_nonneg (sub_nonneg.mpr ht.2.le) hb))
    · exact mul_nonneg (sub_nonneg.mpr ht.2.le) ha
    · exact mul_nonneg ht.1.le hb
  have hx₀₁ : x 0 ≤ t*shannonEntropy P.fst + (1-t)*I := by
    rw [h₁]
    change I + min (t*a) ((1-t)*b) ≤ _
    linarith only [min_le_left (t*a) ((1-t)*b)]
  have hx₀₂ : x 0 ≤ t*I + (1-t)*shannonEntropy P.snd := by
    rw [h₂]
    change I + min (t*a) ((1-t)*b) ≤ _
    linarith only [min_le_right (t*a) ((1-t)*b)]
  let G (s : ℝ) := s • x
  have hG : Continuous G := continuous_id.smul continuous_const
  have hg : ρ ∈ closure (Set.Ioo (0 : ℝ) ρ) := by
    rw [closure_Ioo hρp.ne]
    exact ⟨hρ,le_rfl⟩
  have hs' := mem_closure_image hG.continuousAt hg
  change G ρ ∈ closure {r | IsCommonPrivateAchievable W r}
  refine closure_mono ?_ hs'
  rintro _ ⟨s,⟨hs₀,hsρ⟩,rfl⟩
  obtain ⟨ρ',hBC,htρ⟩ := exists_lt_of_lt_csSup hset hsρ
  have hρ' : 0 < ρ' := hs₀.trans htρ
  have hsmall (j : Fin 3) (H : ℝ) (hH : x j ≤ H) : s*x j = 0 ∨ s*x j < ρ'*H := by
    rcases eq_or_lt_of_le (hx j) with h | h
    · exact Or.inl (by simp [← h])
    · exact Or.inr ((mul_lt_mul_of_pos_right htρ h).trans_le
        (mul_le_mul_of_nonneg_left hH hρ'.le))
  exact two_phase_interior_achievable P W (G s) hρ' ht hBC
    (fun j => mul_nonneg hs₀.le (hx j)) (hsmall 0 _ hx₀₁) (hsmall 0 _ hx₀₂)
    (hsmall 1 _ le_rfl) (hsmall 2 _ le_rfl)

/-- Both clauses of Lemma 1 expressed in the operational rate interface used
by the two universal lower-bound strategies. -/
theorem operational_extractedRates (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) :
    ExtractedRates (commonPrivateCapacity W) (optimalBcTransmissionRatio P W)
      (mutualInfo P) (shannonEntropy P - shannonEntropy P.snd)
      (shannonEntropy P - shannonEntropy P.fst) := by
  constructor
  · intro r₁ r₂ h₁ h₂ h₁' h₂' hs
    have ha : mutualInfo P + (shannonEntropy P-shannonEntropy P.snd) = shannonEntropy P.fst := by
      unfold mutualInfo
      ring
    have hb : mutualInfo P + (shannonEntropy P-shannonEntropy P.fst) = shannonEntropy P.snd := by
      unfold mutualInfo
      ring
    have he : mutualInfo P + (shannonEntropy P-shannonEntropy P.snd) +
        (shannonEntropy P-shannonEntropy P.fst) = shannonEntropy P := by
      unfold mutualInfo
      ring
    have h := private_rates_mem_capacity P W h₁ h₂ (ha ▸ h₁') (hb ▸ h₂') (he ▸ hs)
    convert h using 1
    funext j
    fin_cases j <;> simp [rates]
  · intro θ hθ
    exact two_phase_ratePoint_mem_capacity P W hθ

/-- Theorem 1's general operational lower bound from the two strategies. -/
theorem operational_trivial_separation_lower [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hH : 0 < shannonEntropy P) (hρ : 0 < optimalBcTransmissionRatio P W) :
    let i := mutualInfo P
    let a := shannonEntropy P - shannonEntropy P.snd
    let b := shannonEntropy P - shannonEntropy P.fst
    max (privateFactor i a b) (jointFactor i a b) ≤
      trivialSeparationRatio P W / optimalBcTransmissionRatio P W := by
  intro i a b
  have hs : shannonEntropy P = i+a+b := by dsimp only [i,a,b]; unfold mutualInfo; ring
  have h₁ : shannonEntropy P.fst = i+a := by dsimp only [i,a]; unfold mutualInfo; ring
  have h₂ : shannonEntropy P.snd = i+b := by dsimp only [i,b]; unfold mutualInfo; ring
  have ha : 0 ≤ a := condEntropy_nonneg P
  have hb : 0 ≤ b := by
    have h := condEntropy_nonneg (P.map Prod.swap)
    simpa only [condEntropy, shannonEntropy_swap, snd_map_swap] using h
  have hbounded : BddAbove (feasibleRatios (trivialSplitRegion P) (commonPrivateCapacity W)) :=
    (separationRatios_bddAbove P W hH).mono
      (fun ρ hρ' => by
        obtain ⟨hρ',r,hr,hc⟩ := hρ'
        exact ⟨hρ',r,trivialSplitRegion_subset_grayWynerRegion P hr,hc⟩)
  exact trivialSeparationRatio_ge_of_extracted P W hρ (mutualInfo_nonneg P) ha hb (hs ▸ hH)
    h₁ h₂ hs (operational_extractedRates P W) hbounded

variable [Nonempty Y₁] [Nonempty Y₂]

/-- Theorem 1's exact operational separation comparison. -/
theorem operational_separation_lower (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hH : 0 < shannonEntropy P) (hρ : 0 < optimalBcTransmissionRatio P W) :
    let i := mutualInfo P
    let a := shannonEntropy P - shannonEntropy P.snd
    let b := shannonEntropy P - shannonEntropy P.fst
    max (privateFactor i a b) (jointFactor i a b) ≤
        trivialSeparationRatio P W / optimalBcTransmissionRatio P W ∧
      trivialSeparationRatio P W / optimalBcTransmissionRatio P W ≤
        separationRatio P W / optimalBcTransmissionRatio P W ∧
      separationRatio P W / optimalBcTransmissionRatio P W ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := separation_operational_order_verified P W hH
  exact ⟨operational_trivial_separation_lower P W hH hρ,
    div_le_div_of_nonneg_right h₁ hρ.le, (div_le_one hρ).mpr h₂⟩

/-- Theorem 1(1), the operational equal-marginal separation curve. -/
theorem operational_equalMarginal_lower (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hH : 0 < shannonEntropy P) (hρ : 0 < optimalBcTransmissionRatio P W)
    (hh : 0 < shannonEntropy P.fst) (he : shannonEntropy P.fst = shannonEntropy P.snd) :
    let t := shannonEntropy P / shannonEntropy P.fst
    separationCurve t ≤ trivialSeparationRatio P W / optimalBcTransmissionRatio P W ∧
      trivialSeparationRatio P W / optimalBcTransmissionRatio P W ≤
        separationRatio P W / optimalBcTransmissionRatio P W := by
  intro t
  let h := shannonEntropy P.fst
  have hth : t*h = shannonEntropy P := div_mul_cancel₀ _ hh.ne'
  have ha : 0 ≤ shannonEntropy P - shannonEntropy P.snd := condEntropy_nonneg P
  have hi := mutualInfo_nonneg P
  have ht : t ∈ Set.Icc (1 : ℝ) 2 := by
    constructor
    · exact (le_div_iff₀ hh).mpr (by linarith)
    · apply (div_le_iff₀ hh).mpr
      unfold mutualInfo at hi
      linarith
  have hi' : mutualInfo P = (2-t)*h := by
    unfold mutualInfo
    rw [← he]
    change h+h-shannonEntropy P = _
    linarith only [hth]
  have ha' : shannonEntropy P - shannonEntropy P.snd = (t-1)*h := by
    rw [← he]
    change shannonEntropy P - h = _
    linarith only [hth]
  have hb' : shannonEntropy P - shannonEntropy P.fst = (t-1)*h := by
    change shannonEntropy P - h = _
    linarith only [hth]
  have hr := operational_separation_lower P W hH hρ
  have hr₀ := hr.1
  change max (privateFactor (mutualInfo P) (shannonEntropy P-shannonEntropy P.snd)
      (shannonEntropy P-shannonEntropy P.fst)) (jointFactor (mutualInfo P)
      (shannonEntropy P-shannonEntropy P.snd) (shannonEntropy P-shannonEntropy P.fst)) ≤ _ at hr₀
  rw [hi',ha',hb',equalMarginalFactors (h := h) hh ht] at hr₀
  exact ⟨hr₀,hr.2.1⟩

/-- Theorem 1(2), the universal guarantees and their reciprocal bound. -/
theorem operational_universal_separation_lower (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hH : 0 < shannonEntropy P) (hρ : 0 < optimalBcTransmissionRatio P W) :
    separationConstant ≤ trivialSeparationRatio P W / optimalBcTransmissionRatio P W ∧
      separationConstant ≤ separationRatio P W / optimalBcTransmissionRatio P W ∧
      optimalBcTransmissionRatio P W / separationRatio P W ≤ (6+2*Real.sqrt 2)/7 := by
  have ha : 0 ≤ shannonEntropy P - shannonEntropy P.snd := condEntropy_nonneg P
  have hb : 0 ≤ shannonEntropy P - shannonEntropy P.fst := by
    simpa only [condEntropy, shannonEntropy_swap, snd_map_swap] using condEntropy_nonneg (P.map Prod.swap)
  have hsum : mutualInfo P + (shannonEntropy P - shannonEntropy P.snd) +
      (shannonEntropy P - shannonEntropy P.fst) = shannonEntropy P := by unfold mutualInfo; ring
  have hp : 0 < mutualInfo P + (shannonEntropy P - shannonEntropy P.snd) +
      (shannonEntropy P - shannonEntropy P.fst) := by rwa [hsum]
  have h := separationConstant_le_max (mutualInfo_nonneg P) ha hb hp
  have hl := operational_separation_lower P W hH hρ
  have ht := h.1.trans hl.1
  have hs := ht.trans hl.2.1
  refine ⟨ht,hs,?_⟩
  have hprod := (le_div_iff₀ hρ).mp hs
  have hsep : 0 < separationRatio P W := (mul_pos separationConstant_pos hρ).trans_le hprod
  rw [← inv_separationConstant]
  apply (div_le_iff₀ hsep).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ separationConstant_pos).mpr (by simpa only [mul_comm] using hprod)

end ClosedRegion

/-- Theorem 1(3), the actual operational ratio converges to one under either
entropy condition, including families with varying finite alphabets. -/
theorem operational_separation_tendsto_one {ι : Type*} {l : Filter ι}
    (U V X Y₁ Y₂ : ι → Type*)
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)] [∀ n, Fintype (X n)]
    [∀ n, Fintype (Y₁ n)] [∀ n, Fintype (Y₂ n)]
    [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    [∀ n, Nonempty (U n)] [∀ n, Nonempty (V n)] [∀ n, Nonempty (X n)]
    [∀ n, Nonempty (Y₁ n)] [∀ n, Nonempty (Y₂ n)]
    (P : ∀ n, ProbDist (U n × V n)) (W : ∀ n, BroadcastChannel (X n) (Y₁ n) (Y₂ n))
    (hH : ∀ n, 0 < shannonEntropy (P n)) (hρ : ∀ n, 0 < optimalBcTransmissionRatio (P n) (W n))
    (h : Tendsto (fun n => mutualInfo (P n) /
        (shannonEntropy (P n).fst + shannonEntropy (P n).snd)) l (𝓝 0) ∨
      Tendsto (fun n => min ((shannonEntropy (P n) - shannonEntropy (P n).snd) / shannonEntropy (P n).fst)
        ((shannonEntropy (P n) - shannonEntropy (P n).fst) / shannonEntropy (P n).snd)) l (𝓝 0)) :
    Tendsto (fun n => separationRatio (P n) (W n) / optimalBcTransmissionRatio (P n) (W n)) l (𝓝 1) := by
  let i (n : ι) := mutualInfo (P n)
  let a (n : ι) := shannonEntropy (P n)-shannonEntropy (P n).snd
  let b (n : ι) := shannonEntropy (P n)-shannonEntropy (P n).fst
  let R (n : ι) := separationRatio (P n) (W n) / optimalBcTransmissionRatio (P n) (W n)
  have h₁ (n : ι) : i n + a n = shannonEntropy (P n).fst := by
    dsimp only [i,a]
    unfold mutualInfo
    ring
  have h₂ (n : ι) : i n + b n = shannonEntropy (P n).snd := by
    dsimp only [i,b]
    unfold mutualInfo
    ring
  have hi (n : ι) : 0 ≤ i n := mutualInfo_nonneg (P n)
  have ha (n : ι) : 0 ≤ a n := condEntropy_nonneg (P n)
  have hb (n : ι) : 0 ≤ b n := by
    simpa only [b, condEntropy, shannonEntropy_swap, snd_map_swap] using
      condEntropy_nonneg ((P n).map Prod.swap)
  have hupper (n : ι) : R n ≤ 1 := (operational_separation_lower (P n) (W n) (hH n) (hρ n)).2.2
  have hlower (n : ι) : max (privateFactor (i n) (a n) (b n)) (jointFactor (i n) (a n) (b n)) ≤ R n := by
    have h := operational_separation_lower (P n) (W n) (hH n) (hρ n)
    exact h.1.trans h.2.1
  rcases h with h | h
  · have he (n : ι) : 2*i n + a n + b n = shannonEntropy (P n).fst + shannonEntropy (P n).snd := by
      linarith only [h₁ n,h₂ n]
    have hd (n : ι) : 2*i n + a n + b n ≠ 0 := by
      rw [he]
      have hmi := mutualInfo_nonneg (P n)
      unfold mutualInfo at hmi
      exact (show 0 < shannonEntropy (P n).fst + shannonEntropy (P n).snd by linarith [hH n]).ne'
    exact tendsto_one_of_mutualInformation hd hupper
      (fun n => (le_max_left _ _).trans (hlower n)) (by simpa only [he,i] using h)
  · exact tendsto_one_of_conditionalEntropy hi ha hb hupper
      (fun n => (le_max_right _ _).trans (hlower n)) (by simpa only [h₁,h₂,a,b] using h)

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
