import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricEqualization
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.CapacityTimeSharing
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.TwoPhaseOperational

/-! Matching the asymmetric LP demands to the operational common/private region. -/

open InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

/-- The coefficients of the twelve-variable LP for the actual source. -/
noncomputable def sourceLpEntropies {U V : Type*} [Fintype U] [Fintype V] (P : ProbDist (U × V)) : LPEntropies :=
  ⟨shannonEntropy P.fst, shannonEntropy P.snd, shannonEntropy P⟩

/-- The common/private point produced by the three common-bearing phases. -/
noncomputable def threePhasePoint (h : LPEntropies) (θ₁ θ₂ θ₃ : ℝ) : Rates :=
  rates (min (θ₁*h.h₁+θ₂*h.i+θ₃*h.h₁) (θ₁*h.i+θ₂*h.h₂+θ₃*h.h₂)) (θ₂*h.a) (θ₁*h.b)

section Source

variable {U V : Type*} [Fintype U] [Fintype V]

private noncomputable def fourSourceVertices (P : ProbDist (U × V)) (j : Fin 4) : Rates :=
  ![trivialVertices P 0, trivialVertices P 1, trivialVertices P 2, rates (shannonEntropy P) 0 0] j

private theorem fourSourceVertices_mem (P : ProbDist (U × V)) (j : Fin 4) :
    fourSourceVertices P j ∈ grayWynerRegion P := by
  fin_cases j
  · exact trivialSplitRegion_subset_grayWynerRegion P (trivialVertex_mem_trivialSplitRegion P 0)
  · exact trivialSplitRegion_subset_grayWynerRegion P (trivialVertex_mem_trivialSplitRegion P 1)
  · exact trivialSplitRegion_subset_grayWynerRegion P (trivialVertex_mem_trivialSplitRegion P 2)
  · exact allCommon_mem_grayWynerRegion P

private theorem exists_four_split (P : ProbDist (U × V)) (ν : Fin 4 → ℝ)
    (hw : ∀ j, 0 ≤ ν j) (hν : 0 < lpObjective ν) :
    let h := sourceLpEntropies P
    ∃ r ∈ grayWynerRegion P,
      lpObjective ν • r = rates (lpDemand0 h ν) (lpDemand1 h ν) (lpDemand2 h ν) := by
  intro h
  let v := lpObjective ν
  let ω (j : Fin 4) : ℝ := ν j / v
  let r : Rates := ∑ j, ω j • fourSourceVertices P j
  have hw₁ : ∑ j, ω j = 1 := by
    simp only [ω, ← Finset.sum_div, Fin.sum_univ_four, show ν 0+ν 1+ν 2+ν 3 = v from rfl]
    exact div_self hν.ne'
  have hc : Convex ℝ (grayWynerRegion P) := (convex_convexHull ℝ _).closure
  refine ⟨r, hc.sum_mem (fun j _ => div_nonneg (hw j) hν.le) hw₁ (fun j _ => fourSourceVertices_mem P j), ?_⟩
  have he : v • r = ∑ j, ν j • fourSourceVertices P j := by
    rw [show r = ∑ j, ω j • fourSourceVertices P j from rfl, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, show v * ω j = ν j by dsimp [ω]; rw [mul_comm, div_mul_cancel₀ _ hν.ne']]
  rw [he]
  ext j
  fin_cases j <;> simp [Fin.sum_univ_four, fourSourceVertices, trivialVertices, h, sourceLpEntropies,
    lpDemand0, lpDemand1, lpDemand2, LPEntropies.a, LPEntropies.b, rates]

end Source

section Operational

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]

omit [Nonempty Y₁] [Nonempty Y₂] in
private theorem commonPrivateCapacity_scaled_demands (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hh : (sourceLpEntropies P).InOpenCone) (hρ : 0 < optimalBcTransmissionRatio P W)
    {ν μ : Fin 4 → ℝ} {s₁ s₂ p₁ p₂ : ℝ} (hf : KappaFeasible (sourceLpEntropies P) ν μ s₁ s₂ p₁ p₂)
    (hphase : 0 < 1-μ 0 → optimalBcTransmissionRatio P W •
      threePhasePoint (sourceLpEntropies P) (μ 1/(1-μ 0)) (μ 2/(1-μ 0)) (μ 3/(1-μ 0)) ∈ commonPrivateCapacity W) :
    let h := sourceLpEntropies P
    optimalBcTransmissionRatio P W • rates (lpDemand0 h ν) (lpDemand1 h ν) (lpDemand2 h ν) ∈
      commonPrivateCapacity W := by
  intro h
  let ρ := optimalBcTransmissionRatio P W
  let ω := 1-μ 0
  let D₀ := lpDemand0 h ν
  let D₁ := lpDemand1 h ν
  let D₂ := lpDemand2 h ν
  have hμ := hf.fractions.1
  have hh₁ := h.h₁_pos hh
  have hh₂ := h.h₂_pos hh
  have hh₁₂ := h.h₁₂_pos hh
  have hsum := hf.fractions.2
  unfold lpObjective at hsum
  have hω : 0 ≤ ω := by dsimp [ω]; linarith [hμ 1,hμ 2,hμ 3]
  have hμ₀ : μ 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hμ 0,by dsimp [ω] at hω; linarith⟩
  have hp₀ : μ 0 * (p₁/μ 0) = p₁ ∧ μ 0 * (p₂/μ 0) = p₂ := by
    by_cases hz : μ 0 = 0
    · have hp₁ := hf.hash1
      have hp₂ := hf.hash2
      rw [hz,zero_mul] at hp₁ hp₂
      simp [hz,le_antisymm hp₁ hf.private1_nonneg,le_antisymm hp₂ hf.private2_nonneg]
    · exact ⟨by rw [mul_comm,div_mul_cancel₀ _ hz], by rw [mul_comm,div_mul_cancel₀ _ hz]⟩
  have hc₁ : p₁ / μ 0 ≤ h.h₁ := by
    rcases hμ₀.1.eq_or_lt with he|he
    · rw [← he,div_zero]; exact hh₁.le
    · exact (div_le_iff₀ he).mpr (by simpa only [mul_comm] using hf.hash1)
  have hc₂ : p₂ / μ 0 ≤ h.h₂ := by
    rcases hμ₀.1.eq_or_lt with he|he
    · rw [← he,div_zero]; exact hh₂.le
    · exact (div_le_iff₀ he).mpr (by simpa only [mul_comm] using hf.hash2)
  have hc₁₂ : p₁/μ 0+p₂/μ 0 ≤ h.h₁₂ := by
    rcases hμ₀.1.eq_or_lt with he|he
    · rw [← he,div_zero,div_zero,add_zero]; exact hh₁₂.le
    · rw [← add_div]
      exact (div_le_iff₀ he).mpr (by simpa only [mul_comm] using hf.hashSum)
  have hpriv : rates 0 (ρ*(p₁/μ 0)) (ρ*(p₂/μ 0)) ∈ commonPrivateCapacity W :=
    private_rates_mem_capacity P W (div_nonneg hf.private1_nonneg hμ₀.1)
      (div_nonneg hf.private2_nonneg hμ₀.1) hc₁ hc₂ hc₁₂
  have hcommon : ρ • threePhasePoint h (μ 1/ω) (μ 2/ω) (μ 3/ω) ∈ commonPrivateCapacity W := by
    rcases hω.eq_or_lt with he | he
    · have h0 : rates 0 0 0 = (0 : Rates) := by funext j; fin_cases j <;> rfl
      simpa [← he,threePhasePoint,h0] using zero_mem_commonPrivateCapacity W
    · exact hphase he
  have hm := commonPrivateCapacity_timeSharing hμ₀ hpriv hcommon
  change μ 0 • rates 0 (ρ*(p₁/μ 0)) (ρ*(p₂/μ 0)) +
    ω • (ρ • threePhasePoint h (μ 1/ω) (μ 2/ω) (μ 3/ω)) ∈ commonPrivateCapacity W at hm
  have he (j : Fin 4) (hj : j ≠ 0) : ω*(μ j/ω) = μ j := by
    by_cases hz : ω = 0
    · rw [hz,zero_mul]
      have hsum' : μ 1+μ 2+μ 3 = 0 := by dsimp [ω] at hz; linarith
      fin_cases j <;> simp_all <;> linarith [hμ 1,hμ 2,hμ 3]
    · rw [mul_comm,div_mul_cancel₀ _ hz]
  have hM := lpReceivers_eq_phase (h := h) hf.fractions
  have hrates : μ 0 • rates 0 (ρ*(p₁/μ 0)) (ρ*(p₂/μ 0)) +
      ω • (ρ • threePhasePoint h (μ 1/ω) (μ 2/ω) (μ 3/ω)) =
      rates (ρ * min (lpReceiver1 h μ) (lpReceiver2 h μ))
        (ρ*(p₁+μ 2*h.a)) (ρ*(p₂+μ 1*h.b)) := by
    funext j
    fin_cases j
    · change μ 0 * 0 + ω * (ρ * min _ _) = ρ * min _ _
      rw [mul_zero,zero_add, mul_left_comm, mul_min_of_nonneg _ _ hω]
      rw [show ω*(μ 1 / ω*h.h₁+μ 2/ω*h.i+μ 3/ω*h.h₁) = lpReceiver1 h μ by
        rw [hM.1]; calc
          _ = (ω*(μ 1/ω))*h.h₁+(ω*(μ 2/ω))*h.i+(ω*(μ 3/ω))*h.h₁ := by ring
          _ = _ := by rw [he 1 (by decide),he 2 (by decide),he 3 (by decide)]]
      rw [show ω*(μ 1 / ω*h.i+μ 2/ω*h.h₂+μ 3/ω*h.h₂) = lpReceiver2 h μ by
        rw [hM.2]; calc
          _ = (ω*(μ 1/ω))*h.i+(ω*(μ 2/ω))*h.h₂+(ω*(μ 3/ω))*h.h₂ := by ring
          _ = _ := by rw [he 1 (by decide),he 2 (by decide),he 3 (by decide)]]
    · change μ 0 * (ρ * (p₁/μ 0)) + ω * (ρ * ((μ 2/ω)*h.a)) = _
      calc
        _ = ρ*(μ 0*(p₁/μ 0)+(ω*(μ 2/ω))*h.a) := by ring
        _ = _ := by rw [hp₀.1,he 2 (by decide)]; rfl
    · change μ 0 * (ρ * (p₂/μ 0)) + ω * (ρ * ((μ 1/ω)*h.b)) = _
      calc
        _ = ρ*(μ 0*(p₂/μ 0)+(ω*(μ 1/ω))*h.b) := by ring
        _ = _ := by rw [hp₀.2,he 1 (by decide)]; rfl
  rw [hrates] at hm
  have hD₀ : 0 ≤ D₀ := by
    unfold D₀ lpDemand0
    exact add_nonneg (add_nonneg (mul_nonneg (hf.weight_nonneg 1) hh₁.le)
      (mul_nonneg (hf.weight_nonneg 2) hh₂.le)) (mul_nonneg (hf.weight_nonneg 3) hh₁₂.le)
  have hD₁ : 0 ≤ D₁ := add_nonneg (mul_nonneg (hf.weight_nonneg 0) hh₁.le)
    (mul_nonneg (hf.weight_nonneg 2) hh.1.le)
  have hD₂ : 0 ≤ D₂ := add_nonneg (mul_nonneg (hf.weight_nonneg 0) hh₂.le)
    (mul_nonneg (hf.weight_nonneg 1) hh.2.1.le)
  have hn₁ : 0 ≤ p₁+μ 2*h.a := add_nonneg hf.private1_nonneg (mul_nonneg (hμ 2) hh.1.le)
  have hn₂ : 0 ≤ p₂+μ 1*h.b := add_nonneg hf.private2_nonneg (mul_nonneg (hμ 1) hh.2.1.le)
  have hdown : rates (ρ*(D₀+s₁+s₂)) (ρ*(p₁+μ 2*h.a)) (ρ*(p₂+μ 1*h.b)) ∈ commonPrivateCapacity W := by
    apply commonPrivateCapacity_downward hm
    · intro j
      fin_cases j
      · exact mul_nonneg hρ.le (add_nonneg (add_nonneg hD₀ hf.split1_nonneg) hf.split2_nonneg)
      · exact mul_nonneg hρ.le hn₁
      · exact mul_nonneg hρ.le hn₂
    · intro j
      fin_cases j
      · exact mul_le_mul_of_nonneg_left (le_min hf.common1 hf.common2) hρ.le
      · exact le_rfl
      · exact le_rfl
  have hs₁ : 0 ≤ ρ*s₁ := mul_nonneg hρ.le hf.split1_nonneg
  have hs₂ : 0 ≤ ρ*s₂ := mul_nonneg hρ.le hf.split2_nonneg
  have hs : ρ*s₁+ρ*s₂ ≤ ρ*(D₀+s₁+s₂) := by nlinarith only [mul_nonneg hρ.le hD₀]
  have ht := commonPrivateCapacity_rateSplit hs₁ hs₂ hs hdown
  apply commonPrivateCapacity_downward ht
  · intro j
    fin_cases j
    · exact mul_nonneg hρ.le hD₀
    · exact mul_nonneg hρ.le hD₁
    · exact mul_nonneg hρ.le hD₂
  · intro j
    fin_cases j
    · change ρ*D₀ ≤ ρ*(D₀+s₁+s₂)-ρ*s₁-ρ*s₂
      linarith
    · change ρ*D₁ ≤ ρ*s₁+ρ*(p₁+μ 2*h.a)
      nlinarith only [mul_le_mul_of_nonneg_left hf.private1 hρ.le]
    · change ρ*D₂ ≤ ρ*s₂+ρ*(p₂+μ 1*h.b)
      nlinarith only [mul_le_mul_of_nonneg_left hf.private2 hρ.le]

private theorem asymmetric_lp_objective_le_of_phase (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hh : (sourceLpEntropies P).InOpenCone) (hρ : 0 < optimalBcTransmissionRatio P W)
    {ν μ : Fin 4 → ℝ} {s₁ s₂ p₁ p₂ : ℝ} (hf : KappaFeasible (sourceLpEntropies P) ν μ s₁ s₂ p₁ p₂)
    (hphase : 0 < 1-μ 0 → optimalBcTransmissionRatio P W •
      threePhasePoint (sourceLpEntropies P) (μ 1/(1-μ 0)) (μ 2/(1-μ 0)) (μ 3/(1-μ 0)) ∈ commonPrivateCapacity W) :
    lpObjective ν ≤ separationRatio P W / optimalBcTransmissionRatio P W := by
  have hHp : 0 < shannonEntropy P := LPEntropies.h₁₂_pos hh
  have hb := separationRatios_bddAbove P W hHp
  apply (le_div_iff₀ hρ).mpr
  have hn : 0 ≤ lpObjective ν := by
    unfold lpObjective
    exact add_nonneg (add_nonneg (add_nonneg (hf.weight_nonneg 0) (hf.weight_nonneg 1))
      (hf.weight_nonneg 2)) (hf.weight_nonneg 3)
  rcases hn.eq_or_lt with h0 | hv
  · rw [← h0,zero_mul]
    exact le_csSup hb ⟨le_rfl,trivialVertices P 0,trivialSplitRegion_subset_grayWynerRegion P
      (trivialVertex_mem_trivialSplitRegion P 0),by simpa using zero_mem_commonPrivateCapacity W⟩
  · obtain ⟨r,hr,he⟩ := exists_four_split P ν hf.weight_nonneg hv
    apply le_csSup hb
    refine ⟨mul_nonneg hv.le hρ.le,r,hr,?_⟩
    have hcap := commonPrivateCapacity_scaled_demands P W hh hρ hf hphase
    rw [mul_comm,← smul_smul,he]
    exact hcap

/-- Every feasible LP objective with no third common-bearing block is achievable.
This includes arbitrary nonnegative common-to-private splits and all four
Gray–Wyner auxiliary profiles. -/
theorem asymmetric_lp_twoPhase_operational_lower (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hh : (sourceLpEntropies P).InOpenCone) (hρ : 0 < optimalBcTransmissionRatio P W)
    {ν μ : Fin 4 → ℝ} {s₁ s₂ p₁ p₂ : ℝ} (hf : KappaFeasible (sourceLpEntropies P) ν μ s₁ s₂ p₁ p₂)
    (hμ₃ : μ 3 = 0) : lpObjective ν ≤ separationRatio P W / optimalBcTransmissionRatio P W := by
  apply asymmetric_lp_objective_le_of_phase P W hh hρ hf
  intro hω
  let h := sourceLpEntropies P
  let θ := μ 1/(1-μ 0)
  have hsum := hf.fractions.2
  unfold lpObjective at hsum
  have hμ := hf.fractions.1
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hμ 1) hω.le, (div_le_one hω).mpr (by linarith [hμ 2])⟩
  have hother : μ 2/(1-μ 0) = 1-θ := by dsimp [θ]; field_simp [hω.ne']; linarith
  have h₁ : h.h₁ = h.i+h.a := by unfold LPEntropies.i LPEntropies.a; ring
  have h₂ : h.h₂ = h.i+h.b := by unfold LPEntropies.i LPEntropies.b; ring
  have he : threePhasePoint h θ (1-θ) 0 = twoPhasePoint h.i h.a h.b θ := by
    unfold threePhasePoint twoPhasePoint
    simp only [zero_mul,add_zero]
    congr 1
    rw [show θ*h.h₁+(1-θ)*h.i = θ*h.a+h.i by rw [h₁]; ring,
      show θ*h.i+(1-θ)*h.h₂ = (1-θ)*h.b+h.i by rw [h₂]; ring, min_add_add_right]
    ring
  change optimalBcTransmissionRatio P W • threePhasePoint h θ (μ 2/(1-μ 0)) (μ 3/(1-μ 0)) ∈ _
  rw [hother,hμ₃,zero_div,he]
  exact two_phase_ratePoint_mem_capacity P W hθ

/-- The LP-to-operational implication for Theorem 4(1), retaining precisely the
three common-bearing phase construction as an explicit hypothesis. -/
theorem asymmetric_lp_operational_lower_of_threePhase (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hh : (sourceLpEntropies P).InOpenCone) (hρ : 0 < optimalBcTransmissionRatio P W)
    (hthree : ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α+β+γ = 1 →
      optimalBcTransmissionRatio P W • threePhasePoint (sourceLpEntropies P) α β γ ∈ commonPrivateCapacity W) :
    kappaLP (sourceLpEntropies P) ≤ separationRatio P W / optimalBcTransmissionRatio P W := by
  obtain ⟨ν,μ,s₁,s₂,p₁,p₂,hf,he⟩ := (asymmetricLp_attained hh).1.1
  rw [he]
  apply asymmetric_lp_objective_le_of_phase P W hh hρ hf
  intro hω
  have hμ := hf.fractions.1
  have hsum := hf.fractions.2
  unfold lpObjective at hsum
  apply hthree _ _ _ (div_nonneg (hμ 1) hω.le) (div_nonneg (hμ 2) hω.le) (div_nonneg (hμ 3) hω.le)
  rw [← add_div,← add_div,div_eq_iff hω.ne']
  linarith

end Operational

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
