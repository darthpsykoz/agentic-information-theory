import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.CapacityTimeSharing
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.TwoPhaseOperational

/-! The operational off-diagonal witness of Theorem 4(3). -/

open InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private theorem equalizedWitnessPhase (k : ℝ) :
    twoPhasePoint ((3/10 : ℝ)*k) ((7/10 : ℝ)*k) ((3/10 : ℝ)*k) (3/10) =
      rates ((51/100 : ℝ)*k) ((49/100 : ℝ)*k) ((9/100 : ℝ)*k) := by
  have hcommon : (3/10 : ℝ) * ((7/10 : ℝ)*k) = (1-3/10) * ((3/10 : ℝ)*k) := by ring
  unfold twoPhasePoint
  rw [hcommon,min_self]
  congr 1 <;> ring

/-- The actual source/channel lower bound at every positive rescaling of
`(1, 3/5, 13/10)`. The witness uses only the constant and second-source
Gray–Wyner splits, so the result applies to the trivial separation ratio. -/
theorem asymmetricWitness_trivialSeparation_lower {U V X Y₁ Y₂ : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {k : ℝ} (hk : 0 < k)
    (h₁ : shannonEntropy P.fst = k) (h₂ : shannonEntropy P.snd = (3/5 : ℝ)*k)
    (h₁₂ : shannonEntropy P = (13/10 : ℝ)*k) (hρ : 0 < optimalBcTransmissionRatio P W) :
    (251/302 : ℝ) ≤ trivialSeparationRatio P W / optimalBcTransmissionRatio P W := by
  let ρ := optimalBcTransmissionRatio P W
  let rateFactor : ℝ := 251/302
  let μ : ℝ := 51/151
  let w : Rates := ![81/251,0,170/251]
  let r : Rates := fun j => ∑ i, w i * trivialVertices P i j
  have hI : mutualInfo P = (3/10 : ℝ)*k := by rw [mutualInfo,h₁,h₂,h₁₂]; ring
  have ha : shannonEntropy P - shannonEntropy P.snd = (7/10 : ℝ)*k := by rw [h₂,h₁₂]; ring
  have hb : shannonEntropy P - shannonEntropy P.fst = (3/10 : ℝ)*k := by rw [h₁,h₁₂]; ring
  have hHp : 0 < shannonEntropy P := by rw [h₁₂]; positivity
  have hp := private_rates_mem_capacity P W (r₁ := k) (r₂ := (3/10)*k) hk.le (by positivity)
    h₁.ge (by rw [h₂]; linarith) (by rw [h₁₂]; ring_nf; exact le_rfl)
  have hm := two_phase_ratePoint_mem_capacity P W (θ := 3/10) (by norm_num)
  dsimp only at hm hp
  rw [hI,ha,hb,equalizedWitnessPhase k] at hm
  have hmix := commonPrivateCapacity_timeSharing (θ := μ) (by norm_num [μ]) hp hm
  have hsplit : r ∈ trivialSplitRegion P := by
    refine ⟨w,fun i => ?_,?_ ,fun i => le_rfl⟩
    · fin_cases i <;> norm_num [w]
    · simp [Fin.sum_univ_three,w]
      norm_num
  have hrate : (ρ*rateFactor) • r = μ • rates 0 (ρ*k) (ρ*((3/10)*k)) +
      (1-μ) • (ρ • rates ((51/100)*k) ((49/100)*k) ((9/100)*k)) := by
    ext j
    fin_cases j <;>
      simp [r,w,μ,rateFactor,rates,trivialVertices,Fin.sum_univ_three, h₁,h₂,h₁₂] <;> ring
  have hbdd : BddAbove (feasibleRatios (trivialSplitRegion P) (commonPrivateCapacity W)) :=
    (separationRatios_bddAbove P W hHp).mono (fun z hz => by
      obtain ⟨hz₀,zr,hzr,hzc⟩ := hz
      exact ⟨hz₀,zr,trivialSplitRegion_subset_grayWynerRegion P hzr,hzc⟩)
  apply (le_div_iff₀ hρ).mpr
  rw [mul_comm]
  change ρ * rateFactor ≤ sSup (feasibleRatios (trivialSplitRegion P) (commonPrivateCapacity W))
  exact le_csSup hbdd ⟨mul_nonneg hρ.le (by norm_num [rateFactor]),r,hsplit,by rw [hrate]; exact hmix⟩

/-- Both earlier closed-form factors, and the exact positive gap, at the same
positive scaling of the off-diagonal witness. -/
theorem asymmetricWitness_factor_gap {k : ℝ} (hk : 0 < k) :
    let i := (3/10 : ℝ)*k
    let a := (7/10 : ℝ)*k
    let b := (3/10 : ℝ)*k
    privateFactor i a b = 13/16 ∧ jointFactor i a b = 1643/2000 ∧
      251/302 - max (privateFactor i a b) (jointFactor i a b) = 2907/302000 := by
  intro i a b
  have h₁ : privateFactor i a b = 13/16 := by
    unfold privateFactor
    dsimp [i,a,b]
    field_simp [hk.ne']
    ring
  have h₂ : jointFactor i a b = 1643/2000 := by
    have ha : a ≠ 0 := (mul_pos (by norm_num) hk).ne'
    have hb : b ≠ 0 := (mul_pos (by norm_num) hk).ne'
    simp only [jointFactor, ha, hb, or_self, ite_false]
    dsimp [i,a,b]
    field_simp [hk.ne']
    ring
  exact ⟨h₁,h₂,by rw [h₁,h₂,max_eq_right (by norm_num)]; norm_num⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
