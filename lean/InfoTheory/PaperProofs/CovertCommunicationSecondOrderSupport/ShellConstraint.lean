import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PowerShortfall
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.CodePower
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ScoreDetection

/-! Binary testing converse. A feasible code reaching the rate at weight w
imposes a power constraint on the uniform shell of weight w. -/

open InfoTheory InfoTheory.Bridge Real Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder (betaAlpha)

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- The loss in the deterministic test constraint is uniform in the code,
threshold, and target weight. It uses only the shortfall moment and the
channel-dependent bound for the increment of shell power. -/
theorem shellPower_converse (B : DMC Bool Y) (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    {ε : ℝ} (hshort : WeightShortfallConverse B ε) :
    ∃ H > 0, ∀ {n M w : ℕ} {α δ : ℝ},
      KeyedMeasure B W ε n (fun R =>
        1 - α - δ ≤ betaAlpha α (iidDist (dmcRow W false) n).pmf R.pmf) M →
      1 ≤ w → 2*w ≤ n →
      binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε w ≤ log M →
      ∀ t : ℝ, (∀ z, |referenceScore (dmcRow W false) (fun _ : Unit => dmcRow W true)
        n (fun _ => w) z| ≤ 1/2) →
      (∑ y, (iidDist (dmcRow W false) n).pmf y * scoreTest W n w t y) ≤ α →
      shellPower W (scoreTest W n w t) w ≤ α + δ + H / √n := by
  obtain ⟨C, hC, hc⟩ := codePower_converse (Z := Z) B hshort
  let A := √(2 * chiSqDivergence (dmcRow W true) (dmcRow W false))
  have hA : 0 ≤ A := sqrt_nonneg _
  refine ⟨A * C + 1, by positivity, ?_⟩
  intro n M w α δ hcode hw hw' hrate t hs hnull
  let N := iidDist (dmcRow W false) n
  let T := scoreTest W n w t
  have ht₀ (y) : 0 ≤ T y := by unfold T scoreTest; split <;> norm_num
  have ht₁ (y) : T y ≤ 1 := by unfold T scoreTest; split <;> norm_num
  have hsym := scoreTest_symm W n w t
  have hm := scoreTest_mono W n w t hs
  have hp (a : Fin n → Bool) : shellPower W T w ≤ (∑ y, (W.power n).trans a y * T y) +
      (A / √n) * max ((w : ℝ) - binaryWeight a) 0 := by
    let S := univ.filter fun i => a i = true
    have hcard : S.card = binaryWeight a := by rw [binaryWeight, Fintype.card_subtype]
    have hk : binaryWeight a ≤ n := by simpa [hcard] using card_le_univ S
    have ha : (fun i => decide (i ∈ S)) = a := by funext i; simp [S]
    have hword := shellPower_word W T hsym S hcard
    simp only [wordMass, ha] at hword
    rw [hword]
    exact shellPower_shortfall W h₀ T ht₀ ht₁ hsym hm hk hw'
  obtain ⟨R, hcover, hbound⟩ := hc W _ hcode w (by exact_mod_cast hw) hrate
    T (shellPower W T w) (A / √n) (by positivity) hp
  refine hbound.trans (add_le_add (scoreTest_power_le_of_betaAlpha W n w t N R hcover hnull) ?_)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _)

run_cmd do
  let result := ``shellPower_converse
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
