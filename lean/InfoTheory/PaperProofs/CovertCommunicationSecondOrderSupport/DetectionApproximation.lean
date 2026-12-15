import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ScoreTest
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PowerShortfall
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellTesting

/-! Uniform size and power estimates for the reference log-likelihood test. -/

open InfoTheory InfoTheory.Bridge Real Finset Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder (stdNormalCDF)

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u

variable {Z : Type u} [Fintype Z]

/-- Apply the TV inequality to acceptance to bound the loss in rejection
power when the alternative changes from the product to the shell. -/
private theorem scoreTest_transfer (W : DMC Bool Z) (n w : ℕ) (t : ℝ)
    (F G : ProbDist (Fin n → Z)) :
    (∑ y, G.pmf y * scoreTest W n w t y) - (∑ y, F.pmf y * scoreTest W n w t y) ≤
      finiteTV F.pmf G.pmf := by
  let T := scoreTest W n w t
  have ht₀ (y) : 0 ≤ 1 - T y := by unfold T scoreTest; split <;> norm_num
  have ht₁ (y) : 1 - T y ≤ 1 := by unfold T scoreTest; split <;> norm_num
  have h := randomizedTest_power_excess_le F G (fun y => 1 - T y) ht₀ ht₁
    zero_le_one (le_refl _)
  simp only [one_mul, sub_self, mul_zero, zero_add, ← finiteTV_eq_null_shortfall] at h
  simp only [sub_mul, one_mul, sum_sub_distrib, F.sum_one, G.sum_one, mul_comm (T _)] at h
  change (∑ y, G.pmf y * T y) - (∑ y, F.pmf y * T y) ≤ _
  linarith only [h]

/-- The same deterministic threshold controls size under the innocent law
and power under the uniform shell. The radius may shrink to zero through
positive values, and the Gaussian threshold may vary in a bounded interval. -/
theorem detection_approx (hBE : PetrovBerryEsseenFiniteIID.{u}) (W : DMC Bool Z)
    (h₀ : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {R U : ℝ} (hR : 0 < R) (hU : 0 < U) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, w ≤ n →
      let r := (w : ℝ) * √(χ / n)
      0 < r → r ≤ R →
      (∀ z, |referenceScore (dmcRow W false) (fun _ : Unit => dmcRow W true)
        n (fun _ => w) z| ≤ 1/2) ∧
      ∀ u : ℝ, |u| ≤ U →
        let T := scoreTest W n w (r*u - r^2/2)
        (∑ z, (iidDist (dmcRow W false) n).pmf z * T z) ≤ 1 - stdNormalCDF u + K / √n ∧
        1 - stdNormalCDF (u-r) - K / √n ≤ shellPower W T w := by
  intro χ
  let Q₀ := dmcRow W false
  let Q₁ := dmcRow W true
  have hQ : ∀ z, 0 < Q₀.pmf z := h₀
  have hroot : 0 < √χ := sqrt_pos.mpr hχ
  let C := R / √χ
  have hC : 0 < C := div_pos hR hroot
  let B := √(4 * χ^2 * exp (4*χ*C^2)) * C / 2
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨K, hK, n₀, hn₀, hcdf⟩ := referenceCDF_uniform hBE Q₀ (fun _ : Unit => Q₁)
    hQ hR (mul_pos hU hR).le
  refine ⟨K + B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn w hw
  intro r hr hrR
  have hn' := hn₀.trans_le hn
  have hsqrt : 0 < √n := sqrt_pos.mpr (Nat.cast_pos.mpr hn')
  have hc : (w : ℝ) ≤ C * √n := by
    change (w : ℝ) * √(χ / n) ≤ R at hrR
    rw [sqrt_div hχ.le, ← mul_div_assoc, div_le_iff₀ hsqrt] at hrR
    rw [show C = R / √χ from rfl, div_mul_eq_mul_div, le_div_iff₀ hroot]
    exact hrR
  have he : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) = r := by
    simpa [r, referenceRadius, Fin.sum_univ_one] using referenceRadius_binary Q₀ Q₁ hQ n w
  have href := hcdf n hn (fun _ => w)
  dsimp only at href
  rw [he] at href
  obtain ⟨hs, hbound⟩ := href hr hrR
  refine ⟨hs, ?_⟩
  intro u hu T
  let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ n (fun _ => w) hs) n
  let F := binaryShell Q₀ Q₁ hw
  have hfg : finiteTV F.pmf G.pmf ≤ B / √n := shell_reference_tv Q₀ Q₁ hQ hn' hw hc hs
  obtain ⟨hN, _, hG, _⟩ := hbound u (mul_le_mul hu hrR hr.le hU.le)
  have htransfer := (scoreTest_transfer W n w (r*u - r^2/2) F G).trans hfg
  rw [scoreTest_power W n w _ G] at htransfer
  rw [add_div, shellPower, dite_eq_left hw]
  constructor
  · unfold T
    rw [scoreTest_power]
    linarith only [(abs_le.mp hN).1, div_nonneg hB hsqrt.le]
  · change 1 - stdNormalCDF (u-r) - _ ≤ ∑ z, F.pmf z * scoreTest W n w (r*u - r^2/2) z
    linarith only [(abs_le.mp hG).2, htransfer]

run_cmd do
  let result := ``detection_approx
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
