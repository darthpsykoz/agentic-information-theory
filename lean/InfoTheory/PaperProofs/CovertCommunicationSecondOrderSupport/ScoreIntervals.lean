import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WeightShortfall

/-! Berry–Esseen estimates for the active part of a binary channel input. -/

open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y]

/-- The log-likelihood sum on active coordinates under the active product law. -/
def activeScoreSum (B : DMC Bool Y) {m : ℕ} (z : Fin m → Y) : ℝ :=
  ∑ j, activeScore B (z j)

private theorem activeScore_mean (B : DMC Bool Y) :
    finiteMean (dmcRow B true) (activeScore B) =
      klNats (dmcRow B true) (dmcRow B false) := by
  rw [klNats_eq_sum]
  apply Finset.sum_congr rfl
  intro y _
  change B.trans true y * Real.log (B.trans true y / B.trans false y) =
    if B.trans true y ≤ 0 then 0 else _
  split
  · rename_i h
    rw [le_antisymm h (B.nonneg _ _), zero_mul]
  · rfl

/-- Uniform strict-CDF approximation with a constant independent of the
number of active letters and of the threshold. -/
theorem activeScore_cdf (hBE : PetrovBerryEsseenFiniteIID.{u})
    (B : DMC Bool Y) (hV : 0 < binaryVariance B) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ m : ℕ, 0 < m → ∀ t : ℝ,
      |scoreCDFLeft (iidDist (dmcRow B true) m) (activeScoreSum B) t -
        stdNormalCDF ((t - klNats (dmcRow B true) (dmcRow B false) * m) /
          (Real.sqrt m * Real.sqrt (binaryVariance B)))| ≤ T / Real.sqrt m := by
  obtain ⟨C, hC, hBE⟩ := hBE
  let P := dmcRow B true
  let D := klNats P (dmcRow B false)
  let σ := Real.sqrt (binaryVariance B)
  let g (y : Y) := activeScore B y - finiteMean P (activeScore B)
  let ρ := finiteMean P (fun y => |g y|^3)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hV
  have hρ : 0 ≤ ρ := Finset.sum_nonneg fun y _ =>
    mul_nonneg (P.nonneg y) (pow_nonneg (abs_nonneg _) _)
  have hg : finiteMean P g = 0 := by
    simp only [g, finiteMean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      P.sum_one, one_mul, sub_self]
  refine ⟨C * ρ / σ^3, by positivity, ?_⟩
  intro m hm t
  let r := Real.sqrt m
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hv : 0 < finiteMean P (fun y => (g y)^2) := hV
  let a := (t - D * m) / (r * σ)
  have he := hBE P g hg m hm hv a
  change |scoreCDFLeft (iidDist P m) (fun z => (∑ j, g (z j)) /
    Real.sqrt ((m : ℝ) * binaryVariance B)) a - stdNormalCDF a| ≤
      C * ((m : ℝ) * ρ) / Real.sqrt ((m : ℝ) * binaryVariance B)^3 at he
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at he
  have hc : scoreCDFLeft (iidDist P m) (fun z => (∑ j, g (z j)) / (r * σ)) a =
      scoreCDFLeft (iidDist P m) (activeScoreSum B) t := by
    apply Finset.sum_congr rfl
    intro z _
    have hs : ∑ j, g (z j) = activeScoreSum B z - D * m := by
      simp [g, activeScoreSum, Finset.sum_sub_distrib, nsmul_eq_mul, D, P,
        activeScore_mean, mul_comm]
    simp only [a, hs, div_lt_div_iff_of_pos_right (mul_pos hr hσ), sub_lt_sub_iff_right]
  have heq : C * ((m : ℝ) * ρ) / (r * σ)^3 = C * ρ / σ^3 / r := by
    have hrsq : r^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
    rw [← hrsq]
    field_simp
  rw [heq, hc] at he
  exact he

/-- Probability of a half-open unit interval, retaining any mass at its
left endpoint and excluding any mass at its right endpoint. -/
def activeUnitMass (B : DMC Bool Y) (m : ℕ) (t : ℝ) :=
  ∑ z : Fin m → Y, if t ≤ activeScoreSum B z ∧ activeScoreSum B z < t + 1 then
    (iidDist (dmcRow B true) m).pmf z else 0

private theorem activeUnitMass_eq (B : DMC Bool Y) (m : ℕ) (t : ℝ) :
    activeUnitMass B m t =
      scoreCDFLeft (iidDist (dmcRow B true) m) (activeScoreSum B) (t + 1) -
      scoreCDFLeft (iidDist (dmcRow B true) m) (activeScoreSum B) t := by
  rw [scoreCDFLeft, scoreCDFLeft, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : activeScoreSum B z < t
  · have h' : activeScoreSum B z < t + 1 := by linarith
    simp [h, h', h.not_ge]
  · simp [h, not_lt.mp h]

/-- Uniform anti-concentration for the active score. This uses only the
unit Lipschitz bound on the Gaussian CDF, sufficient for the stated order. -/
theorem activeScore_unitInterval (hBE : PetrovBerryEsseenFiniteIID.{u})
    (B : DMC Bool Y) (hV : 0 < binaryVariance B) :
    ∃ C > 0, ∀ m : ℕ, 0 < m → ∀ t, activeUnitMass B m t ≤ C / Real.sqrt m := by
  obtain ⟨T, hT, hc⟩ := activeScore_cdf hBE B hV
  let σ := Real.sqrt (binaryVariance B)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hV
  refine ⟨1 / σ + 2 * T, by positivity, ?_⟩
  intro m hm t
  let r := Real.sqrt m
  let D := klNats (dmcRow B true) (dmcRow B false)
  let a := (t - D * m) / (r * σ)
  let b := (t + 1 - D * m) / (r * σ)
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hdiff : b - a = 1 / (r * σ) := by
    unfold a b
    rw [← sub_div]
    ring
  have hab : a ≤ b := sub_nonneg.mp (hdiff.symm ▸ (div_pos one_pos (mul_pos hr hσ)).le)
  have hi : stdNormalCDF b - stdNormalCDF a ≤ b - a :=
    (normalCDF_increment_bounds hab (K := |a| + |b|)
      (by linarith [neg_abs_le a, abs_nonneg b])
      (by linarith [le_abs_self b, abs_nonneg a])).2
  have h₁ := (abs_le.mp (hc m hm (t + 1))).2
  have h₂ := (abs_le.mp (hc m hm t)).1
  have he : (1 / σ + 2 * T) / r = 1 / (r * σ) + T / r + T / r := by
    field_simp
    ring
  rw [activeUnitMass_eq, he]
  rw [hdiff] at hi
  dsimp [a, b, D, r, σ] at hi ⊢
  linarith only [h₁, h₂, hi]

/-- The form used for the private coordinates of two weight-w words when
at most half of the support is shared. -/
theorem activeScore_unitInterval_of_half (hBE : PetrovBerryEsseenFiniteIID.{u})
    (B : DMC Bool Y) (hV : 0 < binaryVariance B) :
    ∃ C > 0, ∀ w k : ℕ, 0 < w → 2 * k ≤ w → ∀ t,
      activeUnitMass B (w - k) t ≤ C / Real.sqrt w := by
  obtain ⟨C, hC, hu⟩ := activeScore_unitInterval hBE B hV
  refine ⟨C * Real.sqrt 2, by positivity, ?_⟩
  intro w k hw hk t
  have hm : 0 < w - k := by omega
  have hl : (w : ℝ) ≤ 2 * ((w - k : ℕ) : ℝ) := by
    exact_mod_cast (show w ≤ 2 * (w-k) by omega)
  have hs := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hs
  refine (hu _ hm t).trans ?_
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw)), mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hC.le

/-- The threshold in the positive-variance achievability proof. -/
def activeMissThreshold (B : DMC Bool Y) (ε H : ℝ) (w : ℕ) : ℝ :=
  klNats (dmcRow B true) (dmcRow B false) * w +
    Real.sqrt (binaryVariance B) * gaussQinv (1 - ε) * Real.sqrt w - H

/-- A constant downward displacement from the normal approximation yields
a miss probability at most ε minus 1 / √w, uniformly for large weights. -/
theorem activeScore_miss (hBE : PetrovBerryEsseenFiniteIID.{u})
    (B : DMC Bool Y) (hV : 0 < binaryVariance B) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ H > 0, ∃ N : ℕ, 0 < N ∧ ∀ w : ℕ, N ≤ w →
      scoreCDFLeft (iidDist (dmcRow B true) w) (activeScoreSum B)
        (activeMissThreshold B ε H w) ≤ ε - 1 / Real.sqrt w := by
  obtain ⟨T, hT, hc⟩ := activeScore_cdf hBE B hV
  let q := gaussQinv (1 - ε)
  let σ := Real.sqrt (binaryVariance B)
  let p := gaussianPdf1D 1 (|q| + 1)
  let A := (T + 1) / p
  have hp : 0 < p := gaussianPdf1D_pos (by norm_num) _
  have hσ : 0 < σ := Real.sqrt_pos.mpr hV
  have hA : 0 < A := by unfold A; positivity
  have hq : stdNormalCDF q = ε := by
    have h := gaussQinv_cdf (α := 1 - ε) (by linarith) (by linarith)
    simpa [q] using h
  obtain ⟨N, hN⟩ := exists_nat_gt (A^2)
  have hN' : 0 < N := Nat.cast_pos.mp ((sq_nonneg _).trans_lt hN)
  refine ⟨σ * A, mul_pos hσ hA, N, hN', ?_⟩
  intro w hw
  let r := Real.sqrt w
  have hw' := hN'.trans_le hw
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hw')
  have har : A ≤ r := (Real.le_sqrt hA.le (Nat.cast_nonneg _)).mpr
    (hN.le.trans (Nat.cast_le.mpr hw))
  have hi : A / r ≤ 1 := (div_le_one hr).mpr har
  have hgauss : T / r + 1 / r ≤ ε - stdNormalCDF (q - A / r) := by
    have inc := (normalCDF_increment_bounds (a := q - A / r) (b := q) (K := |q| + 1)
      (by linarith [div_pos hA hr]) (by linarith [neg_abs_le q, hi])
      (by linarith [le_abs_self q])).1
    rw [sub_sub_cancel] at inc
    change p * (A / r) ≤ stdNormalCDF q - stdNormalCDF (q - A/r) at inc
    rw [hq] at inc
    refine le_trans (b := p * (A / r)) ?_ inc
    unfold A
    exact le_of_eq (by field_simp)
  have hscore := (abs_le.mp (hc w hw' (activeMissThreshold B ε (σ * A) w))).2
  have harg : (activeMissThreshold B ε (σ * A) w -
      klNats (dmcRow B true) (dmcRow B false) * w) / (r * σ) = q - A / r := by
    change (klNats (dmcRow B true) (dmcRow B false) * w + σ * q * r - σ * A - klNats (dmcRow B true) (dmcRow B false) * w) /
      (r * σ) = q - A / r
    field_simp
    ring
  rw [harg] at hscore
  dsimp [r] at hscore hgauss
  linarith only [hscore, hgauss]

end

run_cmd do
  for result in #[``activeScore_cdf, ``activeScore_unitInterval, ``activeScore_unitInterval_of_half,
      ``activeScore_miss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
