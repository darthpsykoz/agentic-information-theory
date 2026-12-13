import InfoTheory.Solutions.DmInterferenceChannelCapacitySupport.OneUseDivergence
import InfoTheory.Solutions.DmInterferenceChannelCapacitySupport.ProductMoments
import InfoTheory.Solutions.FSC.Entropy

/-!
# Single-site replacement in a product-reference divergence

The observation consists of all other outputs. Its marginal is common to
both experiments. Subtracting their KL chain rules cancels that marginal,
so the one-use bound applies to the conditional laws and can be averaged.
-/

open InfoTheory
open scoped BigOperators

namespace InfoTheory.Solutions.DmInterferenceChannelCapacitySupport

/-- A hybrid replacement with a common observed marginal. The reference is the product
of the law of the other outputs and the zero-offset reference at the changed site. -/
theorem hybridReplacement_gap {O : Type*} [Fintype O] (P Q : ProbDist O)
    (hPQ : AbsCont P Q) (x y u v : O → ℝ) (ρ : ℝ)
    (hx : ∀ o, |x o| < 1) (hy : ∀ o, |y o| < 1)
    (hu : ∀ o, |u o| < 1) (hv : ∀ o, |v o| < 1)
    (hu₂ : ∀ o, u o ^ 2 ≤ 1 / 2) (hv₂ : ∀ o, v o ^ 2 ≤ 1 / 2)
    (hρ : ρ ^ 2 ≤ 1) (hrot : ∀ o, u o ^ 2 + v o ^ 2 = ρ ^ 2 * (x o ^ 2 + y o ^ 2) / 4) :
    (1 - ρ ^ 2) / 16 * (∑ o, P.pmf o * (x o ^ 2 + y o ^ 2)) ≤
      (klDivergence (FSC.jointLaw P (fun o => erasedAxisLaw (x o) (y o) (hx o) (hy o)))
          (FSC.jointLaw Q (fun _ => erasedAxisLaw 0 0 (by norm_num) (by norm_num))) -
        klDivergence (FSC.jointLaw P (fun o => axisLaw (u o) (v o) (hu o) (hv o)))
          (FSC.jointLaw Q (fun _ => axisLaw 0 0 (by norm_num) (by norm_num)))) * Real.log 2 := by
  let B := fun o => erasedAxisLaw (x o) (y o) (hx o) (hy o)
  let A := fun o => axisLaw (u o) (v o) (hu o) (hv o)
  let B₀ := erasedAxisLaw 0 0 (by norm_num) (by norm_num)
  let A₀ := axisLaw 0 0 (by norm_num) (by norm_num)
  change _ ≤
    (klDivergence (FSC.jointLaw P B) (FSC.jointLaw Q (fun _ => B₀)) -
     klDivergence (FSC.jointLaw P A) (FSC.jointLaw Q (fun _ => A₀))) * Real.log 2
  have hB : ∀ o, P.pmf o ≠ 0 → AbsCont (B o) B₀ := fun _ _ i hi =>
    ((erasedAxisLaw_pos (by norm_num) (by norm_num) i).ne' hi).elim
  have hA : ∀ o, P.pmf o ≠ 0 → AbsCont (A o) A₀ := fun _ _ i hi =>
    ((axisLaw_pos (by norm_num) (by norm_num) i).ne' hi).elim
  rw [FSC.klDivergence_jointLaw _ _ _ _ hPQ hB, FSC.klDivergence_jointLaw _ _ _ _ hPQ hA]
  calc
    _ = ∑ o, P.pmf o * ((1 - ρ ^ 2) * (x o ^ 2 + y o ^ 2) / 16) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring
    _ ≤ ∑ o, P.pmf o * ((klDivergence (B o) B₀ - klDivergence (A o) A₀) * Real.log 2) := by
      refine Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg o)
      exact oneUseDivergence_gap (hx o) (hy o) (hu o) (hv o)
        (hu₂ o) (hv₂ o) hρ (hrot o)
    _ = _ := by
      simp only [← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
      ring

/-- A single-site replacement lower bound in terms of input moments.
The observed sites may use different alphabets and covariance scales.
The two functions `g₁, g₂` give the unobserved site's input coordinates.
Their posterior means determine the erased output, and the rotated output
is represented by its two offsets subject to the squared-norm condition. -/
theorem hybridReplacement_moment_gap
    {ι S A : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype A] [DecidableEq A]
    {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (p : S → ℝ) (s : ι → A → S → ℝ)
    (P Q : ProbDist (∀ i, Y i))
    (q : ∀ i, Y i → ℝ) (h : ∀ i, A → Y i → ℝ) (σ : ι → ℝ)
    (hq : ∀ i, ∑ z, q i z = 1)
    (hm : ∀ i a, ∑ z, q i z * h i a z = 0)
    (hc : ∀ i a b, ∑ z, q i z * (h i a z * h i b z) = if a = b then σ i else 0)
    (hq_nonneg : ∀ i z, 0 ≤ q i z) (hQ : ∀ o, Q.pmf o = ∏ i, q i (o i))
    (g₁ g₂ : S → ℝ) (u v : (∀ i, Y i) → ℝ) (C d ρ : ℝ)
    (hu : ∀ o, |u o| < 1) (hv : ∀ o, |v o| < 1)
    (hu₂ : ∀ o, u o ^ 2 ≤ 1 / 2) (hv₂ : ∀ o, v o ^ 2 ≤ 1 / 2)
    (hρ : ρ ^ 2 ≤ 1) :
    let f := productDensity p s h
    let offset := fun g o => 2 * d * productDensity (fun x => p x * g x) s h o / f o
    let energy := fun g => ∑ a : ι → Option A, productMoment (fun x => p x * g x) s a ^ 2 *
      ∏ i, (a i).elim 1 (fun _ => σ i)
    ∀ (hP : ∀ o, P.pmf o = Q.pmf o * f o) (hf : ∀ o, 0 < f o)
      (hC : ∀ o, f o ≤ C)
      (hx : ∀ o, |offset g₁ o| < 1) (hy : ∀ o, |offset g₂ o| < 1)
      (hrot : ∀ o, u o ^ 2 + v o ^ 2 = ρ ^ 2 * (offset g₁ o ^ 2 + offset g₂ o ^ 2) / 4),
      (1 - ρ ^ 2) * d ^ 2 / 4 * (energy g₁ / C + energy g₂ / C) ≤
        (klDivergence
            (FSC.jointLaw P (fun o => erasedAxisLaw (offset g₁ o) (offset g₂ o) (hx o) (hy o)))
            (FSC.jointLaw Q (fun _ => erasedAxisLaw 0 0 (by norm_num) (by norm_num))) -
          klDivergence (FSC.jointLaw P (fun o => axisLaw (u o) (v o) (hu o) (hv o)))
            (FSC.jointLaw Q (fun _ => axisLaw 0 0 (by norm_num) (by norm_num)))) * Real.log 2 := by
  intro f offset energy hP hf hC hx hy hrot
  have hPQ : AbsCont P Q := fun o hzero => by rw [hP, hzero, zero_mul]
  have henergy (g : S → ℝ) :
      4 * d ^ 2 * (energy g / C) ≤ ∑ o, P.pmf o * offset g o ^ 2 := by
    have hg := posteriorEnergy_ge q h σ hq hm hc hq_nonneg p g s C hf hC
    calc
      _ ≤ 4 * d ^ 2 *
          ∑ o, (∏ i, q i (o i)) * productDensity (fun x => p x * g x) s h o ^ 2 / f o :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [hP, hQ]
        dsimp only [offset]
        field_simp [(hf o).ne']
        ring
  have hsum : 4 * d ^ 2 * (energy g₁ / C + energy g₂ / C) ≤
      ∑ o, P.pmf o * (offset g₁ o ^ 2 + offset g₂ o ^ 2) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    exact add_le_add (henergy g₁) (henergy g₂)
  calc
    _ = (1 - ρ ^ 2) / 16 * (4 * d ^ 2 * (energy g₁ / C + energy g₂ / C)) := by ring
    _ ≤ (1 - ρ ^ 2) / 16 * (∑ o, P.pmf o * (offset g₁ o ^ 2 + offset g₂ o ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ _ := hybridReplacement_gap P Q hPQ (offset g₁) (offset g₂) u v ρ
      hx hy hu hv hu₂ hv₂ hρ hrot

run_cmd do
  for result in #[``hybridReplacement_gap, ``hybridReplacement_moment_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DmInterferenceChannelCapacitySupport
