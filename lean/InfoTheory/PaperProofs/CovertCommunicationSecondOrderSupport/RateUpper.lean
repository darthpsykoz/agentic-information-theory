import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WeightShortfall
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WardenMarginal

/-! Transfer of an additive bound on average active weight to the binary
third-order converse, uniformly over deterministic keyed codes. -/

open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

/-- A rate above the value at any given cutoff has a preimage beyond it.
No monotonicity near one is required, even for a negative Gaussian quantile. -/
theorem binaryRate_exists_ge {D V ε a m : ℝ} (hD : 0 < D) (ha : 1 ≤ a)
    (hm : binaryRate D V ε a ≤ m) :
    ∃ y ≥ a, m = binaryRate D V ε y := by
  let b := Real.sqrt V * gaussQinv (1 - ε)
  let u := max a ((m + b ^ 2 / (2 * D)) / (D / 2))
  have hau : a ≤ u := le_max_left _ _
  have hu := ha.trans hau
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hlin : m + b ^ 2 / (2 * D) ≤ u * (D / 2) :=
    (div_le_iff₀ (half_pos hD)).mp (le_max_right _ _)
  have hsq : -(b * Real.sqrt u) ≤ D / 2 * u + b ^ 2 / (2 * D) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2 * D)]
    nlinarith only [sq_nonneg (D * Real.sqrt u + b),
      congrArg (fun z => D ^ 2 * z) (Real.sq_sqrt hu₀)]
  have hj : 0 ≤ (if 0 < V then (1 : ℝ) / 2 else 0) := by split <;> norm_num
  have hr : m ≤ binaryRate D V ε u := by
    unfold binaryRate
    dsimp [b] at hlin hsq
    linarith only [hlin, hsq, mul_nonneg hj (Real.log_nonneg hu)]
  have hc : ContinuousOn (binaryRate D V ε) (Set.Icc a u) := by
    have hlog : ContinuousOn Real.log (Set.Icc a u) :=
      continuousOn_id.log fun _ hx => (zero_lt_one.trans_le (ha.trans hx.1)).ne'
    exact ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul Real.continuous_sqrt.continuousOn)).add
      (continuousOn_const.mul hlog)
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hau hc
    (show m ∈ Set.Icc (binaryRate D V ε a) (binaryRate D V ε u) from ⟨hm, hr⟩)
  exact ⟨y, hy.1, he.symm⟩

/-- An additive shift on the weight axis costs at most a constant times
that shift on the rate axis. -/
theorem binaryRate_add_le {D V ε x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) :
    binaryRate D V ε (x + t) ≤ binaryRate D V ε x +
      (D + |Real.sqrt V * gaussQinv (1 - ε)| + 1) * t := by
  let b := Real.sqrt V * gaussQinv (1 - ε)
  let j := if 0 < V then (1 : ℝ) / 2 else 0
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hs : Real.sqrt (x + t) ≤ Real.sqrt x + t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hx₀.le, sq_nonneg t, ht,
      mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hx) ht]
  have hb : b * (Real.sqrt (x + t) - Real.sqrt x) ≤ |b| * t :=
    mul_le_mul (le_abs_self b) (by linarith only [hs])
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right ht))) (abs_nonneg b)
  have hl : Real.log (x + t) - Real.log x ≤ t := by
    rw [← Real.log_div (by positivity) hx₀.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hx₀]
    nlinarith only [mul_le_mul_of_nonneg_left hx ht]
  have hj : 0 ≤ j ∧ j ≤ 1 := by unfold j; split <;> norm_num
  have hjl := (mul_le_mul_of_nonneg_left hl hj.1).trans (mul_le_of_le_one_left ht hj.2)
  unfold binaryRate
  dsimp [b] at hb
  dsimp [j] at hjl
  linarith only [hb, hjl]

/-- Uniform key-message averaging of the positive part dominates the
difference between the target and the actual mean weight. -/
theorem le_averageActiveWeight_add_shortfall {n M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (enc : Fin K → Fin M → Fin n → Bool) (y : ℝ) :
    letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0, hK⟩, ⟨0, hM⟩⟩⟩
    y ≤ averageActiveWeight (ProbDist.uniform : ProbDist (Fin K × Fin M))
      (fun a => enc a.1 a.2) +
      (∑ s, ∑ m, max (y - (binaryWeight (enc s m) : ℝ)) 0) / ((K : ℝ) * M) := by
  have hkm : 0 < (K : ℝ) * M := by positivity
  have hw (a : Fin n → Bool) :
      (∑ i, if a i then (1 : ℝ) else 0) = binaryWeight a := by
    simp only [Finset.sum_boole, binaryWeight, Fintype.card_subtype]
  simp only [averageActiveWeight, hw, ProbDist.uniform, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.mul_sum]
  rw [one_div, inv_mul_eq_div, ← add_div, le_div_iff₀ hkm]
  simp only [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin K, ∑ _ : Fin M, y := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun m _ =>
      sub_le_iff_le_add'.mp (le_max_left _ _)

/-- Theorem 2 converse reduction for a bounded additive excess of mean
weight. The constant is uniform over all blocklengths and all key and
message counts, including rates below the increasing branch of f. -/
theorem logMessage_le_binaryRate_of_averageWeight {Y : Type*} [Fintype Y]
    (B : DMC Bool Y) {ε : ℝ} (hshort : WeightShortfallConverse B ε) (C : ℝ) (hC : 0 < C) :
    ∃ L > 0, ∀ {n M K : ℕ} (hM : 0 < M) (hK : 0 < K)
      (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M),
      (∀ s m, (∑ y, if dec s y ≠ m then (B.power n).trans (enc s m) y else 0) ≤ ε) →
      ∀ x : ℝ, 1 ≤ x →
      letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0, hK⟩, ⟨0, hM⟩⟩⟩
      averageActiveWeight (ProbDist.uniform : ProbDist (Fin K × Fin M))
        (fun a => enc a.1 a.2) ≤ x + C →
      Real.log M ≤ binaryRate (klNats (dmcRow B true) (dmcRow B false))
        (binaryVariance B) ε x + L := by
  let D := klNats (dmcRow B true) (dmcRow B false)
  let V := binaryVariance B
  obtain ⟨hκ, H, hH, hs⟩ := hshort
  change 0 < D / 2 at hκ
  have hD : 0 < D := by linarith only [hκ]
  let t := C + H / (D / 2)
  have ht : 0 < t := add_pos hC (div_pos hH hκ)
  refine ⟨(D + |Real.sqrt V * gaussQinv (1 - ε)| + 1) * t, by positivity, ?_⟩
  intro n M K hM hK enc dec herr x hx hW
  refine le_trans ?_ (binaryRate_add_le (D := D) (V := V) (ε := ε) hx ht.le)
  by_contra! hgt
  obtain ⟨y, hy, he⟩ := binaryRate_exists_ge hD (hx.trans (le_add_of_nonneg_right ht.le)) hgt.le
  have hy₁ := (hx.trans (le_add_of_nonneg_right ht.le)).trans hy
  have hgap := (hs hM hK enc dec herr y hy₁ he).2
  have hupper : y ≤ x + t := by
    refine (le_averageActiveWeight_add_shortfall hM hK enc y).trans ?_
    rw [show x + t = x + C + H / (D / 2) by unfold t; ring]
    exact add_le_add hW hgap
  rw [le_antisymm hupper hy] at he
  exact hgt.ne he.symm

run_cmd do
  for result in #[``binaryRate_exists_ge, ``binaryRate_add_le,
      ``le_averageActiveWeight_add_shortfall, ``logMessage_le_binaryRate_of_averageWeight] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
