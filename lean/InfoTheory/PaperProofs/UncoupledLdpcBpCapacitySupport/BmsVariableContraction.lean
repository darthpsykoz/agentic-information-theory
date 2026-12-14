import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsDensityEvolution
import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.VariableDescent

/-! The variable-side contraction on independent observations of the original bit. -/

open ENNReal Finset MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

universe v

variable {Y Z : Type v} [MeasurableSpace Y] [MeasurableSpace Z]

/-- The entropy after (n) additional copies of a second observation. -/
noncomputable def repeatedEntropy (c : BinaryObservation Y) (b : BinaryObservation Z) : ℕ → ℝ
  | 0 => c.entropy
  | n + 1 => (c.variableNode (b.variablePower n)).entropy

private theorem entropy_variableNode_move_last {U : Type v} [MeasurableSpace U]
    (a : BinaryObservation Y) (b : BinaryObservation Z) (d : BinaryObservation U) :
    ((a.variableNode b).variableNode d).entropy = (a.variableNode (d.variableNode b)).entropy := by
  let f : (Y × Z) × U ≃ᵐ Y × (U × Z) :=
    MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl Y).prodCongr MeasurableEquiv.prodComm)
  have h (μ : Measure Y) (ν : Measure Z) (τ : Measure U)
      [SFinite μ] [SFinite ν] [SFinite τ] : ((μ.prod ν).prod τ).map f = μ.prod (τ.prod ν) := by
    rw [show (f : (Y × Z) × U → Y × (U × Z)) =
      Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc from rfl]
    rw [← Measure.map_map (measurable_id.prodMap measurable_swap) MeasurableEquiv.prodAssoc.measurable,
      Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ measurable_id measurable_swap,
      Measure.map_id, Measure.prod_swap]
  have he : ((a.variableNode b).variableNode d).mapEquiv f = a.variableNode (d.variableNode b) :=
    eq_of_laws (h a.plus b.plus d.plus) (h a.minus b.minus d.minus)
  rw [← he, entropy_mapEquiv]

/-- Adding one independent observation gives the exact entropy difference used
in the telescoping variable-node gain. -/
theorem repeatedEntropy_drop (c : BinaryObservation Y) (b : BinaryObservation Z) (n : ℕ) :
    repeatedEntropy c b n - repeatedEntropy c b (n + 1) =
      match n with
      | 0 => c.variableGain b
      | k + 1 => (c.variableNode (b.variablePower k)).variableGain b := by
  cases n with
  | zero => rfl
  | succ k =>
      change _ - (c.variableNode (b.variableNode (b.variablePower k))).entropy =
        (c.variableNode (b.variablePower k)).variableGain b
      rw [← entropy_variableNode_move_last c (b.variablePower k) b]
      rfl

private theorem repeatedEntropy_antitone (c : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) : Antitone (repeatedEntropy c b) := by
  apply antitone_nat_of_succ_le
  intro n
  apply sub_nonneg.mp
  rw [repeatedEntropy_drop]
  cases n with
  | zero => exact c.variableGain_nonneg b hb
  | succ n => exact (c.variableNode (b.variablePower n)).variableGain_nonneg b hb

private theorem bhattacharyya_variablePower (b : BinaryObservation Z) (n : ℕ) :
    (b.variablePower n).bhattacharyya = b.bhattacharyya ^ (n + 1) := by
  induction n with
  | zero => exact (pow_one _).symm
  | succ n ih =>
      change (b.variableNode (b.variablePower n)).bhattacharyya = b.bhattacharyya ^ (n + 1 + 1)
      rw [bhattacharyya_variable, ih, pow_succ' _ (n + 1)]

private theorem firstMoment_gain_entropy (a : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) :
    firstEntropyCoefficient * a.entropy^2 * b.moment 1 ≤ a.variableGain b := by
  have hE := a.entropy_le_bhattacharyya.trans a.bhattacharyya_le_sqrt_one_sub_moment
  have hM : 0 ≤ 1 - a.moment 1 := sub_nonneg.mpr (a.moment_le_one 1)
  have hSq := pow_le_pow_left₀ a.entropy_nonneg hE 2
  rw [Real.sq_sqrt hM] at hSq
  have hk : 0 ≤ firstEntropyCoefficient := by
    unfold firstEntropyCoefficient
    exact one_div_nonneg.mpr (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have h := a.variableGain_ge_firstMoment b hb
  have heq : entropyCoefficient 0 = firstEntropyCoefficient := by
    simp [entropyCoefficient, firstEntropyCoefficient, mul_comm]
  rw [heq] at h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hk) (b.moment_nonneg 1)).trans h

/-- Theorem 1's finite block condition contracts entropy after `K` extra
independent incoming observations, as used in Lemma 6. -/
theorem repeatedEntropy_contraction (c : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) {q s : ℝ} (hq : 0 < q) (hs : q / 2 ≤ s) (hs₁ : s ≤ 1)
    (hinit : c.entropy ≤ s) {K : ℕ} (hK : 2 ≤ K)
    (hKpow : (2 : ℝ) ^ (1 - (K : ℝ) / 2) ≤ q / 2)
    (hKprod : 1 ≤ (K : ℝ) * firstEntropyCoefficient * (q / 4)^2) :
    repeatedEntropy c b K ≤ s * (1 - b.moment 1) := by
  refine variableEntropyContraction hq hs hs₁ ⟨b.moment_nonneg 1, b.moment_le_one 1⟩ hK hKpow hKprod
    (repeatedEntropy c b) (repeatedEntropy_antitone c b hb) hinit ?_ ?_
  · have hb₀ := b.entropy_nonneg.trans b.entropy_le_bhattacharyya
    have hc₁ : c.bhattacharyya ≤ 1 := c.bhattacharyya_le_sqrt_one_sub_moment.trans
      (by simpa using Real.sqrt_le_sqrt (sub_le_self 1 (c.moment_nonneg 1)))
    cases K with
    | zero => omega
    | succ n =>
        change (c.variableNode (b.variablePower n)).entropy ≤ Real.sqrt (1 - b.moment 1) ^ (n + 1)
        calc
          _ ≤ (c.variableNode (b.variablePower n)).bhattacharyya :=
            (c.variableNode (b.variablePower n)).entropy_le_bhattacharyya
          _ = c.bhattacharyya * b.bhattacharyya ^ (n + 1) := by
            rw [bhattacharyya_variable, bhattacharyya_variablePower]
          _ ≤ b.bhattacharyya ^ (n + 1) :=
            mul_le_of_le_one_left (pow_nonneg hb₀ _) hc₁
          _ ≤ _ := pow_le_pow_left₀ hb₀ b.bhattacharyya_le_sqrt_one_sub_moment _
  · intro i _
    rw [repeatedEntropy_drop]
    cases i with
    | zero => exact firstMoment_gain_entropy c b hb
    | succ i => exact firstMoment_gain_entropy (c.variableNode (b.variablePower i)) b hb

/-- Coefficient of (z^{K+i}) in the convex combination of the flat blocks. -/
noncomputable def mixedVariableWeight (N : ℕ) (θ : ℝ) (i : ℕ) : ℝ :=
  (if i < N then (1 - θ) / (N : ℝ) else 0) + θ / ((N : ℝ) + 1)

/-- Every coefficient is nonnegative for a mixing parameter in the unit interval. -/
theorem mixedVariableWeight_nonneg {N : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) : 0 ≤ mixedVariableWeight N θ i := by
  unfold mixedVariableWeight
  apply add_nonneg _ (div_nonneg hθ.1 (by positivity))
  split
  · exact div_nonneg (sub_nonneg.mpr hθ.2) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Integrating any function of the exponent against the two mixed blocks. -/
theorem sum_mixedVariableWeight_mul (N : ℕ) (θ : ℝ) (f : ℕ → ℝ) :
    (∑ i ∈ range (N + 1), mixedVariableWeight N θ i * f i) =
      (1 - θ) * ((∑ i ∈ range N, f i) / (N : ℝ)) +
        θ * ((∑ i ∈ range (N + 1), f i) / ((N : ℝ) + 1)) := by
  simp only [mixedVariableWeight, add_mul, sum_add_distrib, ← mul_sum]
  congr 1
  · rw [sum_range_succ]
    simp only [lt_self_iff_false, ite_false, zero_mul, add_zero]
    calc
      _ = ∑ i ∈ range N, (1 - θ) / (N : ℝ) * f i := by
        apply sum_congr rfl
        intro i hi
        rw [ite_eq_left (mem_range.mp hi)]
      _ = _ := by
        rw [← mul_sum]
        ring
  · ring

private theorem sum_mixedVariableWeight (N : ℕ) (hN : 0 < N) (θ : ℝ) :
    ∑ i ∈ range (N + 1), mixedVariableWeight N θ i = 1 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs : (N : ℝ) + 1 ≠ 0 := by positivity
  simpa [sum_const, card_range, nsmul_eq_mul, Nat.cast_add] using
    (sum_mixedVariableWeight_mul N θ (fun _ => 1)).trans (by
      simp [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, hn, hs])

/-- The actual variable degree law for ((1-	heta)L_N + 	heta L_{N+1}). -/
noncomputable def mixedVariableDegreeLaw (K : ℕ) {N : ℕ} (hN : 0 < N)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : DegreeLaw (ULift.{v} (Fin (N + 1))) where
  shift i := K + i.down.val - 1
  weight i := ENNReal.ofReal (mixedVariableWeight N θ i.down.val)
  total := by
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i : ULift.{v} (Fin (N + 1)) =>
      mixedVariableWeight N θ i.down.val) (fun i _ => mixedVariableWeight_nonneg hθ i.down.val)]
    have h : (∑ i : ULift.{v} (Fin (N + 1)), mixedVariableWeight N θ i.down.val) = 1 :=
      ((Equiv.sum_comp (Equiv.ulift : ULift.{v} (Fin (N + 1)) ≃ Fin (N + 1))
        (fun i : Fin (N + 1) => mixedVariableWeight N θ i.val)).trans
        (Fin.sum_univ_eq_sum_range (mixedVariableWeight N θ) (N + 1))).trans
        (sum_mixedVariableWeight N hN θ)
    rw [h, ENNReal.ofReal_one]

/-- The actual mixed variable update has the weighted telescoping gain of the
two finite flat blocks. -/
theorem variableGain_mixedVariableUpdate (c : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (variableUpdate (mixedVariableDegreeLaw K hN hθ) c b).variableGain b =
      (1 - θ) * flatGain K N (repeatedEntropy c b) + θ * flatGain K (N + 1) (repeatedEntropy c b) := by
  rw [variableUpdate, variableGain_mixture_left _ b hb]
  let f (i : ℕ) := repeatedEntropy c b (K + i) - repeatedEntropy c b (K + i + 1)
  calc
    _ = ∑ i : ULift.{v} (Fin (N + 1)), mixedVariableWeight N θ i.down.val * f i.down.val := by
      apply sum_congr rfl
      intro i _
      change (ENNReal.ofReal (mixedVariableWeight N θ i.down.val)).toReal *
        (c.variableNode (b.variablePower (K + i.down.val - 1))).variableGain b = _
      rw [ENNReal.toReal_ofReal (mixedVariableWeight_nonneg hθ i.down.val)]
      congr 1
      dsimp only [f]
      have he : K + i.down.val = K + i.down.val - 1 + 1 := by omega
      rw [repeatedEntropy_drop, he, Nat.add_sub_cancel]
    _ = ∑ i ∈ range (N + 1), mixedVariableWeight N θ i * f i :=
      (Equiv.sum_comp (Equiv.ulift : ULift.{v} (Fin (N + 1)) ≃ Fin (N + 1))
        (fun i : Fin (N + 1) => mixedVariableWeight N θ i.val * f i.val)).trans
        (Fin.sum_univ_eq_sum_range (fun i => mixedVariableWeight N θ i * f i) (N + 1))
    _ = _ := by
      rw [sum_mixedVariableWeight_mul, flatGain, flatGain, Nat.cast_add, Nat.cast_one]

/-- The variable-side gain estimate for the actual mixed degree update once
the incoming check moment dominates the last check monomial. -/
theorem variableGain_mixedVariableUpdate_upper (c : BinaryObservation Y) (b : BinaryObservation Z)
    (hb : b.IsOutputSymmetric) {q s r : ℝ} (hq : 0 < q) (hs : q / 2 ≤ s) (hs₁ : s ≤ 1)
    (hc : c.entropy ≤ s) (hr : r ∈ Set.Icc (0 : ℝ) 1) {K N m M : ℕ}
    (hK : 2 ≤ K) (hN : 0 < N) (hm : 1 ≤ m) (hM : m ≤ M)
    (hKpow : (2 : ℝ) ^ (1 - (K : ℝ) / 2) ≤ q / 2)
    (hKprod : 1 ≤ (K : ℝ) * firstEntropyCoefficient * (q / 4)^2) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hbM : r^M ≤ b.moment 1) :
    (variableUpdate (mixedVariableDegreeLaw K hN hθ) c b).variableGain b ≤
      s * (M : ℝ) / ((N : ℝ) * m) * (1 - r^m) := by
  rw [variableGain_mixedVariableUpdate c b hb (by omega) hN hθ]
  refine mixedVariableGainUpper (by linarith only [hq, hs]) (b.moment_le_one 1) hr hθ hN hm hM hbM
    (repeatedEntropy c b) (fun i => ?_) (repeatedEntropy_contraction c b hb hq hs hs₁ hc hK hKpow hKprod)
  cases i with
  | zero => exact c.entropy_nonneg
  | succ i => exact (c.variableNode (b.variablePower i)).entropy_nonneg

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
