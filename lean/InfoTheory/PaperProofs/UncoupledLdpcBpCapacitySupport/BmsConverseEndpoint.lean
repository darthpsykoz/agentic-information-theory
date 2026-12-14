import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsVariableContraction

/-! Right-endpoint estimate for the check-polynomial sum in the BMS converse. -/

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

variable {J : Type*} [Fintype J]

/-- The polynomial represented by a finite edge-degree law. -/
noncomputable def DegreeLaw.polynomial (ρ : DegreeLaw J) (r : ℝ) : ℝ :=
  ∑ j, (ρ.weight j).toReal * r ^ (ρ.shift j + 1)

/-- The integral of the degree polynomial on the unit interval. -/
noncomputable def DegreeLaw.polynomialIntegral (ρ : DegreeLaw J) : ℝ :=
  ∑ j, (ρ.weight j).toReal / ((ρ.shift j + 2 : ℕ) : ℝ)

/-- The finite formula agrees with the integral of the degree polynomial. -/
theorem DegreeLaw.integral_polynomial (ρ : DegreeLaw J) :
    (∫ z in (0 : ℝ)..1, ρ.polynomial z) = ρ.polynomialIntegral := by
  unfold DegreeLaw.polynomial DegreeLaw.polynomialIntegral
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
    left
    ring
  · exact fun i _ =>
      (continuous_const.mul (continuous_id.pow (ρ.shift i + 1))).intervalIntegrable _ _

universe v
variable {Y : Type v} [MeasurableSpace Y]

/-- The extrinsic check moment of independent parity observations is the
corresponding power of the incoming moment. -/
theorem moment_checkPower (a : BinaryObservation Y) (n k : ℕ) :
    (a.checkPower n).moment k = (a.moment k) ^ (n + 1) := by
  induction n with
  | zero => change a.moment k = a.moment k ^ 1; exact (pow_one _).symm
  | succ n ih =>
      change (a.check (a.checkPower n)).moment k = a.moment k ^ (n + 1 + 1)
      rw [moment_check, ih, pow_succ' _ (n + 1)]

/-- Applying the degree polynomial to an input moment gives the actual check
mixture moment. -/
theorem moment_checkUpdate {J : Type v} [Fintype J] (ρ : DegreeLaw J)
    (a : BinaryObservation Y) (k : ℕ) :
    (checkUpdate ρ a).moment k = ρ.polynomial (a.moment k) := by
  rw [checkUpdate, moment_mixture]
  unfold DegreeLaw.polynomial
  exact sum_congr rfl fun j _ => by rw [moment_checkPower]

private noncomputable def checkPotential (n : ℕ) (r : ℝ) : ℝ :=
  r^n - (n : ℝ) / ((n : ℝ) + 1) * r^(n + 1)

private theorem pow_increment_ge_tangent {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    ((n : ℝ) + 1) * ((b - a) * a^n) ≤ b^(n + 1) - a^(n + 1) := by
  rw [← geom_sum₂_mul b a (n + 1), mul_left_comm, mul_comm (b - a)]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
  have hsum : (∑ _i ∈ range (n + 1), a^n) ≤
      ∑ i ∈ range (n + 1), b^i * a^(n + 1 - 1 - i) := by
    apply sum_le_sum
    intro i hi
    have hin : i ≤ n := by have := mem_range.mp hi; omega
    rw [Nat.add_sub_cancel, ← Nat.add_sub_of_le hin, pow_add]
    simp only [Nat.add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) (pow_nonneg ha _)
  simpa [sum_const, card_range, nsmul_eq_mul, Nat.cast_add] using hsum

private theorem checkPotential_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (1 - b) * (b^n - a^n) ≤ checkPotential n b - checkPotential n a := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h := pow_increment_ge_tangent ha hab n
  apply (mul_le_mul_iff_of_pos_left hn).mp
  unfold checkPotential
  rw [show b^(n + 1) = b^n * b by rw [pow_succ],
    show a^(n + 1) = a^n * a by rw [pow_succ]] at h ⊢
  field_simp
  nlinarith only [h]

private theorem checkPotential_le_endpoint {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    checkPotential n r ≤ 1 / ((n : ℝ) + 1) := by
  have h := checkPotential_step hr.1 hr.2 n
  simp only [sub_self, zero_mul, sub_nonneg] at h
  refine h.trans_eq ?_
  unfold checkPotential
  rw [one_pow, one_pow, mul_one]
  field_simp
  ring

private theorem monomial_rightEndpoint_sum {r : ℕ → ℝ} (hr : Monotone r) (hzero : r 0 = 0)
    (h₁ : ∀ t, r t ≤ 1) {n : ℕ} (hn : 0 < n) (T : ℕ) :
    (∑ t ∈ range T, (1 - r (t + 1)) * (r (t + 1)^n - r t^n)) ≤ 1 / ((n : ℝ) + 1) := by
  have h r' : 0 ≤ r r' := hzero ▸ hr (Nat.zero_le r')
  calc
    _ ≤ ∑ t ∈ range T, (checkPotential n (r (t + 1)) - checkPotential n (r t)) := by
      exact sum_le_sum fun t _ => checkPotential_step (h t) (hr (Nat.le_succ t)) n
    _ = checkPotential n (r T) := by
      have hs := sum_range_sub (fun t => checkPotential n (r t)) T
      rw [hzero] at hs
      have hz : checkPotential n 0 = 0 := by
        simp [checkPotential, zero_pow hn.ne', zero_pow (Nat.succ_ne_zero n)]
      simpa only [hz, sub_zero] using hs
    _ ≤ _ := checkPotential_le_endpoint ⟨h T, h₁ T⟩ n

/-- The right-endpoint check-polynomial bound used in the density-evolution
converse on every finite increasing trajectory. -/
theorem DegreeLaw.rightEndpoint_sum_le (ρ : DegreeLaw J) {r : ℕ → ℝ} (hr : Monotone r)
    (hzero : r 0 = 0) (h₁ : ∀ t, r t ≤ 1) (T : ℕ) :
    (∑ t ∈ range T, (1 - r (t + 1)) * (ρ.polynomial (r (t + 1)) - ρ.polynomial (r t))) ≤
      ρ.polynomialIntegral := by
  unfold DegreeLaw.polynomial DegreeLaw.polynomialIntegral
  simp_rw [← sum_sub_distrib, ← mul_sub, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  have ht := monomial_rightEndpoint_sum hr hzero h₁ (Nat.succ_pos (ρ.shift j)) T
  calc
    _ = (ρ.weight j).toReal * ∑ t ∈ range T,
      (1 - r (t + 1)) * (r (t + 1) ^ (ρ.shift j + 1) - r t ^ (ρ.shift j + 1)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        ring
    _ ≤ _ := ?_
  have hden : ((ρ.shift j + 1 : ℕ) : ℝ) + 1 = ((ρ.shift j + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hden] at ht
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left ht ENNReal.toReal_nonneg

/-- Apply the converse's right-endpoint bound to each actual check-moment
trajectory, with the index zero preceding the first check update. -/
theorem densityCheck_rightEndpoint_sum_le {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y) (k T : ℕ) :
    let r : ℕ → ℝ := fun t => match t with
      | 0 => 0
      | n + 1 => (densityVariable lam ρ c n).channel.moment k
    let u : ℕ → ℝ := fun t => match t with
      | 0 => 0
      | n + 1 => (densityCheck lam ρ c n).channel.moment k
    (∑ t ∈ range T, (1 - r (t + 1)) * (u (t + 1) - u t)) ≤ ρ.polynomialIntegral := by
  intro r u
  have hu (t : ℕ) : u t = ρ.polynomial (r t) := by
    cases t with
    | zero =>
        change 0 = ∑ j, (ρ.weight j).toReal * (0 : ℝ) ^ (ρ.shift j + 1)
        simp
    | succ t =>
        exact moment_checkUpdate ρ (densityVariable lam ρ c t).channel k
  have hr : Monotone r := by
    apply monotone_nat_of_le_succ
    intro t
    cases t with
    | zero => exact (densityVariable lam ρ c 0).channel.moment_nonneg k
    | succ t => exact densityVariable_moment_monotone lam ρ c k (Nat.le_succ t)
  have hr₁ (t : ℕ) : r t ≤ 1 := by
    cases t with
    | zero => exact zero_le_one
    | succ t => exact (densityVariable lam ρ c t).channel.moment_le_one k
  simp_rw [hu]
  exact ρ.rightEndpoint_sum_le hr rfl hr₁ T

/-- Upgrading a single incoming observation contributes the difference of
the two moment expansions, with the same channel supplying all other inputs. -/
theorem hasSum_entropy_drop_of_replaced_observation {Z W : Type v}
    [MeasurableSpace Z] [MeasurableSpace W]
    (a : BinaryObservation Y) (b : BinaryObservation Z) (b' : BinaryObservation W)
    (hb : b.IsOutputSymmetric) (hb' : b'.IsOutputSymmetric) :
    HasSum (fun n : ℕ => entropyCoefficient n * (1 - a.moment (n + 1)) *
        (b'.moment (n + 1) - b.moment (n + 1)))
      ((a.variableNode b).entropy - (a.variableNode b').entropy) := by
  have h := (a.hasSum_variableGain b' hb').sub (a.hasSum_variableGain b hb)
  convert h using 1
  · funext n
    ring
  · unfold variableGain
    ring

/-- The entropy drop from replacing one incoming observation can only get
smaller when the other observations already contain more information. -/
theorem entropy_drop_of_replaced_observation_le {U Z W : Type v}
    [MeasurableSpace U] [MeasurableSpace Z] [MeasurableSpace W]
    {a : BinaryObservation Y} {a' : BinaryObservation U}
    {b : BinaryObservation Z} {b' : BinaryObservation W}
    (ha : a'.DegradesTo a) (h : b'.DegradesTo b) (hb : b.IsOutputSymmetric) (hb' : b'.IsOutputSymmetric) :
    (a'.variableNode b).entropy - (a'.variableNode b').entropy ≤
      (a.variableNode b).entropy - (a.variableNode b').entropy := by
  have hSum := hasSum_entropy_drop_of_replaced_observation a b b' hb hb'
  have hSum' := hasSum_entropy_drop_of_replaced_observation a' b b' hb hb'
  rw [← hSum.tsum_eq, ← hSum'.tsum_eq]
  refine hSum'.summable.tsum_le_tsum (fun n => ?_) hSum.summable
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (moment_le_of_degradesTo ha (n + 1)) 1) (entropyCoefficient_nonneg n))
    (sub_nonneg.mpr (moment_le_of_degradesTo h (n + 1)))

/-- The entropy functional (F) from the converse, weighted by the
node-perspective coefficients (lambda_d/d). -/
noncomputable def nodePerspectiveEntropy {I : Type v} [Fintype I] {Z : Type v} [MeasurableSpace Z]
    (lam : DegreeLaw I) (c : BinaryObservation Y) (b : BinaryObservation Z) : ℝ :=
  ∑ i, ((lam.weight i).toReal / ((lam.shift i + 2 : ℕ) : ℝ)) *
    repeatedEntropy c b (lam.shift i + 2)

private theorem repeatedEntropy_nonneg {Z : Type v} [MeasurableSpace Z]
    (c : BinaryObservation Y) (b : BinaryObservation Z) (n : ℕ) :
    0 ≤ repeatedEntropy c b n := by
  cases n with
  | zero => exact c.entropy_nonneg
  | succ n => exact (c.variableNode (b.variablePower n)).entropy_nonneg

/-- The node-perspective entropy is bounded by the next variable entropy. -/
theorem nodePerspectiveEntropy_le_variableUpdate {I : Type v} [Fintype I]
    {Z : Type v} [MeasurableSpace Z] (lam : DegreeLaw I)
    (c : BinaryObservation Y) (b : BinaryObservation Z) (hb : b.IsOutputSymmetric) :
    0 ≤ nodePerspectiveEntropy lam c b ∧
      nodePerspectiveEntropy lam c b ≤ (variableUpdate lam c b).entropy := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))
      (repeatedEntropy_nonneg c b _)
  · rw [variableUpdate, entropy_mixture]
    unfold nodePerspectiveEntropy
    apply sum_le_sum
    intro i _
    have hn : (1 : ℝ) ≤ ((lam.shift i + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ lam.shift i + 2 by omega)
    have hdrop := repeatedEntropy_drop c b (lam.shift i + 1)
    have hnonneg := (c.variableNode (b.variablePower (lam.shift i))).variableGain_nonneg b hb
    have hle : repeatedEntropy c b (lam.shift i + 2) ≤ repeatedEntropy c b (lam.shift i + 1) := by
      exact sub_nonneg.mp (hdrop.trans_ge hnonneg)
    calc
      _ ≤ (lam.weight i).toReal * repeatedEntropy c b (lam.shift i + 2) :=
        mul_le_mul_of_nonneg_right (div_le_self ENNReal.toReal_nonneg hn) (repeatedEntropy_nonneg c b _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg

/-- If the variable-to-check entropy vanishes, the node-perspective entropy
in the converse vanishes with it. -/
theorem tendsto_nodePerspectiveEntropy_of_decodes {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y) (hc : c.IsOutputSymmetric)
    (h : Tendsto (fun t => (densityVariable lam ρ c t).channel.entropy) atTop (𝓝 0)) :
    Tendsto (fun t => nodePerspectiveEntropy lam c (densityCheck lam ρ c t).channel) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp (tendsto_add_atTop_nat 1))
    (fun t => (nodePerspectiveEntropy_le_variableUpdate lam c _
      (densityCheck_outputSymmetric lam ρ c hc t)).1)
    (fun t => (nodePerspectiveEntropy_le_variableUpdate lam c _
      (densityCheck_outputSymmetric lam ρ c hc t)).2)

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
