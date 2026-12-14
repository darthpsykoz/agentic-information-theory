import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsConverseEndpoint

/-! Replacing each observation in a variable-node block for the BMS converse. -/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

universe v

variable {Y Z W : Type v} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

private theorem degradesTo_mapEquiv (a : BinaryObservation Y) (f : Y ≃ᵐ Z) :
    a.DegradesTo (a.mapEquiv f) :=
  ⟨Kernel.deterministic f f.measurable, inferInstance,
    Measure.deterministic_comp_eq_map f.measurable,
    Measure.deterministic_comp_eq_map f.measurable⟩

private theorem mapEquiv_degradesTo (a : BinaryObservation Y) (f : Y ≃ᵐ Z) :
    (a.mapEquiv f).DegradesTo a := by
  have h : (a.mapEquiv f).mapEquiv f.symm = a := by
    apply eq_of_laws
    · change (a.plus.map f).map f.symm = _
      rw [Measure.map_map f.symm.measurable f.measurable, f.symm_comp_self, Measure.map_id]
    · change (a.minus.map f).map f.symm = _
      rw [Measure.map_map f.symm.measurable f.measurable, f.symm_comp_self, Measure.map_id]
  have hback := degradesTo_mapEquiv (a.mapEquiv f) f.symm
  rwa [h] at hback

private def pack (a : BinaryObservation Y) : PackedObservation.{v} :=
  ⟨Y, ‹_›, a⟩

private noncomputable def append (a b : PackedObservation.{v}) : PackedObservation.{v} :=
  pack (a.channel.variableNode b.channel)

private noncomputable def repeatAppend (a b : PackedObservation.{v}) : ℕ → PackedObservation.{v}
  | 0 => a
  | n + 1 => append (repeatAppend a b n) b

private def rel (a b : PackedObservation.{v}) : Prop :=
  a.channel.DegradesTo b.channel ∧ b.channel.DegradesTo a.channel

private theorem rel_refl (a : PackedObservation.{v}) : rel a a :=
  ⟨degradesTo_refl a.channel, degradesTo_refl a.channel⟩

private theorem rel_trans {a b c : PackedObservation.{v}} (hab : rel a b)
    (hbc : rel b c) : rel a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

private theorem rel_append {a b c d : PackedObservation.{v}} (hab : rel a b) (hcd : rel c d) :
    rel (append a c) (append b d) :=
  ⟨hab.1.variableNode hcd.1, hab.2.variableNode hcd.2⟩

private theorem rel_entropy {a b : PackedObservation.{v}} (h : rel a b) :
    a.channel.entropy = b.channel.entropy :=
  le_antisymm (entropy_le_of_degradesTo h.1) (entropy_le_of_degradesTo h.2)

private theorem rel_assoc (a b d : PackedObservation.{v}) :
    rel (append (append a b) d) (append a (append b d)) := by
  let f : ((a.Output × b.Output) × d.Output) ≃ᵐ a.Output × (b.Output × d.Output) :=
    MeasurableEquiv.prodAssoc
  have h : ((a.channel.variableNode b.channel).variableNode d.channel).mapEquiv f =
      a.channel.variableNode (b.channel.variableNode d.channel) :=
    eq_of_laws Measure.prodAssoc_prod Measure.prodAssoc_prod
  let x := (a.channel.variableNode b.channel).variableNode d.channel
  let y := a.channel.variableNode (b.channel.variableNode d.channel)
  change x.DegradesTo y ∧ y.DegradesTo x
  change x.mapEquiv f = y at h
  rw [← h]
  exact ⟨degradesTo_mapEquiv x f, mapEquiv_degradesTo x f⟩

private theorem rel_swap (a b : PackedObservation.{v}) : rel (append a b) (append b a) := by
  let f : (a.Output × b.Output) ≃ᵐ b.Output × a.Output := MeasurableEquiv.prodComm
  have h : (a.channel.variableNode b.channel).mapEquiv f = b.channel.variableNode a.channel :=
    eq_of_laws Measure.prod_swap Measure.prod_swap
  let x := a.channel.variableNode b.channel
  let y := b.channel.variableNode a.channel
  change x.DegradesTo y ∧ y.DegradesTo x
  change x.mapEquiv f = y at h
  rw [← h]
  exact ⟨degradesTo_mapEquiv x f, mapEquiv_degradesTo x f⟩

private theorem rel_swap_suffix (a b d : PackedObservation.{v}) :
    rel (append (append a b) d) (append (append a d) b) :=
  rel_trans (rel_assoc a b d) (rel_trans (rel_append (rel_refl a) (rel_swap b d))
    (rel_assoc a d b).symm)

private theorem rel_repeatAppend_append (a b d : PackedObservation.{v}) (n : ℕ) :
    rel (repeatAppend (append a d) b n) (append (repeatAppend a b n) d) := by
  induction n with
  | zero => exact rel_refl _
  | succ n ih =>
      exact rel_trans (rel_append ih (rel_refl b)) (rel_swap_suffix _ d b)

private theorem repeatedGainBound (a b b' : PackedObservation.{v})
    (h : b'.channel.DegradesTo b.channel) (hb : b.channel.IsOutputSymmetric)
    (hb' : b'.channel.IsOutputSymmetric) (n : ℕ) :
    (repeatAppend a b (n + 1)).channel.entropy - (repeatAppend a b' (n + 1)).channel.entropy ≤
      ((n : ℝ) + 1) * ((append (repeatAppend a b n) b).channel.entropy -
        (append (repeatAppend a b n) b').channel.entropy) := by
  induction n generalizing a with
  | zero =>
      simp only [repeatAppend, Nat.cast_zero, zero_add, one_mul]
      exact le_rfl
  | succ n ih =>
      let a₀ := repeatAppend a b (n + 1)
      let a₁ := repeatAppend a b' (n + 1)
      let D₀ := a₀.channel.variableNode b.channel
      let D₁ := a₀.channel.variableNode b'.channel
      let D₂ := a₁.channel.variableNode b'.channel
      have hUpgrade : (repeatAppend (append a b') b n).channel.DegradesTo a₀.channel :=
        (rel_repeatAppend_append a b b' n).1.trans
          ((degradesTo_refl (repeatAppend a b n).channel).variableNode h)
      have hinc := entropy_drop_of_replaced_observation_le hUpgrade h hb hb'
      have hOld := rel_entropy (rel_repeatAppend_append a b b' (n + 1))
      have hNew := rel_entropy (rel_repeatAppend_append a b' b' (n + 1))
      have hStep := ih (append a b')
      rw [hOld, hNew] at hStep
      change D₁.entropy - D₂.entropy ≤ ((n : ℝ) + 1) * _ at hStep
      have hstep := hStep.trans (mul_le_mul_of_nonneg_left hinc (by positivity))
      change D₀.entropy - D₂.entropy ≤ (((n + 1 : ℕ) : ℝ) + 1) * (D₀.entropy - D₁.entropy)
      push_cast
      linarith only [hstep]

private theorem rel_repeatAppend_variablePower (c : BinaryObservation Y) (b : BinaryObservation Z)
    (n : ℕ) :
    rel (repeatAppend (pack c) (pack b) (n + 1)) (pack (c.variableNode (b.variablePower n))) := by
  induction n with
  | zero => exact rel_refl _
  | succ n ih =>
      exact rel_trans (rel_append ih (rel_refl (pack b)))
        (rel_trans (rel_assoc (pack c) (pack (b.variablePower n)) (pack b))
          (rel_append (rel_refl (pack c)) (rel_swap (pack (b.variablePower n)) (pack b))))

private theorem repeatAppend_entropy (c : BinaryObservation Y) (b : BinaryObservation Z) (n : ℕ) :
    (repeatAppend (pack c) (pack b) n).channel.entropy = repeatedEntropy c b n := by
  cases n with
  | zero => rfl
  | succ n => exact rel_entropy (rel_repeatAppend_variablePower c b n)

private theorem repeatedEntropy_sub_le (c : BinaryObservation Y)
    {b : BinaryObservation Z} {b' : BinaryObservation W} (h : b'.DegradesTo b)
    (hb : b.IsOutputSymmetric) (hb' : b'.IsOutputSymmetric) (n : ℕ) :
    repeatedEntropy c b (n + 2) - repeatedEntropy c b' (n + 2) ≤
      ((n : ℝ) + 2) * (((c.variableNode (b.variablePower n)).variableNode b).entropy -
        ((c.variableNode (b.variablePower n)).variableNode b').entropy) := by
  have hStep := repeatedGainBound (pack c) (pack b) (pack b') h hb hb' (n + 1)
  change _ - _ ≤ (((n + 1 : ℕ) : ℝ) + 1) *
    (((repeatAppend (pack c) (pack b) (n + 1)).channel.variableNode b).entropy -
      ((repeatAppend (pack c) (pack b) (n + 1)).channel.variableNode b').entropy) at hStep
  rw [repeatAppend_entropy, repeatAppend_entropy] at hStep
  have hOld := rel_entropy (rel_append (rel_repeatAppend_variablePower c b n) (rel_refl (pack b)))
  have hNew := rel_entropy (rel_append (rel_repeatAppend_variablePower c b n) (rel_refl (pack b')))
  change ((repeatAppend (pack c) (pack b) (n + 1)).channel.variableNode b).entropy = _ at hOld
  change ((repeatAppend (pack c) (pack b) (n + 1)).channel.variableNode b').entropy = _ at hNew
  rw [hOld, hNew] at hStep
  have hn : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  rw [hn] at hStep
  exact hStep

/-- The node-perspective entropy drop from upgrading the incoming observation
is bounded by the gain increment evaluated at the previous variable update. -/
theorem nodePerspectiveEntropy_drop_le {I : Type v} [Fintype I] (lam : DegreeLaw I)
    (c : BinaryObservation Y) {b : BinaryObservation Z} {b' : BinaryObservation W}
    (h : b'.DegradesTo b) (hb : b.IsOutputSymmetric) (hb' : b'.IsOutputSymmetric) :
    nodePerspectiveEntropy lam c b - nodePerspectiveEntropy lam c b' ≤
      ((variableUpdate lam c b).variableNode b).entropy -
        ((variableUpdate lam c b).variableNode b').entropy := by
  let a (i : I) := c.variableNode (b.variablePower (lam.shift i))
  have hGain :
      ((variableUpdate lam c b).variableNode b).entropy -
          ((variableUpdate lam c b).variableNode b').entropy =
        ∑ i, (lam.weight i).toReal * (((a i).variableNode b).entropy -
          ((a i).variableNode b').entropy) := by
    calc
      _ = (variableUpdate lam c b).variableGain b' - (variableUpdate lam c b).variableGain b := by
        unfold variableGain
        ring
      _ = (∑ i, (lam.weight i).toReal * (a i).variableGain b') -
          ∑ i, (lam.weight i).toReal * (a i).variableGain b := by
        rw [variableUpdate, variableGain_mixture_left _ _ hb', variableGain_mixture_left _ _ hb]
      _ = _ := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        unfold variableGain
        ring
  rw [hGain]
  unfold nodePerspectiveEntropy
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sub]
  have hd : 0 < (lam.shift i : ℝ) + 2 := by positivity
  have hStep := mul_le_mul_of_nonneg_left (repeatedEntropy_sub_le c h hb hb' (lam.shift i))
    (div_nonneg (ENNReal.toReal_nonneg (a := lam.weight i)) hd.le)
  rw [Nat.cast_add, Nat.cast_ofNat]
  refine hStep.trans_eq ?_
  change _ = (lam.weight i).toReal * _
  rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']

/-- The useless initial check message, with the same constant output law
under either input sign. -/
private noncomputable def useless : BinaryObservation (PUnit.{v+1}) :=
  ⟨Measure.dirac PUnit.unit, Measure.dirac PUnit.unit, inferInstance, inferInstance⟩

private theorem useless_symmetric : useless.{v}.IsOutputSymmetric :=
  ⟨MeasurableEquiv.refl _, fun _ => rfl, Measure.map_id⟩

private theorem degradesTo_useless (a : BinaryObservation Y) : a.DegradesTo useless.{v} := by
  refine ⟨Kernel.deterministic (fun _ : Y => PUnit.unit) measurable_const, inferInstance, ?_, ?_⟩
  · rw [Measure.deterministic_comp_eq_map measurable_const, Measure.map_const, measure_univ, one_smul]
    rfl
  · rw [Measure.deterministic_comp_eq_map measurable_const, Measure.map_const, measure_univ, one_smul]
    rfl

private theorem useless_moment (k : ℕ) (hk : 0 < k) : useless.{v}.moment k = 0 := by
  have h (x : PUnit.{v+1}) : useless.{v}.reliability x = 0 := by
    unfold reliability posteriorMean
    change ((|((useless.{v}.plusDensity x).toReal - (useless.{v}.plusDensity x).toReal) / 2| : ℝ)) = 0
    simp
  unfold moment
  simp_rw [h, zero_pow (show 2 * k ≠ 0 by omega), integral_zero]

private theorem rel_append_useless (a : PackedObservation.{v}) :
    rel (append a (pack useless.{v})) a := by
  refine ⟨variableNode_degradesTo_first a.channel useless, ?_⟩
  change a.channel.DegradesTo (a.channel.variableNode useless.{v})
  let f : a.Output → a.Output × PUnit.{v+1} := fun x => (x, PUnit.unit)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  refine ⟨Kernel.deterministic f hf, inferInstance, ?_, ?_⟩
  · rw [Measure.deterministic_comp_eq_map hf]
    exact (Measure.prod_dirac (μ := a.channel.plus) PUnit.unit).symm
  · rw [Measure.deterministic_comp_eq_map hf]
    exact (Measure.prod_dirac (μ := a.channel.minus) PUnit.unit).symm

private theorem rel_repeatAppend_useless (a : PackedObservation.{v}) (n : ℕ) :
    rel (repeatAppend a (pack useless.{v}) n) a := by
  induction n with
  | zero => exact rel_refl a
  | succ n ih =>
      exact rel_trans (rel_append ih (rel_refl (pack useless.{v}))) (rel_append_useless a)

private theorem rel_variablePower_useless (c : BinaryObservation Y) (n : ℕ) :
    rel (pack (c.variableNode (useless.{v}.variablePower n))) (pack c) :=
  rel_trans (rel_repeatAppend_variablePower c useless n).symm (rel_repeatAppend_useless (pack c) (n + 1))

private theorem repeatedEntropy_useless (c : BinaryObservation Y) (n : ℕ) :
    repeatedEntropy c useless.{v} n = c.entropy :=
  (repeatAppend_entropy c useless n).symm.trans (rel_entropy (rel_repeatAppend_useless (pack c) n))

private theorem nodePerspectiveEntropy_useless {I : Type v} [Fintype I] (lam : DegreeLaw I)
    (c : BinaryObservation Y) : nodePerspectiveEntropy lam c useless.{v} = c.entropy * lam.polynomialIntegral := by
  unfold nodePerspectiveEntropy DegreeLaw.polynomialIntegral
  simp_rw [repeatedEntropy_useless]
  rw [mul_comm c.entropy, sum_mul]

private theorem moment_variableUpdate_useless {I : Type v} [Fintype I] (lam : DegreeLaw I)
    (c : BinaryObservation Y) (k : ℕ) :
    (variableUpdate lam c useless.{v}).moment k = c.moment k := by
  rw [variableUpdate, moment_mixture]
  calc
    _ = ∑ i, (lam.weight i).toReal * c.moment k := by
      apply sum_congr rfl
      intro i _
      have h := rel_variablePower_useless c (lam.shift i)
      exact congrArg (fun x => (lam.weight i).toReal * x)
        (le_antisymm (moment_le_of_degradesTo h.2 k) (moment_le_of_degradesTo h.1 k))
    _ = _ := by rw [← sum_mul, sum_weight_toReal lam.total, one_mul]

private noncomputable def initialCheck {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y) : ℕ → PackedObservation.{v}
  | 0 => pack useless
  | t + 1 => densityCheck lam ρ c t

private def initialMoment (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => m t

/-- If the actual BMS density evolution decodes, the channel entropy times the
variable integral is at most the check integral. -/
theorem entropy_mul_variableIntegral_le_checkIntegral_of_decodes
    {I J : Type v} [Fintype I] [Fintype J] (lam : DegreeLaw I) (ρ : DegreeLaw J)
    (c : BinaryObservation Y) (hc : c.IsOutputSymmetric)
    (hDecode : Tendsto (fun t => (densityVariable lam ρ c t).channel.entropy) atTop (𝓝 0)) :
    c.entropy * lam.polynomialIntegral ≤ ρ.polynomialIntegral := by
  let y := initialCheck lam ρ c
  let F (t : ℕ) := nodePerspectiveEntropy lam c (y t).channel
  let a (t : ℕ) := variableUpdate lam c (y t).channel
  let r (k : ℕ) := initialMoment (fun t => (densityVariable lam ρ c t).channel.moment (k + 1))
  let u (k : ℕ) := initialMoment (fun t => (densityCheck lam ρ c t).channel.moment (k + 1))
  let g (t k : ℕ) := entropyCoefficient k * (1 - r k (t + 1)) * (u k (t + 1) - u k t)
  let d (t : ℕ) := ((a t).variableNode (y t).channel).entropy -
    ((a t).variableNode (y (t + 1)).channel).entropy
  have hy (t : ℕ) : (y t).channel.IsOutputSymmetric := by
    cases t with
    | zero => exact useless_symmetric
    | succ t => exact densityCheck_outputSymmetric lam ρ c hc t
  have hyOrder (t : ℕ) : (y (t + 1)).channel.DegradesTo (y t).channel := by
    cases t with
    | zero => exact degradesTo_useless _
    | succ t => exact densityCheck_degradesTo lam ρ c t
  have hr (k t : ℕ) : (a t).moment (k + 1) = r k (t + 1) := by
    cases t with
    | zero => exact moment_variableUpdate_useless lam c (k + 1)
    | succ t => rfl
  have hu (k t : ℕ) : (y t).channel.moment (k + 1) = u k t := by
    cases t with
    | zero => exact useless_moment (k + 1) (Nat.succ_pos k)
    | succ t => rfl
  have hg (t : ℕ) : HasSum (g t) (d t) := by
    refine (hasSum_entropy_drop_of_replaced_observation (a t) (y t).channel
      (y (t + 1)).channel (hy t) (hy (t + 1))).congr_fun (fun k => ?_)
    dsimp [g]
    rw [hr, hu, hu]
  have hF (t : ℕ) : F t - F (t + 1) ≤ d t :=
    nodePerspectiveEntropy_drop_le lam c (hyOrder t) (hy t) (hy (t + 1))
  have hT (T : ℕ) : F 0 - F T ≤ ρ.polynomialIntegral := by
    have hgs := hasSum_sum (s := range T) fun t _ => hg t
    have hcs := hasSum_entropyCoefficient.mul_right ρ.polynomialIntegral
    calc
      _ = ∑ t ∈ range T, (F t - F (t + 1)) := (sum_range_sub' F T).symm
      _ ≤ ∑ t ∈ range T, d t := sum_le_sum fun t _ => hF t
      _ = ∑' k : ℕ, ∑ t ∈ range T, g t k := hgs.tsum_eq.symm
      _ ≤ ∑' k : ℕ, entropyCoefficient k * ρ.polynomialIntegral := by
        refine hgs.summable.tsum_le_tsum (fun k => ?_) hcs.summable
        change (∑ t ∈ range T, g t k) ≤ entropyCoefficient k * ρ.polynomialIntegral
        simp only [g, mul_assoc, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (densityCheck_rightEndpoint_sum_le lam ρ c (k + 1) T)
          (entropyCoefficient_nonneg k)
      _ = _ := by simpa only [one_mul] using hcs.tsum_eq
  have hF0 : F 0 = c.entropy * lam.polynomialIntegral := nodePerspectiveEntropy_useless lam c
  have hLim : Tendsto F atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp
    (tendsto_nodePerspectiveEntropy_of_decodes lam ρ c hc hDecode)
  have hLim' : Tendsto (fun T => F 0 - F T) atTop (𝓝 (c.entropy * lam.polynomialIntegral)) := by
    simpa only [hF0, sub_zero] using hLim.const_sub (F 0)
  exact le_of_tendsto hLim' (Eventually.of_forall hT)

/-- Every finite edge-degree distribution has a strictly positive integral. -/
theorem DegreeLaw.polynomialIntegral_pos {I : Type v} [Fintype I] (lam : DegreeLaw I) :
    0 < lam.polynomialIntegral := by
  have hTotal := sum_weight_toReal lam.total
  have hExists : ∃ i : I, 0 < (lam.weight i).toReal := by
    by_contra! h
    have hz : (∑ i, (lam.weight i).toReal) ≤ 0 := sum_nonpos fun i _ => h i
    linarith only [hTotal, hz]
  obtain ⟨i, hi⟩ := hExists
  exact sum_pos' (fun j _ => div_nonneg ENNReal.toReal_nonneg (by positivity))
    ⟨i, mem_univ i, div_pos hi (by positivity)⟩

/-- Theorem 2 for any finite irregular BMS density-evolution recursion.
The quotient is one minus the ensemble's design rate. -/
theorem entropy_le_capacity_of_decodes {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y) (hc : c.IsOutputSymmetric)
    (hDecode : Tendsto (fun t => (densityVariable lam ρ c t).channel.entropy) atTop (𝓝 0)) :
    c.entropy ≤ ρ.polynomialIntegral / lam.polynomialIntegral :=
  (le_div_iff₀ lam.polynomialIntegral_pos).mpr
    (entropy_mul_variableIntegral_le_checkIntegral_of_decodes lam ρ c hc hDecode)

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
