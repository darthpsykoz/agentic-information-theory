import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsMixtures

/-! Density evolution on the actual product and disjoint-union conditional laws. -/

open MeasureTheory ENNReal
open scoped BigOperators

namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

universe u
variable {Y Z : Type u} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Output of an extrinsic convolution of `n + 1` copies. -/
def PowerOutput (Y : Type u) : ℕ → Type u
  | 0 => Y
  | n + 1 => Y × PowerOutput Y n

instance powerOutputMeasurable (Y : Type u) [MeasurableSpace Y] (n : ℕ) :
    MeasurableSpace (PowerOutput Y n) :=
  match n with
  | 0 => ‹MeasurableSpace Y›
  | n + 1 => @Prod.instMeasurableSpace Y (PowerOutput Y n) ‹_› (powerOutputMeasurable Y n)

/-- Independent conditional observations of one bit from `n + 1` copies. -/
noncomputable def variablePower (a : BinaryObservation Y) :
    (n : ℕ) → BinaryObservation (PowerOutput Y n)
  | 0 => a
  | n + 1 => a.variableNode (variablePower a n)

/-- Independent observations of `n + 1` uniform bits given their parity. -/
noncomputable def checkPower (a : BinaryObservation Y) :
    (n : ℕ) → BinaryObservation (PowerOutput Y n)
  | 0 => a
  | n + 1 => a.check (checkPower a n)

theorem variablePower_outputSymmetric (a : BinaryObservation Y) (ha : a.IsOutputSymmetric)
    (n : ℕ) : (a.variablePower n).IsOutputSymmetric := by
  induction n with
  | zero => exact ha
  | succ n ih => exact variableNode_outputSymmetric ha ih

theorem checkPower_outputSymmetric (a : BinaryObservation Y) (ha : a.IsOutputSymmetric)
    (n : ℕ) : (a.checkPower n).IsOutputSymmetric := by
  induction n with
  | zero => exact ha
  | succ n ih => exact check_outputSymmetric (a.checkPower n) ha

theorem DegradesTo.variablePower {a : BinaryObservation Y} {b : BinaryObservation Z}
    (hab : a.DegradesTo b) (n : ℕ) : (a.variablePower n).DegradesTo (b.variablePower n) := by
  induction n with
  | zero => exact hab
  | succ n ih => exact hab.variableNode ih

theorem DegradesTo.checkPower {a : BinaryObservation Y} {b : BinaryObservation Z}
    (hab : a.DegradesTo b) (n : ℕ) : (a.checkPower n).DegradesTo (b.checkPower n) := by
  induction n with
  | zero => exact hab
  | succ n ih => exact hab.check ih

/-- A finite edge-degree distribution. `shift i + 1` is the number of incoming
extrinsic messages in branch `i`. -/
structure DegreeLaw (I : Type u) [Fintype I] where
  shift : I → ℕ
  weight : I → ℝ≥0∞
  total : ∑ i, weight i = 1

variable {I J : Type u} [Fintype I] [Fintype J]

/-- Check update by independent parity convolutions and a random degree. -/
noncomputable def checkUpdate (ρ : DegreeLaw J) (a : BinaryObservation Y) :
    BinaryObservation (Sigma fun j : J => PowerOutput Y (ρ.shift j)) :=
  mixture (fun j => a.checkPower (ρ.shift j)) ρ.weight ρ.total

/-- Variable update by independent same-bit observations from the channel and
incoming messages, followed by a random choice of degree. -/
noncomputable def variableUpdate (lam : DegreeLaw I) (c : BinaryObservation Y)
    (b : BinaryObservation Z) :
    BinaryObservation (Sigma fun i : I => Y × PowerOutput Z (lam.shift i)) :=
  mixture (fun i => c.variableNode (b.variablePower (lam.shift i))) lam.weight lam.total

theorem checkUpdate_outputSymmetric (ρ : DegreeLaw J) (a : BinaryObservation Y)
    (ha : a.IsOutputSymmetric) : (checkUpdate ρ a).IsOutputSymmetric :=
  mixture_outputSymmetric _ ρ.weight ρ.total (fun j => a.checkPower_outputSymmetric ha (ρ.shift j))

theorem variableUpdate_outputSymmetric (lam : DegreeLaw I) (c : BinaryObservation Y)
    (b : BinaryObservation Z) (hc : c.IsOutputSymmetric) (hb : b.IsOutputSymmetric) :
    (variableUpdate lam c b).IsOutputSymmetric :=
  mixture_outputSymmetric _ lam.weight lam.total
    (fun i => variableNode_outputSymmetric hc (b.variablePower_outputSymmetric hb (lam.shift i)))

theorem DegradesTo.checkUpdate {a : BinaryObservation Y} {b : BinaryObservation Z}
    (h : a.DegradesTo b) (ρ : DegreeLaw J) :
    (checkUpdate ρ a).DegradesTo (checkUpdate ρ b) :=
  mixture_degradesTo _ _ ρ.weight ρ.total (fun j => h.checkPower (ρ.shift j))

theorem DegradesTo.variableUpdate {U : Type u} [MeasurableSpace U]
    {a : BinaryObservation Z} {b : BinaryObservation U} (h : a.DegradesTo b)
    (lam : DegreeLaw I) (c : BinaryObservation Y) :
    (variableUpdate lam c a).DegradesTo (variableUpdate lam c b) :=
  mixture_degradesTo _ _ lam.weight lam.total
    (fun i => (degradesTo_refl c).variableNode (h.variablePower (lam.shift i)))

/-- Forget the random degree and all incoming messages after a variable update. -/
theorem variableUpdate_degradesTo_channel (lam : DegreeLaw I) (c : BinaryObservation Y)
    (b : BinaryObservation Z) : (variableUpdate lam c b).DegradesTo c :=
  (mixture_degradesTo _ (fun _ => c) lam.weight lam.total
    (fun i => variableNode_degradesTo_first c (b.variablePower (lam.shift i)))).trans
    (mixture_constant_degradesTo c lam.weight lam.total)

/-- An observation together with its possibly time-dependent output space. -/
structure PackedObservation where
  Output : Type u
  measurableOutput : MeasurableSpace Output
  channel : @BinaryObservation Output measurableOutput

attribute [instance] PackedObservation.measurableOutput

/-- Variable-to-check channel after `t` full density-evolution updates. -/
noncomputable def densityVariable (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y) :
    ℕ → PackedObservation
  | 0 => ⟨Y, inferInstance, c⟩
  | t + 1 => ⟨_, inferInstance, variableUpdate lam c (checkUpdate ρ (densityVariable lam ρ c t).channel)⟩

/-- Check-to-variable channel at density-evolution time `t`. -/
noncomputable def densityCheck (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y)
    (t : ℕ) : PackedObservation :=
  ⟨_, inferInstance, checkUpdate ρ (densityVariable lam ρ c t).channel⟩

/-- Every variable-to-check message channel is BMS when the original channel is BMS. -/
theorem densityVariable_outputSymmetric (lam : DegreeLaw I) (ρ : DegreeLaw J)
    (c : BinaryObservation Y) (hc : c.IsOutputSymmetric) (t : ℕ) :
    (densityVariable lam ρ c t).channel.IsOutputSymmetric := by
  induction t with
  | zero => exact hc
  | succ t ih =>
      exact variableUpdate_outputSymmetric lam c _ hc (checkUpdate_outputSymmetric ρ _ ih)

/-- Every check-to-variable message channel is BMS when the original channel is BMS. -/
theorem densityCheck_outputSymmetric (lam : DegreeLaw I) (ρ : DegreeLaw J)
    (c : BinaryObservation Y) (hc : c.IsOutputSymmetric) (t : ℕ) :
    (densityCheck lam ρ c t).channel.IsOutputSymmetric :=
  checkUpdate_outputSymmetric ρ _ (densityVariable_outputSymmetric lam ρ c hc t)

/-- Consecutive variable messages improve in the physical degradation order. -/
theorem densityVariable_degradesTo (lam : DegreeLaw I) (ρ : DegreeLaw J)
    (c : BinaryObservation Y) (t : ℕ) :
    (densityVariable lam ρ c (t + 1)).channel.DegradesTo (densityVariable lam ρ c t).channel := by
  induction t with
  | zero => exact variableUpdate_degradesTo_channel lam c _
  | succ t h => exact (h.checkUpdate ρ).variableUpdate lam c

/-- Consecutive check messages improve in the physical degradation order. -/
theorem densityCheck_degradesTo (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y)
    (t : ℕ) :
    (densityCheck lam ρ c (t + 1)).channel.DegradesTo (densityCheck lam ρ c t).channel :=
  (densityVariable_degradesTo lam ρ c t).checkUpdate ρ

/-- The variable-to-check entropy is nonincreasing along density evolution. -/
theorem densityVariable_entropy_antitone (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y) :
    Antitone (fun t => (densityVariable lam ρ c t).channel.entropy) :=
  antitone_nat_of_succ_le (fun t => entropy_le_of_degradesTo (densityVariable_degradesTo lam ρ c t))

/-- All even variable-to-check reliability moments increase along density evolution. -/
theorem densityVariable_moment_monotone (lam : DegreeLaw I) (ρ : DegreeLaw J) (c : BinaryObservation Y)
    (k : ℕ) : Monotone (fun t => (densityVariable lam ρ c t).channel.moment k) :=
  monotone_nat_of_le_succ (fun t => moment_le_of_degradesTo (densityVariable_degradesTo lam ρ c t) k)

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
