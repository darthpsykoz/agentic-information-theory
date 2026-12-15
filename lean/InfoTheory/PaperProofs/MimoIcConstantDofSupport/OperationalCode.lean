import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianEventContinuity
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual constant-channel finite codes and measurability of operational
rate feasibility. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Set Filter MeasureTheory
open scoped Topology

abbrev ConstantMimoChannel (K M N : ℕ) :=
  (Fin K × Fin K × Fin N × Fin M) → ℂ

abbrev MimoRealOutputIndex (K N n : ℕ) :=
  Fin K × Fin n × Fin N × Bool

/-- A code sends one independently uniform message per user. The decoder
sees only its own complex block of noisy received coordinates. -/
structure ConstantMimoCode (K M N n : ℕ) where
  messages : Fin K → ℕ
  messages_pos : ∀ i, 0 < messages i
  encode : ∀ i, Fin (messages i) → Fin n → Fin M → ℂ
  decode : ∀ j, (Fin n → Fin N → ℂ) → Fin (messages j)
  measurable_decode : ∀ j, Measurable (decode j)

/-- The actual per-codeword average power budget, cleared of the positive
blocklength denominator. -/
def ConstantMimoCode.RespectsPower {K M N n : ℕ} (code : ConstantMimoCode K M N n) (P : ℝ) : Prop :=
  ∀ i w, ∑ t, ∑ a, ‖code.encode i w t a‖^2 ≤ (n : ℝ)*P

/-- Convert the real quadratures to the given receiver’s complex observation. -/
def complexReceiveBlock {K N n : ℕ} (j : Fin K)
    (y : MimoRealOutputIndex K N n → ℝ) : Fin n → Fin N → ℂ :=
  fun t a => (y (j,t,a,false) : ℂ) + (y (j,t,a,true) : ℂ)*Complex.I

private theorem complexReceiveBlock_measurable {K N n : ℕ} (j : Fin K) :
    Measurable (complexReceiveBlock (N := N) (n := n) j) := by
  apply measurable_pi_iff.mpr
  intro t
  apply measurable_pi_iff.mpr
  intro a
  unfold complexReceiveBlock
  fun_prop

/-- Conditional Gaussian mean in real coordinates for a fixed tuple of
transmitted messages and a given constant channel. -/
def coherentMean {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (w : ∀ i, Fin (code.messages i)) (H : ConstantMimoChannel K M N) :
    MimoRealOutputIndex K N n → ℝ :=
  fun (j,t,b,re) =>
    let z := ∑ i, ∑ a, H (j,i,b,a) * code.encode i (w i) t a
    if re then z.im else z.re

theorem coherentMean_continuous {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (w : ∀ i, Fin (code.messages i)) : Continuous (coherentMean code w) := by
  apply continuous_pi
  rintro ⟨j,t,b,re⟩
  unfold coherentMean
  cases re <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · fun_prop
  · fun_prop

/-- A block error occurs when at least one receiver's decoded message
differs from its true message. -/
def mimoErrorRegion {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (w : ∀ i, Fin (code.messages i)) : Set (MimoRealOutputIndex K N n → ℝ) :=
  {y | ∃ j, code.decode j (complexReceiveBlock j y) ≠ w j}

theorem mimoErrorRegion_measurable {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (w : ∀ i, Fin (code.messages i)) : MeasurableSet (mimoErrorRegion code w) := by
  rw [show mimoErrorRegion code w =
    ⋃ j, (fun y => code.decode j (complexReceiveBlock j y)) ⁻¹' {w j}ᶜ by
      ext y
      simp [mimoErrorRegion]]
  exact MeasurableSet.iUnion (fun j => ((code.measurable_decode j).comp (complexReceiveBlock_measurable j))
    (measurableSet_singleton (w j)).compl)

noncomputable def ConstantMimoCode.averageError {K M N n : ℕ} (code : ConstantMimoCode K M N n)
    (H : ConstantMimoChannel K M N) : ℝ :=
  (∑ w : ∀ i, Fin (code.messages i), ∫ y in mimoErrorRegion code w,
      coherentGaussianDensity (coherentMean code w H) y) /
        (Fintype.card (∀ i, Fin (code.messages i)) : ℝ)

theorem ConstantMimoCode.continuous_averageError {K M N n : ℕ} (code : ConstantMimoCode K M N n) :
    Continuous code.averageError := by
  unfold ConstantMimoCode.averageError
  refine (continuous_finsetSum _ (fun w _ => ?_)).div_const _
  exact (coherentGaussianDensity_setIntegral_continuous (mimoErrorRegion code w)).comp
    (coherentMean_continuous code w)

/-- The open fixed-block event that some code meets the actual rate,
power and error constraints. -/
def mimoBlockFeasible {K M N : ℕ} (P : ℝ) (R : Fin K → ℝ) (ε : ℝ)
    (n : ℕ) (H : ConstantMimoChannel K M N) : Prop :=
  ∃ code : ConstantMimoCode K M N n, code.RespectsPower P ∧
    (∀ i, Real.exp ((n : ℝ)*R i) ≤ code.messages i) ∧ code.averageError H < ε

theorem mimoBlockFeasible_isOpen {K M N : ℕ} (P : ℝ) (R : Fin K → ℝ) (ε : ℝ) (n : ℕ) :
    IsOpen {H : ConstantMimoChannel K M N | mimoBlockFeasible P R ε n H} := by
  classical
  let B := fun code : ConstantMimoCode K M N n =>
    if code.RespectsPower P ∧ (∀ i, Real.exp ((n : ℝ)*R i) ≤ code.messages i)
    then code.averageError ⁻¹' Iio ε else ∅
  have he : {H : ConstantMimoChannel K M N | mimoBlockFeasible P R ε n H} = ⋃ code, B code := by
    ext H
    constructor
    · rintro ⟨code,hP,hR,hE⟩
      have hh : code.RespectsPower P ∧ ∀ i, Real.exp ((n : ℝ)*R i) ≤ code.messages i := ⟨hP,hR⟩
      refine mem_iUnion.mpr ⟨code,?_⟩
      simp only [B,if_pos hh,mem_preimage,mem_Iio]
      exact hE
    · intro h
      obtain ⟨code,hc⟩ := mem_iUnion.mp h
      by_cases hh : code.RespectsPower P ∧ ∀ i, Real.exp ((n : ℝ)*R i) ≤ code.messages i
      · exact ⟨code,hh.1,hh.2,by simpa only [B,if_pos hh,mem_preimage,mem_Iio] using hc⟩
      · simp [B,hh] at hc
  rw [he]
  apply isOpen_iUnion
  intro code
  unfold B
  split_ifs
  · exact isOpen_Iio.preimage code.continuous_averageError
  · exact isOpen_empty

/-- Every sufficiently large blocklength admits a code at each requested
positive error tolerance. -/
def mimoRateAchievable {K M N : ℕ} (H : ConstantMimoChannel K M N)
    (P : ℝ) (R : Fin K → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, mimoBlockFeasible P R ε n H

theorem mimoRateAchievable_mono_rate {K M N : ℕ} {H : ConstantMimoChannel K M N}
    {P : ℝ} {R S : Fin K → ℝ} (h : mimoRateAchievable H P R) (hSR : ∀ i, S i ≤ R i) :
    mimoRateAchievable H P S := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨code,hP,hR,hE⟩ := hn
  exact ⟨code,hP,fun i =>
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hSR i) (by positivity))).trans (hR i),hE⟩

set_option synthInstance.maxSize 128 in
theorem mimoRateAchievable_measurableSet {K M N : ℕ} (P : ℝ) (R : Fin K → ℝ) :
    MeasurableSet {H : ConstantMimoChannel K M N | mimoRateAchievable H P R} := by
  let e (k : ℕ) := (1 : ℝ)/(k+1)
  have he₀ (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have heT : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U (k N₀ : ℕ) :=
    ⋂ n : {n : ℕ // N₀ ≤ n}, {H : ConstantMimoChannel K M N | mimoBlockFeasible P R (e k) n H}
  have hRep : {H : ConstantMimoChannel K M N | mimoRateAchievable H P R} =
      ⋂ k : ℕ, ⋃ N₀ : ℕ, U k N₀ := by
    ext H
    constructor
    · intro h
      change mimoRateAchievable H P R at h
      apply mem_iInter.mpr
      intro k
      obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (h (e k) (he₀ k))
      exact mem_iUnion.mpr ⟨N₀,mem_iInter.mpr (fun n => hN₀ n n.2)⟩
    · intro h
      change mimoRateAchievable H P R
      intro ε hε
      obtain ⟨k,hk⟩ := (heT.eventually_lt_const hε).exists
      obtain ⟨N₀,hN₀⟩ := mem_iUnion.mp (mem_iInter.mp h k)
      apply eventually_atTop.mpr
      refine ⟨N₀,fun n hn => ?_⟩
      have hc : mimoBlockFeasible P R (e k) n H := mem_iInter.mp hN₀ ⟨n,hn⟩
      obtain ⟨code,hP,hR,hE⟩ := hc
      exact ⟨code,hP,hR,hE.trans hk⟩
  rw [hRep]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iUnion (fun N₀ =>
    MeasurableSet.iInter (fun n => (mimoBlockFeasible_isOpen P R (e k) n).measurableSet)))

open Lean in
run_cmd do
  for decl in #[``coherentMean_continuous, ``mimoErrorRegion_measurable,
      ``ConstantMimoCode.continuous_averageError, ``mimoBlockFeasible_isOpen,
      ``mimoRateAchievable_mono_rate, ``mimoRateAchievable_measurableSet] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
