import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexDuality
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.InformationShape
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.DummyPadding
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.PaddingSparsity

/-! The statistical SPEX guarantee and its ceiling-to-floor reduction. -/

open Finset Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- A non-adaptive physical design with a decoder on the fixed-size supports. -/
structure RecoveryDesign (n k : ℕ) where
  tests : ℕ
  pools : Fin tests → Finset (Fin n)
  decoder : Finset (Fin n) → (Fin tests → Bool) → ℝ
  nonneg : ∀ S y, 0 ≤ decoder S y
  normalized : ∀ y, ∑ S ∈ supports k, decoder S y = 1

/-- Statistical part of Coja-Oghlan et al., *Combinatorics, Probability and
Computing* 34 (2025), Theorem 1.3 and its fixed-parameter proof in §2.5
(Propositions 2.7–2.8 and Algorithm 3), DOI 10.1017/S0963548324000336.
Here `x` is the source's `d` and `β` is `c(1-θ)`. The two strict
conditions are the symmetric BSC specialization of (1.6)–(1.11).
The existential witness is a fixed spatially coupled design realization
and its deterministic decoder, obtained by averaging the source's
randomized design. This premise records the statistical guarantee. Its
source application is on hold in the manuscript ledger because the printed
Algorithm 3 and the binomial cutoff in Lemma 4.2 use different normalizations. -/
def CitedSpexFixedSlackSuccess (θ p : ℝ) : Prop :=
  ∀ (x β : ℝ), 0 < x → 0 < β → 1-θ < β*rowInformation p x →
    spexLocalStrict θ p x β → ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      ∃ (T : ℕ) (pool : Fin T → Finset (Fin N)) (estimate : (Fin T → Bool) → Finset (Fin N)),
        let k := ⌈(N : ℝ)^θ⌉₊
        (T : ℝ) ≤ β*k*Real.log N ∧
        1-ε ≤ originalDecoderSuccess p pool k (fun S y => if S = estimate y then 1 else 0)

private theorem estimateKernel_subprobability {n k T : ℕ}
    (estimate : (Fin T → Bool) → Finset (Fin n)) :
    (∀ S y, 0 ≤ (if S = estimate y then (1 : ℝ) else 0)) ∧
      ∀ y, (∑ S ∈ supports k, if S = estimate y then (1 : ℝ) else 0) ≤ 1 := by
  constructor
  · intro S y
    split_ifs <;> norm_num
  · intro y
    by_cases h : estimate y ∈ (supports k : Finset (Finset (Fin n))) <;> simp [h]

theorem spex_floor_recovery_at_budget {θ p x β' β ε : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (cited : CitedSpexFixedSlackSuccess θ p) (hx : 0 < x)
    (hb' : 0 < β') (hβ : β' < β) (hI : 1-θ < β'*rowInformation p x)
    (hLocal : spexLocalStrict θ p x β') (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ design : RecoveryDesign n ⌊(n : ℝ)^θ⌋₊,
      (design.tests : ℝ) ≤ β*⌊(n : ℝ)^θ⌋₊*Real.log n ∧
        1-ε ≤ originalDecoderSuccess p design.pools ⌊(n : ℝ)^θ⌋₊ design.decoder := by
  let k (n : ℕ) := ⌊(n : ℝ)^θ⌋₊
  let K (n : ℕ) := ⌈(n+2 : ℝ)^θ⌉₊
  have hg : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 2) tendsto_id
  have hrate : 1 < β/β' := (one_lt_div hb').mpr hβ
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hg.eventually (cited x β' hx hb' hI hLocal ε hε),
    ceilingSparsity_padding hθ, (padding_normalizedBudget hθ).eventually_lt_const hrate,
    eventually_ge_atTop (1 : ℕ),hL.eventually_ge_atTop 1] with n hsource hpad hcount hn hLog
  obtain ⟨T,pool,estimate,hT,hS⟩ := hsource
  push_cast at hT hS
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : k n ≤ n := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ hθ.2.le
  have hk₀ : (0 : ℝ) < k n := by
    change (0 : ℝ) < (⌊(n : ℝ)^θ⌋₊ : ℝ)
    exact_mod_cast Nat.floor_pos.mpr (Real.one_le_rpow hn₁ hθ.1.le)
  change k n ≤ K n ∧ K n ≤ k n+2 at hpad
  change (T : ℝ) ≤ β' * (K n : ℝ)*Real.log (n+2) at hT
  change 1-ε ≤ originalDecoderSuccess p pool (K n) (fun S y => if S = estimate y then 1 else 0) at hS
  change ((K n : ℝ)*Real.log (n+2))/((k n : ℝ)*Real.log n) < β/β' at hcount
  have hden := mul_pos hk₀ (zero_lt_one.trans_le hLog)
  have hcnt := (div_lt_iff₀ hden).mp hcount
  have hbudget : (T : ℝ) ≤ β*(k n : ℝ)*Real.log n := by
    have hh := mul_lt_mul_of_pos_left hcnt hb'
    have he : β'*(β/β'*((k n : ℝ)*Real.log n)) = β*(k n : ℝ)*Real.log n := by
      field_simp
    rw [he, ← mul_assoc] at hh
    exact hT.trans hh.le
  obtain ⟨hd,hnorm⟩ := estimateKernel_subprobability (k := K n) estimate
  obtain ⟨P,D,hD,hN,htransfer⟩ := dummyPadding_transfer hk hpad.1 hpad.2
    ⟨hp.1.le,hp.2.le.trans (by norm_num)⟩ pool _ hd hnorm
  exact ⟨⟨T,P,D,hD,hN⟩,hbudget,hS.trans htransfer⟩

theorem floorSparsity_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ⌊(n : ℝ)^θ⌋₊ ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hθ.1.ne']
  · have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ hθ.2.le

theorem exists_zero_test_design {n k : ℕ} (hk : k ≤ n) :
    ∃ design : RecoveryDesign n k, design.tests = 0 := by
  have hne : (supports k : Finset (Finset (Fin n))).Nonempty := by
    apply Finset.card_pos.mp
    simpa [supports] using Nat.choose_pos hk
  obtain ⟨A,hA⟩ := hne
  refine ⟨⟨0,fun j => j.elim0,fun S _ => if S = A then 1 else 0,?_ ,?_⟩,rfl⟩
  · intro S _
    split_ifs <;> norm_num
  · intro y
    simp [hA]

/-- Select a single sequence from families with every fixed positive
tolerance, using a near-minimizer of the scalar cost at each size. -/
theorem select_vanishing_cost {A : ℕ → Type*} (hne : ∀ n, Nonempty (A n))
    (cost : ∀ n, A n → ℝ) (hnn : ∀ n a, 0 ≤ cost n a)
    (htol : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ a, cost n a ≤ ε) :
    ∃ a : ∀ n, A n, Tendsto (fun n => cost n (a n)) atTop (𝓝 0) := by
  let s := fun n => Set.range (cost n)
  let δ (n : ℕ) := (1 : ℝ)/(n+1)
  have hδ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hse (n : ℕ) : (s n).Nonempty := by
    obtain ⟨a⟩ := hne n
    exact ⟨cost n a,a,rfl⟩
  have hb (n : ℕ) : BddBelow (s n) := ⟨0,by rintro _ ⟨a,rfl⟩; exact hnn n a⟩
  have ha (n : ℕ) : ∃ a, cost n a < sInf (s n)+δ n := by
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_lt_of_csInf_lt (hse n)
      (lt_add_of_pos_right (sInf (s n)) (show 0 < δ n by dsimp [δ]; positivity))
    exact ⟨a,ha⟩
  choose a ha using ha
  refine ⟨a,tendsto_order.mpr ⟨fun _ h => Eventually.of_forall (fun n => h.trans_le (hnn n _)),?_⟩⟩
  intro ε hε
  filter_upwards [htol (ε/2) (by positivity),hδ.eventually_lt_const (show 0 < ε/2 by positivity)]
    with n hn hsmall
  obtain ⟨a',ha'⟩ := hn
  have hInf := (csInf_le (hb n) ⟨a',rfl⟩).trans ha'
  exact (ha n).trans_le (by change δ n < ε/2 at hsmall; linarith)

noncomputable def RecoveryDesign.success {n k : ℕ} (D : RecoveryDesign n k) (p : ℝ) : ℝ :=
  originalDecoderSuccess p D.pools k D.decoder

theorem RecoveryDesign.success_le_one {n k : ℕ} (D : RecoveryDesign n k) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hk : k ≤ n) : D.success p ≤ 1 := by
  unfold RecoveryDesign.success originalDecoderSuccess
  have hpos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ ∑ S ∈ supports k, (1 : ℝ) := sum_le_sum (fun S hS =>
      originalSuccessAt_le_one p hp D.pools D.decoder D.nonneg (fun y => (D.normalized y).le) S hS)
    _ = _ := by simp [supports]

/-- The independent design law and its design-dependent decoder. -/
structure RandomizedRecoveryDesign (n k : ℕ) where
  tests : ℕ
  law : MeasureTheory.Measure (Fin tests → Finset (Fin n))
  probability : MeasureTheory.IsProbabilityMeasure law
  decoder : (Fin tests → Finset (Fin n)) → Finset (Fin n) → (Fin tests → Bool) → ℝ
  nonneg : ∀ pool S y, 0 ≤ decoder pool S y
  normalized : ∀ pool y, ∑ S ∈ supports k, decoder pool S y = 1

noncomputable def RandomizedRecoveryDesign.success {n k : ℕ}
    (D : RandomizedRecoveryDesign n k) (p : ℝ) : ℝ :=
  ∫ pool, originalDecoderSuccess p pool k (D.decoder pool) ∂D.law

noncomputable def RecoveryDesign.pointMass {n k : ℕ} (D : RecoveryDesign n k) :
    RandomizedRecoveryDesign n k where
  tests := D.tests
  law := MeasureTheory.Measure.dirac D.pools
  probability := inferInstance
  decoder := fun _ => D.decoder
  nonneg := fun _ => D.nonneg
  normalized := fun _ => D.normalized

@[simp] theorem RecoveryDesign.pointMass_success {n k : ℕ} (D : RecoveryDesign n k) (p : ℝ) :
    D.pointMass.success p = D.success p := by
  unfold RecoveryDesign.pointMass RandomizedRecoveryDesign.success RecoveryDesign.success
  exact MeasureTheory.integral_dirac _ _

/-- A single sequence has error tending to zero and meets the rate budget
at every population size. -/
def GroupTestingRateAchievable (θ p R : ℝ) : Prop :=
  0 < R ∧ ∃ D : ∀ n : ℕ, RandomizedRecoveryDesign n ⌊(n : ℝ)^θ⌋₊,
    (∀ n, (D n).tests ≤ Real.log (n.choose ⌊(n : ℝ)^θ⌋₊ : ℝ)/Real.log 2/R) ∧
      Tendsto (fun n => (D n).success p) atTop (𝓝 1)

noncomputable def groupTestingCapacity (θ p : ℝ) : ℝ :=
  sSup {R | GroupTestingRateAchievable θ p R}

open Lean in
run_cmd do
  for decl in #[``estimateKernel_subprobability, ``spex_floor_recovery_at_budget,
      ``floorSparsity_le, ``exists_zero_test_design, ``select_vanishing_cost,
      ``RecoveryDesign.success_le_one, ``RecoveryDesign.pointMass_success] do
    let forbidden := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless forbidden.isEmpty do
      throwError "{decl} depends on disallowed axioms: {forbidden}"
