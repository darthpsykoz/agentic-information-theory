import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Subsequential limits and the logarithmic phase along the entropy trajectories. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The cluster points of a sequence are exactly its subsequential limits. -/
theorem entropyMapClusterPt_iff_subsequence {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (z : ℕ → X) (x : X) :
    MapClusterPt x atTop z ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 x) := by
  refine ⟨MapClusterPt.tendsto_subseq, ?_⟩
  rintro ⟨φ,hφ,hlim⟩
  have h : MapClusterPt x atTop (z ∘ φ) := ClusterPt.of_le_nhds hlim
  exact h.of_comp hφ.tendsto_atTop

/-- The cluster set of a sequence eventually in a closed compact set is compact and nonempty. -/
theorem entropyTrajectory_clusterSet_compact {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hK : IsCompact K) (hKc : IsClosed K) (z : ℕ → X)
    (hz : ∀ᶠ i in atTop, z i ∈ K) :
    IsCompact {x | MapClusterPt x atTop z} ∧ {x | MapClusterPt x atTop z}.Nonempty := by
  have hsub : {x | MapClusterPt x atTop z} ⊆ K := fun _ hx => hKc.mem_of_mapClusterPt hx hz
  refine ⟨hK.of_isClosed_subset (isClosed_setOfPred_clusterPt (f := Filter.map z atTop)) hsub, ?_⟩
  obtain ⟨x,_,φ,hφ,hlim⟩ := hK.tendsto_subseq' hz.frequently
  exact ⟨x,(entropyMapClusterPt_iff_subsequence z x).mpr ⟨φ,hφ,hlim⟩⟩

/-- A continuous statistic of a compact trajectory has exactly the image of
the trajectory's subsequential limit set, even with a vanishing scalar error. -/
theorem entropyTrajectory_clusterSet_image {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hK : IsCompact K) (hKc : IsClosed K) (z : ℕ → X) (r : ℕ → ℝ)
    (hz : ∀ᶠ i in atTop, z i ∈ K) (F : X → ℝ) (hF : ContinuousOn F K)
    (herr : Tendsto (fun i => r i-F (z i)) atTop (𝓝 0)) :
    {t | MapClusterPt t atTop r} = F '' {x | MapClusterPt x atTop z} := by
  have hseq (φ : ℕ → ℕ) (hφ : StrictMono φ) {x : X} (hx : x ∈ K)
      (hlim : Tendsto (z ∘ φ) atTop (𝓝 x)) : Tendsto (r ∘ φ) atTop (𝓝 (F x)) := by
    have hlim' : Tendsto (z ∘ φ) atTop (𝓝[K] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,hφ.tendsto_atTop hz⟩
    have hc : Tendsto F (𝓝[K] x) (𝓝 (F x)) := hF x hx
    have hd := (herr.comp hφ.tendsto_atTop).add (hc.comp hlim')
    rw [zero_add] at hd
    apply hd.congr
    intro i
    change r (φ i)-F (z (φ i))+F (z (φ i)) = r (φ i)
    ring
  ext t
  constructor
  · intro ht
    obtain ⟨φ,hφ,hr⟩ := ht.tendsto_subseq
    have hz' : ∀ᶠ i in atTop, (z ∘ φ) i ∈ K := hφ.tendsto_atTop hz
    obtain ⟨x,hx,ψ,hψ,hlim⟩ := hK.tendsto_subseq' hz'.frequently
    have h := hseq (φ ∘ ψ) (hφ.comp hψ) hx hlim
    have hx' : MapClusterPt x atTop z := (entropyMapClusterPt_iff_subsequence z x).mpr
      ⟨φ ∘ ψ,hφ.comp hψ,hlim⟩
    exact ⟨x,hx',tendsto_nhds_unique h (hr.comp hψ.tendsto_atTop)⟩
  · rintro ⟨x,hx,rfl⟩
    have hxK : x ∈ K := hKc.mem_of_mapClusterPt hx hz
    obtain ⟨φ,hφ,hlim⟩ := hx.tendsto_subseq
    exact (entropyMapClusterPt_iff_subsequence r (F x)).mpr ⟨φ,hφ,hseq φ hφ hxK hlim⟩

private theorem entropyLogRatio_identity {n S : ℝ} (hn : 0 < n) (hS : 1 < S) :
    Real.log n/Real.log S = 1+Real.log (n*Real.log S/S)/Real.log S-
      Real.log (Real.log S)/Real.log S := by
  have hS0 : 0 < S := zero_lt_one.trans hS
  have hL : 0 < Real.log S := Real.log_pos hS
  rw [Real.log_div (mul_pos hn hL).ne' hS0.ne', Real.log_mul hn.ne' hL.ne']
  field_simp [hL.ne']
  ring

/-- A positive finite normalized sample budget forces logarithmic phase one. -/
theorem entropyLogRatio_finiteBudget_tendsto_one {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop)
    {a : ℝ} (ha : 0 < a) (hbudget : Tendsto (fun i => (n i : ℝ)*Real.log (S i)/S i) l (𝓝 a)) :
    Tendsto (fun i => Real.log (n i)/Real.log (S i)) l (𝓝 1) := by
  have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  have hL := Real.tendsto_log_atTop.comp hS'
  have hlog := (Real.continuousAt_log ha.ne').tendsto.comp hbudget
  have htail : Tendsto (fun i => Real.log (Real.log (S i))/Real.log (S i)) l (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp hL
    simp only [one_mul, add_zero, pow_one] at h
    exact h
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hlog.div_atTop hL)).sub htail
  rw [add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [hn.eventually_gt_atTop 0,hS'.eventually_gt_atTop 1] with i hi hj
  exact (entropyLogRatio_identity (Nat.cast_pos.mpr hi) hj).symm

/-- A normalized budget bounded away from zero gives the lower logarithmic phase bound. -/
theorem entropyLogRatio_eventually_ge_one_sub {ι : Type*} {l : Filter ι}
    (n S : ι → ℕ) (hn : Tendsto n l atTop) (hS : Tendsto S l atTop) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (hbudget : ∀ᶠ i in l, c ≤ (n i : ℝ)*Real.log (S i)/S i) :
    ∀ᶠ i in l, 1-ε ≤ Real.log (n i)/Real.log (S i) := by
  have hS' : Tendsto (fun i => (S i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hS
  have hL := Real.tendsto_log_atTop.comp hS'
  have htail : Tendsto (fun i => Real.log (Real.log (S i))/Real.log (S i)) l (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp hL
    simp only [one_mul, add_zero, pow_one] at h
    exact h
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := Real.log c)).div_atTop hL)).sub htail
  rw [add_zero,sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds (show (1 : ℝ)-ε < 1 by linarith)),
    hn.eventually_gt_atTop 0,hS'.eventually_gt_atTop 1,hbudget] with i hi hni hSi hbi
  rw [entropyLogRatio_identity (Nat.cast_pos.mpr hni) hSi]
  have hlog := Real.log_le_log hc hbi
  change _ < 1 + Real.log c/Real.log (S i)-Real.log (Real.log (S i))/Real.log (S i) at hi
  have hd := div_le_div_of_nonneg_right hlog (Real.log_pos hSi).le
  linarith only [hi,hd]

run_cmd do
  for declaration in #[``entropyMapClusterPt_iff_subsequence, ``entropyTrajectory_clusterSet_compact,
      ``entropyTrajectory_clusterSet_image, ``entropyLogRatio_finiteBudget_tendsto_one,
      ``entropyLogRatio_eventually_ge_one_sub] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
