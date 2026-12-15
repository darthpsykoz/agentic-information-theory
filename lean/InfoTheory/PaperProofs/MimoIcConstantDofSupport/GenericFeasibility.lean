import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AlgebraicNull
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ChannelSections
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.HullFlag

/-! Generic tuples and the exceptional set of Lemma 1. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module MeasureTheory Set Filter
open scoped Classical Topology
set_option synthInstance.maxSize 256

variable {K M N : ℕ}

/-- Evaluate the cross links, padding the unused diagonal with zeros. -/
def crossMaps (A : CrossArray K M N) : CrossLink K M N := fun j i =>
  if h : j ≠ i then Matrix.toLin' (Matrix.of fun r c => A ⟨(j,i,r,c),h⟩) else 0

def crossEntries (H : CrossLink K M N) : CrossArray K M N := fun l =>
  LinearMap.toMatrix' (H l.val.1 l.val.2.1) l.val.2.2.1 l.val.2.2.2

theorem crossMaps_entries (H : CrossLink K M N) (j i : Fin K) (h : i ≠ j) :
    crossMaps (crossEntries H) j i = H j i := by
  unfold crossMaps
  rw [dif_pos h.symm]
  exact Matrix.toLin'_toMatrix' (H j i)

open Configuration
theorem feasible_all_coordinates (v w : Fin K → ℕ) :
    crossMaps ⁻¹' (feasibleCrossLinks (M := M) (N := N) v w) = univ ↔
    (feasibleCrossLinks (M := M) (N := N) v w) = univ := by
  refine ⟨fun h => eq_univ_of_forall fun H => ?_,fun h => by rw [h]; rfl⟩
  have ht : crossEntries H ∈ crossMaps ⁻¹' feasibleCrossLinks v w := h.symm ▸ mem_univ _
  obtain ⟨C,hv,hw⟩ := ht
  refine ⟨⟨C.V,C.W,?_⟩,hv,hw⟩
  intro i j hij
  rw [← crossMaps_entries H j i hij]
  exact C.feasible i j hij

theorem generic_tuple_iff {H : CrossLink K M N} (h : H ∉ exceptionalCrossLinks K M N)
    (v w : Fin K → ℕ) : H ∈ feasibleCrossLinks v w ↔
    feasibleCrossLinks (M := M) (N := N) v w = univ := by
  exact ⟨fun hf => Classical.byContradiction fun hn => h ⟨v,w,hf,hn⟩,fun he => he.symm ▸ mem_univ _⟩

theorem generic_permute_iff {H : CrossLink K M N} (h : H ∉ exceptionalCrossLinks K M N)
    (v w : Fin K → ℕ) (σ : Equiv.Perm (Fin K)) :
    H ∈ feasibleCrossLinks v w ↔ H ∈ feasibleCrossLinks (v ∘ σ) (w ∘ σ) := by
  have hg := universalTuples_of_not_mem_exceptional h
  constructor
  · rintro ⟨C,hv,hw⟩
    obtain ⟨D,hV,hW⟩ := exists_permuted_configuration hg C σ
    exact ⟨D,fun i => (hV i).trans (hv _),fun j => (hW j).trans (hw _)⟩
  · rintro ⟨C,hv,hw⟩
    obtain ⟨D,hV,hW⟩ := exists_permuted_configuration hg C σ.symm
    exact ⟨D,fun i => by simp [hV,hv],fun j => by simp [hW,hw]⟩

theorem generic_uniform_iff {H : CrossLink K M N} (h : H ∉ exceptionalCrossLinks K M N)
    (p : DimensionPair M N) :
    (∃ C : Configuration H, C.Uniform p) ↔ Attainable K M N p := by
  exact ⟨fun ⟨_,hc⟩ => uniform_attainable (universalTuples_of_not_mem_exceptional h) hc,
    fun hp => exists_uniform_configuration hp H⟩


abbrev TupleIndex (K M N : ℕ) := (Fin K → Fin (M+1)) × (Fin K → Fin (N+1))

def tupleSet (t : TupleIndex K M N) : Set (CrossArray K M N) :=
  crossMaps ⁻¹' feasibleCrossLinks (fun i => (t.1 i).val) (fun j => (t.2 j).val)

abbrev ProperTuple (K M N : ℕ) := {t : TupleIndex K M N // tupleSet t ≠ univ}

theorem exceptional_finite_union :
    crossMaps ⁻¹' exceptionalCrossLinks K M N =
      ⋃ t : ProperTuple K M N, tupleSet t.val := by
  ext A
  constructor
  · rintro ⟨v,w,⟨C,hv,hw⟩,hn⟩
    have hm (i : Fin K) : v i ≤ M := by
      rw [← hv i]
      simpa only [finrank_pi,Fintype.card_fin] using Submodule.finrank_le (C.V i)
    have hn' (j : Fin K) : w j ≤ N := by
      rw [← hw j]
      simpa only [finrank_pi,Fintype.card_fin] using Submodule.finrank_le (C.W j)
    let t : TupleIndex K M N :=
      (fun i => ⟨v i,Nat.lt_succ_of_le (hm i)⟩,fun j => ⟨w j,Nat.lt_succ_of_le (hn' j)⟩)
    have ht : tupleSet t ≠ univ := mt (feasible_all_coordinates v w).mp hn
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,C,hv,hw⟩
  · intro hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    exact ⟨fun i => (t.val.1 i).val,fun j => (t.val.2 j).val,ht,
      mt (feasible_all_coordinates _ _).mpr t.property⟩

/-- The remaining projective closedness step of Lemma 1. -/
def TupleClosedness (K M N : ℕ) : Prop :=
  ∀ t : TupleIndex K M N, AlgebraicSet (tupleSet t)

theorem exceptional_locus (h : TupleClosedness K M N) :
    AlgebraicSet (crossMaps ⁻¹' exceptionalCrossLinks K M N) ∧
    crossMaps ⁻¹' exceptionalCrossLinks K M N ≠ univ ∧
    ∀ᵐ A : CrossArray K M N, crossMaps A ∉ exceptionalCrossLinks K M N := by
  have ha (t : ProperTuple K M N) : ∀ᵐ A : CrossArray K M N, A ∉ tupleSet t.val :=
    (h t.val).ae_avoid t.property
  have he : ∀ᵐ A : CrossArray K M N, A ∉ crossMaps ⁻¹' exceptionalCrossLinks K M N := by
    rw [exceptional_finite_union]
    filter_upwards [ae_all_iff.mpr ha] with A hA
    exact fun hx => (mem_iUnion.mp hx).elim fun t ht => hA t ht
  refine ⟨?_,?_,he⟩
  · rw [exceptional_finite_union]
    exact algebraic_finite_union _ fun t => h t.val
  · obtain ⟨A,hA⟩ := he.exists
    exact fun hh => hA (hh.symm ▸ mem_univ _)


/-- Operational assembly using the same exceptional set for every direct-link
converse. The lower bound only needs almost every direct link in each section. -/
theorem dof_of_generic_inputs {d : ℝ} (hd : 0 < d) (hc : TupleClosedness K M N)
    (hsec : ∀ A : CrossArray K M N, crossMaps A ∉ exceptionalCrossLinks K M N →
      ∀ᵐ B : DirectArray K M N, ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop,
        symmetricRate ((splitChannel K M N).symm (A,B)) P (d-ε))
    (hupper : ∀ A : CrossArray K M N, crossMaps A ∉ exceptionalCrossLinks K M N →
      ∀ B : DirectArray K M N, limsup (fun P : ℝ =>
        mimoSumCapacity ((splitChannel K M N).symm (A,B)) P / Real.log P) atTop ≤ K*d) :
    ∀ᵐ H : ConstantMimoChannel K M N,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, symmetricRate H P (d-ε)) ∧
      K*d ≤ liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop ∧
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop (𝓝 (K*d)) := by
  have hg := (exceptional_locus hc).2.2
  apply dof_of_sections hd
  · filter_upwards [hg] with A hA ε hε
    filter_upwards [hsec A hA] with B hB
    exact hB ε hε
  · apply section_transfer (measurableSet_le
      (mimoOperationalCapacityDoF_measurable (K := K) (M := M) (N := N)).2.2
      measurable_const)
    filter_upwards [hg] with A hA
    exact Eventually.of_forall (hupper A hA)


run_cmd do
  for result in #[``crossMaps_entries, ``feasible_all_coordinates, ``generic_tuple_iff, ``generic_permute_iff, ``generic_uniform_iff, ``exceptional_finite_union, ``exceptional_locus, ``dof_of_generic_inputs] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
