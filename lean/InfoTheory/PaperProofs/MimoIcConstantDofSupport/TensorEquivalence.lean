import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorIncidence
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorDual
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorExistence
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorExtraction

open scoped BigOperators

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- Feasible cross links are precisely the projection of the nonzero tensor incidence locus. -/
theorem tupleSet_tensor_iff {K M N : ℕ} (t : TupleIndex K M N) (A : CrossArray K M N) :
    A ∈ tupleSet t ↔ ∃ y : TensorIndex t → ℂ,
      (∀ k, (fun u : tensorSlots t k => y ⟨k,u⟩) ≠ 0) ∧ tensorIncident t A y := by
  classical
  constructor
  · rintro ⟨C,hV,hW⟩
    have htx (i : Fin K) := exists_minor_tensor (C.V i) (hV i)
    have hrx (j : Fin K) := exists_minor_tensor (coordinateAnnihilator (C.W j))
      (by rw [finrank_coordinateAnnihilator, hW j])
    let x (i : Fin K) := (htx i).choose
    let z (j : Fin K) := (hrx j).choose
    have hx (i : Fin K) := (htx i).choose_spec
    have hz (j : Fin K) := (hrx j).choose_spec
    let y : TensorIndex t → ℂ := fun p => match p with
      | ⟨.inl i, u⟩ => x i u
      | ⟨.inr j, v⟩ => z j v
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · intro k
      cases k with
      | inl i => exact (hx i).1
      | inr j => exact (hz j).1
    · intro i u hu
      exact (hx i).2.1 u hu
    · intro j v hv
      exact (hz j).2.1 v hv
    · intro i j hij u r v s
      have htmem : (fun a => x i (Function.update u r a)) ∈ C.V i := (hx i).2.2 u r
      have hrmem : (fun b => z j (Function.update v s b)) ∈ coordinateAnnihilator (C.W j) :=
        (hz j).2.2 v s
      have himg : crossMaps A j i (fun a => x i (Function.update u r a)) ∈ C.W j :=
        C.feasible i j hij ⟨_, htmem, rfl⟩
      exact (mem_coordinateAnnihilator_iff _ _).mp hrmem _ himg
  · rintro ⟨y, hnon, hrepX, hrepY, hinc⟩
    have htx (i : Fin K) := subspace_of_minor_tensor (fun u : tensorSlots t (.inl i) => y ⟨.inl i,u⟩)
      (hnon (.inl i)) (hrepX i)
    have hrx (j : Fin K) := subspace_of_minor_tensor (fun v : tensorSlots t (.inr j) => y ⟨.inr j,v⟩)
      (hnon (.inr j)) (hrepY j)
    let V (i : Fin K) := (htx i).choose
    let T (j : Fin K) := (hrx j).choose
    have hV (i : Fin K) := (htx i).choose_spec
    have hT (j : Fin K) := (hrx j).choose_spec
    have hfeas (i j : Fin K) (hij : i ≠ j) :
        (V i).map (crossMaps A j i) ≤ coordinateAnnihilator (T j) := by
      rw [Submodule.map_le_iff_le_comap]
      apply (hV i).2.trans
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨u,r⟩, rfl⟩
      change crossMaps A j i (fun a => y ⟨.inl i, Function.update u r a⟩) ∈ coordinateAnnihilator (T j)
      rw [mem_coordinateAnnihilator_iff]
      intro z hz
      have hz' := (hT j).2 hz
      let x : Fin N → ℂ := crossMaps A j i (fun a => y ⟨.inl i, Function.update u r a⟩)
      let Q : Submodule ℂ (Fin N → ℂ) := coordinateAnnihilator (Submodule.span ℂ {x})
      have hspan : Submodule.span ℂ (Set.range (fun p : (Fin (N - (t.2 j).val) → Fin N) ×
          Fin (N - (t.2 j).val) => fun b => y ⟨.inr j, Function.update p.1 p.2 b⟩)) ≤ Q := by
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨v,s⟩,rfl⟩
        change (fun b => y ⟨.inr j, Function.update v s b⟩) ∈
          coordinateAnnihilator (Submodule.span ℂ {x})
        rw [mem_coordinateAnnihilator_iff]
        intro w hw
        let L : (Fin N → ℂ) →ₗ[ℂ] ℂ := dotProductEquiv ℂ (Fin N)
          (fun b => y ⟨.inr j, Function.update v s b⟩)
        have hk : Submodule.span ℂ {x} ≤ LinearMap.ker L := by
          apply Submodule.span_le.mpr
          intro q hq
          simp only [Set.mem_singleton_iff] at hq
          subst q
          change L x = 0
          simpa [L, x, dotProductEquiv, dotProduct] using hinc i j hij u r v s
        have hw0 := hk hw
        change L w = 0 at hw0
        simpa [L, dotProductEquiv, dotProduct] using hw0
      have hzero := (mem_coordinateAnnihilator_iff _ _).mp (hspan hz') _
        (Submodule.subset_span (Set.mem_singleton _))
      simpa only [mul_comm] using hzero
    change ∃ C : Configuration (crossMaps A), _
    refine ⟨⟨V, fun j => coordinateAnnihilator (T j), hfeas⟩, ?_, ?_⟩
    · intro i
      exact (hV i).1
    · intro j
      rw [finrank_coordinateAnnihilator, (hT j).1]
      change N - (N - (t.2 j).val) = (t.2 j).val
      exact Nat.sub_sub_self (Nat.le_of_lt_succ (t.2 j).isLt)

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``tupleSet_tensor_iff).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "tupleSet_tensor_iff depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
