import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GenericFeasibility

/-! Multihomogeneous incidence coordinates. Each transmitted subspace is
represented by a nonzero array of minors, and each receive space by the
corresponding array for its bilinear annihilator. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

variable {K M N : ℕ}

def tensorSlots (t : TupleIndex K M N) : Fin K ⊕ Fin K → Type
  | .inl i => Fin (t.1 i).val → Fin M
  | .inr j => Fin (N - (t.2 j).val) → Fin N

instance tensorSlotsFintype (t : TupleIndex K M N) (k : Fin K ⊕ Fin K) :
    Fintype (tensorSlots t k) := by
  cases k <;> unfold tensorSlots <;> infer_instance

abbrev TensorIndex (t : TupleIndex K M N) := Σ k, tensorSlots t k
abbrev ChannelIndex (K M N : ℕ) := {i : HIndex K M N // offDiag i}

def tensorIncident (t : TupleIndex K M N) (A : CrossArray K M N)
    (y : TensorIndex t → ℂ) : Prop :=
  (∀ (i : Fin K) (u : Fin (t.1 i).val → Fin M), ¬Function.Injective u →
    y ⟨.inl i, u⟩ = 0) ∧
  (∀ (j : Fin K) (v : Fin (N - (t.2 j).val) → Fin N), ¬Function.Injective v →
    y ⟨.inr j, v⟩ = 0) ∧
  (∀ (i j : Fin K), i ≠ j →
    ∀ (u : Fin (t.1 i).val → Fin M) (r : Fin (t.1 i).val)
      (v : Fin (N - (t.2 j).val) → Fin N) (s : Fin (N - (t.2 j).val)),
      (∑ b, y ⟨.inr j, Function.update v s b⟩ *
        (crossMaps A j i (fun a => y ⟨.inl i, Function.update u r a⟩)) b) = 0)

def tensorLocus (t : TupleIndex K M N) :
    Set ((ChannelIndex K M N ⊕ TensorIndex t) → ℂ) :=
  {z | tensorIncident t (fun a => z (.inl a)) (fun b => z (.inr b))}

@[simp] theorem tensorLocus_elim (t : TupleIndex K M N) (A : CrossArray K M N)
    (y : TensorIndex t → ℂ) :
    Sum.elim A y ∈ tensorLocus t ↔ tensorIncident t A y := Iff.rfl


run_cmd do
  for result in #[``tensorSlots, ``tensorSlotsFintype, ``tensorIncident, ``tensorLocus, ``tensorLocus_elim] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
