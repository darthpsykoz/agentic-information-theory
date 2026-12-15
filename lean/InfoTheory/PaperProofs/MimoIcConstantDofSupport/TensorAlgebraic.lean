import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TensorIncidence

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MvPolynomial
open scoped BigOperators

variable {K M N : ℕ}

private def incidencePolynomial (t : TupleIndex K M N) (i j : Fin K) (h : i ≠ j)
    (u : Fin (t.1 i).val → Fin M) (r : Fin (t.1 i).val)
    (v : Fin (N - (t.2 j).val) → Fin N) (s : Fin (N - (t.2 j).val)) :
    MvPolynomial (ChannelIndex K M N ⊕ TensorIndex t) ℂ :=
  ∑ b, X (.inr ⟨.inr j, Function.update v s b⟩) *
    ∑ a, X (.inl ⟨(j,i,b,a),h.symm⟩) * X (.inr ⟨.inl i, Function.update u r a⟩)

private theorem eval_incidencePolynomial (t : TupleIndex K M N) (z : (ChannelIndex K M N ⊕ TensorIndex t) → ℂ)
    (i j : Fin K) (h : i ≠ j) (u : Fin (t.1 i).val → Fin M) (r : Fin (t.1 i).val)
    (v : Fin (N - (t.2 j).val) → Fin N) (s : Fin (N - (t.2 j).val)) :
    eval z (incidencePolynomial t i j h u r v s) =
      ∑ b, z (.inr ⟨.inr j, Function.update v s b⟩) *
        (crossMaps (fun a => z (.inl a)) j i (fun a => z (.inr ⟨.inl i, Function.update u r a⟩)) b) := by
  simp [incidencePolynomial, crossMaps, h.symm, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

theorem tensorLocus_algebraic (t : TupleIndex K M N) : AlgebraicSet (tensorLocus t) := by
  classical
  intro z hz
  have hf : ¬ tensorIncident t (fun a => z (.inl a)) (fun b => z (.inr b)) := hz
  by_cases hL : ∀ (i : Fin K) (u : Fin (t.1 i).val → Fin M), ¬Function.Injective u → z (.inr ⟨.inl i,u⟩) = 0
  · by_cases hR : ∀ (j : Fin K) (v : Fin (N - (t.2 j).val) → Fin N), ¬Function.Injective v → z (.inr ⟨.inr j,v⟩) = 0
    · have hI : ¬ (∀ (i j : Fin K), i ≠ j → ∀ (u : Fin (t.1 i).val → Fin M) (r : Fin (t.1 i).val) (v : Fin (N - (t.2 j).val) → Fin N) (s : Fin (N - (t.2 j).val)),
          (∑ b, z (.inr ⟨.inr j, Function.update v s b⟩) * (crossMaps (fun a => z (.inl a)) j i (fun a => z (.inr ⟨.inl i, Function.update u r a⟩)) b)) = 0) := by
        intro hh
        exact hf ⟨hL,hR,hh⟩
      push_neg at hI
      obtain ⟨i,j,hij,u,r,v,s,hne⟩ := hI
      refine ⟨incidencePolynomial t i j hij u r v s, ?_, ?_⟩
      · rw [eval_incidencePolynomial]; exact hne
      · intro w hw
        rw [eval_incidencePolynomial]
        exact hw.2.2 i j hij u r v s
    · push_neg at hR
      obtain ⟨j,v,hv,hne⟩ := hR
      refine ⟨X (.inr ⟨.inr j,v⟩), by simpa using hne, ?_⟩
      intro w hw
      simpa using hw.2.1 j v hv
  · push_neg at hL
    obtain ⟨i,u,hu,hne⟩ := hL
    refine ⟨X (.inr ⟨.inl i,u⟩), by simpa using hne, ?_⟩
    intro w hw
    simpa using hw.1 i u hu

theorem tensorLocus_conic (t : TupleIndex K M N) (x : CrossArray K M N)
    (y : TensorIndex t → ℂ) (h : Sum.elim x y ∈ tensorLocus t)
    (k : Fin K ⊕ Fin K) (c : ℂ) :
    Sum.elim x (fun a => if a.1 = k then c * y a else y a) ∈ tensorLocus t := by
  classical
  change tensorIncident t x y at h
  change tensorIncident t x (fun a => if a.1 = k then c * y a else y a)
  rcases h with ⟨hL,hR,hI⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i u hu
    simp [hL i u hu]
  · intro j v hv
    simp [hR j v hv]
  · intro i j hij u r v s
    have old := hI i j hij u r v s
    simp only [crossMaps, dif_pos hij.symm, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply] at old ⊢
    by_cases hi : Sum.inl i = k <;> by_cases hj : Sum.inr j = k
    · cases hi.trans hj.symm
    · simp only [hi, hj, ↓reduceIte]
      calc
        _ = c * (∑ b, y ⟨.inr j, Function.update v s b⟩ *
            ∑ a, x ⟨(j,i,b,a),hij.symm⟩ * y ⟨.inl i, Function.update u r a⟩) := by
              simp only [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              apply Finset.sum_congr rfl
              intro a _
              ring
        _ = 0 := by rw [old, mul_zero]
    · simp only [hi, hj, ↓reduceIte]
      calc
        _ = c * (∑ b, y ⟨.inr j, Function.update v s b⟩ *
            ∑ a, x ⟨(j,i,b,a),hij.symm⟩ * y ⟨.inl i, Function.update u r a⟩) := by
              simp only [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              apply Finset.sum_congr rfl
              intro a _
              ring
        _ = 0 := by rw [old, mul_zero]
    · simpa only [hi, hj, ↓reduceIte] using old

open Lean in
run_cmd do
  for decl in #[``tensorLocus_algebraic, ``tensorLocus_conic] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
