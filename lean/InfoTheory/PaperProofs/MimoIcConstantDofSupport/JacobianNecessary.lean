import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FreeVariations
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianCertificate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ChartVariation

/-! Necessity in the Jacobian criterion of Proposition 3. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Finset

/-- Evaluate a chart covering a channel with freely variable coefficients.
Varying only the lower-left blocks realizes every target of the Jacobian
with the same two families of blocks. -/
theorem jacobian_necessary {K M N : ℕ} (p : DimensionPair M N) (hp : Attainable K M N p) :
    ∃ (U : LinkIndex K → Matrix (Fin p.2.val) (Fin p.1.val) ℂ)
      (D : LinkIndex K → Matrix (Fin (N-p.2.val)) (Fin (M-p.1.val)) ℂ),
      Function.Surjective (incidenceJacobian M N p.1.val p.2.val U D) := by
  obtain ⟨f, hf⟩ := exists_free_variations (LinkIndex K × Fin M × Fin N)
  let H : LinkData K M N := fun l a b => f (l,a,b)
  obtain ⟨C, ⟨A,B,F⟩, hC⟩ := chart_cover hp H
  let s (i : Fin K) := (C.1 i).val
  let t (j : Fin K) := (C.2 j).val
  let e (i : Fin K) : Fin p.1.val ≃ ↥(s i) :=
    (equivFinOfCardEq (C.1 i).property).symm
  let e' (i : Fin K) : Fin (M-p.1.val) ≃ ↥((s i)ᶜ) :=
    (equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, show (s i).card = _ from (C.1 i).property])).symm
  let g (j : Fin K) : Fin p.2.val ≃ ↥(t j) :=
    (equivFinOfCardEq (C.2 j).property).symm
  let g' (j : Fin K) : Fin (N-p.2.val) ≃ ↥((t j)ᶜ) :=
    (equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, show (t j).card = _ from (C.2 j).property])).symm
  let U : LinkIndex K → Matrix (Fin p.2.val) (Fin p.1.val) ℂ :=
    fun l u a => (F l).2 (e l.2.val a) (g l.1 u)
  let D : LinkIndex K → Matrix (Fin (N-p.2.val)) (Fin (M-p.1.val)) ℂ :=
    fun l q r => H l (e' l.2.val r).val (g' l.1 q).val -
      ∑ j : ↥(t l.1), B l.1 j (g' l.1 q) * H l (e' l.2.val r).val j.val
  refine ⟨U, D, ?_⟩
  intro w
  let v (l : LinkIndex K) (a : Fin M) (b : Fin N) : ℂ :=
    if ha : a ∈ s l.2.val then
      if hb : b ∈ (t l.1)ᶜ then
        w (l, (g' l.1).symm ⟨b,hb⟩, (e l.2.val).symm ⟨a,ha⟩)
      else 0
    else 0
  obtain ⟨d, hd, hv⟩ := hf (fun u => v u.1 u.2.1 u.2.2)
  have hvar (l : LinkIndex K) (a : Fin M) (b : Fin N) : d (H l a b) = v l a b :=
    hv (l,a,b)
  let z : Variables K M N p.1.val p.2.val → ℂ := Sum.elim
    (fun u => d (A u.1 (e u.1 u.2.2) (e' u.1 u.2.1)))
    (fun u => d (B u.1 (g u.1 u.2.2) (g' u.1 u.2.1)))
  refine ⟨z, ?_⟩
  funext u
  rcases u with ⟨l,q,a⟩
  have hs (r : ↥((s l.2.val)ᶜ)) (b : Fin N) : d (H l r.val b) = 0 := by
    rw [hvar]
    simp [v, mem_compl.mp r.property]
  have ht (a : Fin M) (j : ↥(t l.1)) : d (H l a j.val) = 0 := by
    rw [hvar]
    simp [v, j.property]
  have htarget : d (H l (e l.2.val a).val (g' l.1 q).val) = w (l,q,a) := by
    rw [hvar]
    unfold v
    rw [dite_eq_left (e l.2.val a).property, dite_eq_left (g' l.1 q).property]
    simp
  have hh := chartLink_variation (s l.2.val) (t l.1) (A l.2.val) (B l.1) (F l)
    (H l) (congrFun hC l) d hd hs ht (e l.2.val a) (g' l.1 q)
  rw [htarget, ← (g l.1).sum_comp, ← (e' l.2.val).sum_comp] at hh
  exact hh.symm

run_cmd do
  let axioms ← Lean.collectAxioms ``jacobian_necessary
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "jacobian_necessary depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
