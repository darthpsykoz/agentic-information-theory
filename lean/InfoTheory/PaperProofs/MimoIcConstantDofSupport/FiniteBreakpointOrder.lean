import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EnvelopeSlopeRuns
import Mathlib.Data.Finset.Sort

/-! Increasing enumeration of a finite set of envelope breakpoints. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical BigOperators

theorem finite_breakpoints_enumerate (M : ℕ) (hM : 0 < M) (S : Finset ℕ)
    (h0 : 0 ∈ S) (hMmem : M ∈ S) (hbound : ∀ x ∈ S, x ≤ M) :
    ∃ L : ℕ, ∃ x : ℕ → ℕ, 0 < L ∧ x 0 = 0 ∧ x L = M ∧
      (∀ i ≤ L, x i ∈ S) ∧
      (∀ i < L, x i < x (i+1)) ∧
      (∀ i < L, ∀ z ∈ S, x i < z → z < x (i+1) → False) := by
  have hc : 1 < S.card := Finset.one_lt_card.mpr ⟨0,h0,M,hMmem,by omega⟩
  let L := S.card - 1
  have hL : 0 < L := by dsimp [L]; omega
  have hcard : S.card = L+1 := by dsimp [L]; omega
  let e : Fin (L+1) ↪o ℕ := S.orderEmbOfFin hcard
  let x (i : ℕ) : ℕ := if h : i ≤ L then e ⟨i,by omega⟩ else 0
  have hx (i : ℕ) (hi : i ≤ L) : x i = e ⟨i,by omega⟩ := by simp [x,hi]
  have hemin : S.min' ⟨0,h0⟩ = 0 := by
    apply le_antisymm
    · exact Finset.min'_le S 0 h0
    · exact Nat.zero_le _
  have hemax : S.max' ⟨M,hMmem⟩ = M := by
    apply le_antisymm
    · exact Finset.max'_le S ⟨M,hMmem⟩ M hbound
    · exact Finset.le_max' S M hMmem
  have hfirst : e ⟨0,by omega⟩ = 0 := by
    rw [show e = S.orderEmbOfFin hcard from rfl, Finset.orderEmbOfFin_zero hcard (by omega)]
    exact hemin
  have hlast : e ⟨L,by omega⟩ = M := by
    have hh := Finset.orderEmbOfFin_last hcard (by omega)
    have heq : (⟨L,by omega⟩ : Fin (L+1)) = ⟨L+1-1,by omega⟩ := by apply Fin.ext; simp
    rw [heq]
    change S.orderEmbOfFin hcard _ = M
    rw [hh]
    exact hemax
  refine ⟨L,x,hL,?_,?_,?_,?_,?_⟩
  · rw [hx 0 (by omega),hfirst]
  · rw [hx L le_rfl,hlast]
  · intro i hi
    rw [hx i hi]
    exact Finset.orderEmbOfFin_mem S hcard _
  · intro i hi
    rw [hx i (by omega),hx (i+1) (by omega)]
    exact e.strictMono (by simpa only [Fin.lt_def] using Nat.lt_succ_self i)
  · intro i hi z hz hleft hright
    have hrange : z ∈ Set.range e := by
      rw [show e = S.orderEmbOfFin hcard from rfl, Finset.range_orderEmbOfFin]
      exact hz
    obtain ⟨j,hj⟩ := hrange
    rw [hx i (by omega), ← hj] at hleft
    rw [hx (i+1) (by omega), ← hj] at hright
    have hli : (⟨i,by omega⟩ : Fin (L+1)) < j := e.lt_iff_lt.mp hleft
    have hri : j < (⟨i+1,by omega⟩ : Fin (L+1)) := e.lt_iff_lt.mp hright
    simp only [Fin.lt_def] at hli hri
    omega

open Lean in
run_cmd do
  for decl in #[``finite_breakpoints_enumerate] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
