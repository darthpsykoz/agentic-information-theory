import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalFlagGeometry

/-! Reverse the increasing hull flag into top-first edge layers. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical ENNReal NNReal BigOperators

/-- The endpoints of edge t in top-first order. -/
def reverseHullLower {M N : ℕ} (L : ℕ) (v : ℕ → DimensionPair M N) (t : ℕ) := v (L - 1 - t)
def reverseHullUpper {M N : ℕ} (L : ℕ) (v : ℕ → DimensionPair M N) (t : ℕ) := v (L - t)

/-- The exact output of `Configuration.hull_flag`, reversed, is a
`TopFirstEdgeFlag`; receive-rank monotonicity follows from subspace inclusion. -/
def topFirstEdgeFlag_of_hull_flag {K M N L : ℕ} {H : CrossLink K M N}
    (hK : 0 < K) (v : ℕ → DimensionPair M N) (C : ℕ → Configuration H)
    (huniform : ∀ i ≤ L, (C i).Uniform (v i))
    (hnested : ∀ i j, i < j → j ≤ L → (C i).Included (C j))
    (hW : ∀ i ≤ L, ∀ j, (C i).W j = Configuration.interference H (C i).V j)
    (hedge : ∀ i < L, let s := Configuration.edgeSlope (v i) (v (i+1))
      (C i).Minimizes s ∧ (C (i+1)).Minimizes s ∧
        (C i).functional s = K * (((v i).2.val : ℝ) - s * (v i).1.val))
    (hx : ∀ i < L, (v i).1 < (v (i+1)).1) :
    TopFirstEdgeFlag (L := L) H (reverseHullLower L v) (reverseHullUpper L v) := by
  let lo (t : Fin L) := L - 1 - t.val
  have hlo (t : Fin L) : lo t < L := by dsimp [lo]; omega
  have hnext (t : Fin L) : lo t + 1 = L - t.val := by dsimp [lo]; omega
  let j : Fin K := ⟨0,hK⟩
  refine {
    lower := fun t => C (lo t)
    upper := fun t => C (L - t.val)
    included := ?_
    lower_uniform := ?_
    upper_uniform := ?_
    minimizes := ?_
    upper_interference := ?_
    input_strict := ?_
    output_mono := ?_
    later_included := ?_ }
  · intro t
    apply hnested
    · rw [← hnext t]; omega
    · omega
  · intro t
    exact huniform (lo t) (Nat.le_of_lt (hlo t))
  · intro t
    exact huniform (L - t.val) (by omega)
  · intro t
    have h := (hedge (lo t) (hlo t)).1
    rw [hnext t] at h
    exact h
  · intro t a
    exact hW (L - t.val) (by omega) a
  · intro t
    have h := hx (lo t) (hlo t)
    rw [hnext t] at h
    exact h
  · intro t
    have hh := Submodule.finrank_mono ((hnested (lo t) (L-t.val) (by rw [← hnext t]; omega) (by omega)).2 j)
    rw [(huniform (lo t) (Nat.le_of_lt (hlo t))).2 j, (huniform (L-t.val) (by omega)).2 j] at hh
    exact hh
  · intro t z htz
    have hle : L - z.val ≤ lo t := by
      dsimp [lo]
      have ht := t.isLt
      have hz := z.isLt
      have hh := htz
      simp only [Fin.lt_def] at hh
      omega
    rcases hle.lt_or_eq with hlt | heq
    · exact hnested _ _ hlt (Nat.le_of_lt (hlo t))
    · rw [heq]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

open Lean in
run_cmd do
  for decl in #[``topFirstEdgeFlag_of_hull_flag] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
