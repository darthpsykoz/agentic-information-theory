import Mathlib

/-!
# Baire-category skeleton for finite-depth stabilization of multi-letter inner bounds

Abstract topological core of the attempt
`attempts/dm-interference-channel-capacity/2026-12-12-claude-opus-5-5-baire-depth-reduction.md`.

Setting: a parameter space `X` (the channel polytope for fixed alphabet sizes), a metric
space `E` (the rate plane), a family of closed-valued maps `H m : X → Set E` (the
normalized `m`-letter Han–Kobayashi regions) and `C : X → Set E` with
`C x = closure (⋃ m, H m x)` (the capacity region).  If every `H m` is Hausdorff
continuous (lower and upper hemicontinuous in the metric sense below), then

* `isClosed_setOf_subset` : `{x | A x ⊆ B x}` is closed when `A` is lower and `B` upper
  hemicontinuous with closed values;
* `isClosed_stabSet` : the depth-`k` stabilization set `{x | C x = H k x}` is closed;
* `dense_iUnion_interior_stabSet` : if `X` is a Baire space and every `x` stabilizes at
  some depth, then the points with a neighbourhood of uniformly bounded depth are dense;
* `not_mem_iUnion_interior_stabSet` : a point that is a limit of non-stabilizing points at
  every fixed depth has no neighbourhood of bounded depth;
* `hk_shift` : the seven Han–Kobayashi inequalities are stable under a uniform
  perturbation `s` of their right-hand sides after lowering both rates by `s` (clipped at
  `0`) — the step that turns uniform entropy continuity into Hausdorff continuity.
-/

open Set Filter Topology

namespace InfoTheory.PaperProofs.IcDepthBaire

variable {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]

/-- Upper hemicontinuity in the Hausdorff-metric sense. -/
def UpperHC (A : X → Set E) : Prop :=
  ∀ x, ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ r ∈ A y, ∃ s ∈ A x, dist r s < ε

/-- Lower hemicontinuity in the Hausdorff-metric sense. -/
def LowerHC (A : X → Set E) : Prop :=
  ∀ x, ∀ r ∈ A x, ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∃ s ∈ A y, dist r s < ε

theorem isClosed_setOf_subset (A B : X → Set E) (hA : LowerHC A) (hB : UpperHC B)
    (hBc : ∀ x, IsClosed (B x)) : IsClosed {x | A x ⊆ B x} := by
  refine isClosed_iff_frequently.2 fun x hx => ?_
  intro r hr
  rw [← (hBc x).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have h1 := hA x r hr (ε / 2) (half_pos hε)
  have h2 := hB x (ε / 2) (half_pos hε)
  obtain ⟨y, hy, ⟨s, hsA, hrs⟩, hyB⟩ := (hx.and_eventually (h1.and h2)).exists
  obtain ⟨u, huB, hsu⟩ := hyB s (hy hsA)
  exact ⟨u, huB, by linarith [dist_triangle r s u]⟩

/-- Depth-`k` stabilization set. -/
def stabSet (C : X → Set E) (H : ℕ → X → Set E) (k : ℕ) : Set X := {x | C x = H k x}

omit [TopologicalSpace X] in
theorem stabSet_eq_iInter (C : X → Set E) (H : ℕ → X → Set E)
    (hC : ∀ x, C x = closure (⋃ m, H m x)) (hHc : ∀ m x, IsClosed (H m x)) (k : ℕ) :
    stabSet C H k = ⋂ m, {x | H m x ⊆ H k x} := by
  ext x
  simp only [stabSet, mem_ofPred_eq, mem_iInter]
  constructor
  · intro h m
    rw [← h, hC x]
    exact (subset_iUnion (fun m => H m x) m).trans subset_closure
  · intro h
    apply le_antisymm
    · rw [hC x]
      exact closure_minimal (iUnion_subset h) (hHc k x)
    · rw [hC x]
      exact (subset_iUnion (fun m => H m x) k).trans subset_closure

theorem isClosed_stabSet (C : X → Set E) (H : ℕ → X → Set E)
    (hC : ∀ x, C x = closure (⋃ m, H m x)) (hHc : ∀ m x, IsClosed (H m x))
    (hl : ∀ m, LowerHC (H m)) (hu : ∀ m, UpperHC (H m)) (k : ℕ) :
    IsClosed (stabSet C H k) := by
  rw [stabSet_eq_iInter C H hC hHc]
  exact isClosed_iInter fun m => isClosed_setOf_subset _ _ (hl m) (hu k) (hHc k)

/-- **Baire reduction.** If every parameter stabilizes at some finite depth, then the
parameters admitting a neighbourhood of uniformly bounded depth form a dense set. -/
theorem dense_iUnion_interior_stabSet [BaireSpace X] (C : X → Set E) (H : ℕ → X → Set E)
    (hC : ∀ x, C x = closure (⋃ m, H m x)) (hHc : ∀ m x, IsClosed (H m x))
    (hl : ∀ m, LowerHC (H m)) (hu : ∀ m, UpperHC (H m))
    (hstab : ∀ x, ∃ k, C x = H k x) :
    Dense (⋃ k, interior (stabSet C H k)) := by
  apply dense_iUnion_interior_of_closed
  · exact fun k => isClosed_stabSet C H hC hHc hl hu k
  · exact eq_univ_of_forall fun x => mem_iUnion.2 (hstab x)

omit [PseudoMetricSpace E] in
/-- A point that lies in the closure of the non-stabilizing set at every depth has no
neighbourhood of bounded depth. -/
theorem not_mem_iUnion_interior_stabSet (C : X → Set E) (H : ℕ → X → Set E) (x₀ : X)
    (h : ∀ k, x₀ ∈ closure {x | C x ≠ H k x}) :
    x₀ ∉ ⋃ k, interior (stabSet C H k) := by
  simp only [mem_iUnion, not_exists]
  intro k hk
  have hc := h k
  have : {x | C x ≠ H k x} = (stabSet C H k)ᶜ := by ext x; simp [stabSet]
  rw [this, closure_compl] at hc
  exact hc hk

/-- The seven Han–Kobayashi inequalities `αR₁+βR₂ ≤ c` (with `(α,β)` in
`{(1,0),(0,1),(1,1)×3,(2,1),(1,2)}`), written with right-hand sides `a₁ a₂ s₁ s₂ s₃ t₁ t₂`. -/
def HKineq (a₁ a₂ s₁ s₂ s₃ t₁ t₂ r₁ r₂ : ℝ) : Prop :=
  0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₁ ≤ a₁ ∧ r₂ ≤ a₂ ∧ r₁ + r₂ ≤ s₁ ∧ r₁ + r₂ ≤ s₂ ∧ r₁ + r₂ ≤ s₃ ∧
    2 * r₁ + r₂ ≤ t₁ ∧ r₁ + 2 * r₂ ≤ t₂

/-- **Shift lemma.** If the right-hand sides for a perturbed channel exceed those of the
original channel by at most `δ` (and the original ones are nonnegative), then lowering both
rates by `δ` (clipped at `0`) maps a feasible point of the perturbed system to a feasible
point of the original one. -/
theorem hk_shift {a₁ a₂ s₁ s₂ s₃ t₁ t₂ a₁' a₂' s₁' s₂' s₃' t₁' t₂' r₁ r₂ δ : ℝ}
    (hδ : 0 ≤ δ)
    (h0 : 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ s₃ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂)
    (hd : a₁' ≤ a₁ + δ ∧ a₂' ≤ a₂ + δ ∧ s₁' ≤ s₁ + δ ∧ s₂' ≤ s₂ + δ ∧ s₃' ≤ s₃ + δ ∧
      t₁' ≤ t₁ + δ ∧ t₂' ≤ t₂ + δ)
    (hr : HKineq a₁' a₂' s₁' s₂' s₃' t₁' t₂' r₁ r₂) :
    HKineq a₁ a₂ s₁ s₂ s₃ t₁ t₂ (max (r₁ - δ) 0) (max (r₂ - δ) 0) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h0
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hd
  obtain ⟨p1, p2, e1, e2, e3, e4, e5, e6, e7⟩ := hr
  refine ⟨le_max_right _ _, le_max_right _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  rcases le_total (r₁ - δ) 0 with h1 | h1 <;>
  rcases le_total (r₂ - δ) 0 with h2 | h2 <;>
  simp only [max_eq_left, max_eq_right, h1, h2] <;>
  linarith

end InfoTheory.PaperProofs.IcDepthBaire

run_cmd do
  for result in #[``InfoTheory.PaperProofs.IcDepthBaire.isClosed_setOf_subset,
      ``InfoTheory.PaperProofs.IcDepthBaire.stabSet_eq_iInter,
      ``InfoTheory.PaperProofs.IcDepthBaire.isClosed_stabSet,
      ``InfoTheory.PaperProofs.IcDepthBaire.dense_iUnion_interior_stabSet,
      ``InfoTheory.PaperProofs.IcDepthBaire.not_mem_iUnion_interior_stabSet,
      ``InfoTheory.PaperProofs.IcDepthBaire.hk_shift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
