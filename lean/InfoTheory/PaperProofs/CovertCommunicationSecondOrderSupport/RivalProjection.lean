import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ScoreIntervals

/-! The active coordinates of an actual binary channel word have the
active product law. In particular, two disjoint active blocks give
independent scores in the pairwise reliability estimate. -/

open Finset
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {n : ℕ} {Y : Type*} [Fintype Y]

/-- Binary input with precisely the indicated active coordinates. -/
def shellInput (S : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ S)

/-- Reindex a selected output block by an initial segment. -/
def restrictOutput (S : Finset (Fin n)) {m : ℕ} (h : S.card = m) (z : Fin n → Y) :
    Fin m → Y := fun j => z ((Finset.equivFinOfCardEq h).symm j)

/-- Reindexing preserves the sum of single-letter scores. -/
theorem restrict_score (B : DMC Bool Y) (S : Finset (Fin n)) {m : ℕ}
    (h : S.card = m) (z : Fin n → Y) :
    activeScoreSum B (restrictOutput S h z) = ∑ i ∈ S, activeScore B (z i) := by
  rw [Finset.sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
  exact Fintype.sum_equiv (Finset.equivFinOfCardEq h).symm _ _ (fun _ => rfl)

/-- Split the output word into the selected active positions and their
complement. Summing over the complement removes all its channel factors. -/
private theorem project_active {I : Type} [Fintype I] [DecidableEq I]
    (B : DMC Bool Y) (V : Finset (Fin n)) (a : I → Fin n)
    (ha : Function.Injective a) (hv : ∀ i, a i ∈ V) (F : (I → Y) → ℝ) :
    (∑ z, (B.power n).trans (shellInput V) z * F (fun i => z (a i))) =
      ∑ x : I → Y, (∏ i, B.trans true (x i)) * F x := by
  classical
  let J := {j : Fin n // j ∉ Set.range a}
  let e : I ⊕ J ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective a ha) (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range a))
  let d : (Fin n → Y) ≃ (I → Y) × (J → Y) :=
    (Equiv.arrowCongr e.symm (Equiv.refl Y)).trans (Equiv.sumArrowEquivProdArrow I J Y)
  let R (j : J) (y : Y) := B.trans (shellInput V j) y
  have hR : (∑ t : J → Y, ∏ j, R j (t j)) = 1 := by
    rw [← Fintype.prod_sum R]
    exact prod_eq_one fun j _ => B.sum_one _
  have hp (z : Fin n → Y) :
      (B.power n).trans (shellInput V) z =
        (∏ i, B.trans true ((d z).1 i)) * (∏ j, R j ((d z).2 j)) := by
    let W (i : Fin n) := B.trans (shellInput V i) (z i)
    change (∏ i, W i) = _
    rw [← Equiv.prod_comp e W, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) rfl
    change B.trans (shellInput V (a i)) (z (a i)) = B.trans true (z (a i))
    simp [shellInput, hv i]
  calc
    _ = ∑ p : (I → Y) × (J → Y),
        (∏ i, B.trans true (p.1 i)) * (∏ j, R j (p.2 j)) * F p.1 := by
      refine Fintype.sum_equiv d _ _ fun z => ?_
      rw [hp]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← sum_mul, ← mul_sum, hR, mul_one]

/-- The active outputs of a fixed word are i.i.d. with the active row. -/
theorem one_active_projection (B : DMC Bool Y) (S : Finset (Fin n)) {m : ℕ}
    (hs : S.card = m) (F : (Fin m → Y) → ℝ) :
    (∑ z, (B.power n).trans (shellInput S) z * F (restrictOutput S hs z)) =
      ∑ x, (iidDist (dmcRow B true) m).pmf x * F x := by
  let e := (Finset.equivFinOfCardEq hs).symm
  exact project_active B S (fun i => (e i : Fin n))
    (Subtype.val_injective.comp e.injective) (fun i => (e i).property) F

/-- Disjoint active blocks have independent output laws, even when the
transmitted support also contains other active positions. -/
theorem two_active_projection (B : DMC Bool Y) (V S T : Finset (Fin n)) {m : ℕ}
    (hs : S.card = m) (ht : T.card = m) (hS : S ⊆ V) (hT : T ⊆ V) (hd : Disjoint S T)
    (F : (Fin m → Y) → (Fin m → Y) → ℝ) :
    (∑ z, (B.power n).trans (shellInput V) z * F (restrictOutput S hs z) (restrictOutput T ht z)) =
      ∑ x, ∑ y, (iidDist (dmcRow B true) m).pmf x *
        (iidDist (dmcRow B true) m).pmf y * F x y := by
  let s := (Finset.equivFinOfCardEq hs).symm
  let t := (Finset.equivFinOfCardEq ht).symm
  let a : Fin m ⊕ Fin m → Fin n := Sum.elim (fun i => s i) (fun j => t j)
  have hne (i j : Fin m) : (s i : Fin n) ≠ (t j : Fin n) :=
    fun h => disjoint_left.mp hd (s i).property (h.symm ▸ (t j).property)
  have ha : Function.Injective a := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (s.injective (Subtype.ext h))
    · exact (hne i j h).elim
    · exact (hne j i h.symm).elim
    · exact congrArg Sum.inr (t.injective (Subtype.ext h))
  have hv : ∀ i, a i ∈ V
    | .inl i => hS (s i).property
    | .inr i => hT (t i).property
  let G (x : Fin m ⊕ Fin m → Y) := F (x ∘ Sum.inl) (x ∘ Sum.inr)
  refine (project_active B V a ha hv G).trans ?_
  rw [← Fintype.sum_prod_type' (fun x y => (iidDist (dmcRow B true) m).pmf x *
    (iidDist (dmcRow B true) m).pmf y * F x y)]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) Y) _ _ fun x => ?_
  rw [Fintype.prod_sum_type]
  rfl

end

run_cmd do
  for result in #[``shellInput, ``restrictOutput, ``restrict_score, ``project_active,
      ``one_active_projection, ``two_active_projection] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
