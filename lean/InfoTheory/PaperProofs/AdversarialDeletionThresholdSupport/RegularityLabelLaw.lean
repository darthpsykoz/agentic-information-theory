import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityEntropy
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.NestedPairing
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual finite law of translated nested pairing labels. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- One coordinate of the observable label vector, indexed in the manuscript
by a base width and a positive rational threshold. -/
structure RegularityLabelCoordinate where
  numerator : ℕ
  denominator : ℕ
  base : ℕ
  last : ℕ
  numerator_pos : 0 < numerator
  denominator_pos : 0 < denominator
  base_pos : 0 < base

/-- Translations and within-position demand indices are independently sampled
for every coordinate from the actual Cartesian product of finite choices. -/
abbrev RegularityLabelSample {J : Type*} (cfg : J → RegularityLabelCoordinate) :=
  ∀ j, Fin (pairingWidth (cfg j).base (cfg j).last) × Fin (cfg j).numerator

private theorem regularityLabelSample_nonempty {J : Type*} (cfg : J → RegularityLabelCoordinate) :
    Nonempty (RegularityLabelSample cfg) := by
  refine ⟨fun j => ⟨⟨0,?_⟩,⟨0,(cfg j).numerator_pos⟩⟩⟩
  exact Nat.mul_pos (cfg j).base_pos (by positivity)

/-- Encode the first-pairing level in a finite alphabet, with the endpoint
reserved for demands remaining unmet at the final level. -/
noncomputable def regularityFiniteLabel (g : ℤ → ℕ) (cfg : RegularityLabelCoordinate)
    (τ : ℤ) (d : GapDemand) {L : ℕ} (hL : cfg.last ≤ L) : Fin (L+2) := by
  classical
  exact if h : ∃ k ≤ cfg.last, ¬ demandUnpairedAt g cfg.numerator cfg.denominator cfg.base τ d k then
    ⟨Nat.find h, by have hh := (Nat.find_spec h).1; omega⟩ else ⟨L+1,by omega⟩

/-- The label tail event exactly recovers the residual status at a level. -/
theorem regularityFiniteLabel_tail (g : ℤ → ℕ) (cfg : RegularityLabelCoordinate)
    (τ : ℤ) (d : GapDemand) {L k : ℕ} (hL : cfg.last ≤ L) (hk : k ≤ cfg.last) :
    k < (regularityFiniteLabel g cfg τ d hL).val ↔
      demandUnpairedAt g cfg.numerator cfg.denominator cfg.base τ d k := by
  rw [demandUnpairedAt_iff_label g cfg.numerator cfg.denominator cfg.base τ d hk]
  unfold demandLabel regularityFiniteLabel
  split_ifs with h
  · exact ENat.natCast_lt_natCast.symm
  · simp [show k < L+1 by omega]

/-- The actual vector emitted at a fixed position under a draw of all shifts
and demand indices. -/
noncomputable def regularityLabelVector {J : Type*} (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate)
    {L : ℕ} (hL : ∀ j, (cfg j).last ≤ L) (pos : ℤ) (sample : RegularityLabelSample cfg) : J → Fin (L+2) :=
  fun j => regularityFiniteLabel g (cfg j) ((sample j).1.val : ℤ) (pos,(sample j).2.val) (hL j)

/-- Conditional label law at a fixed position, with independent uniform
translations and demand indices in the coordinates. -/
noncomputable def regularityLabelAt {J : Type*} [Fintype J] [DecidableEq J] (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate)
    {L : ℕ} (hL : ∀ j, (cfg j).last ≤ L) (pos : ℤ) : ProbDist (J → Fin (L+2)) := by
  classical
  letI := regularityLabelSample_nonempty cfg
  exact ProbDist.uniform.map (regularityLabelVector g cfg hL pos)

/-- The uniform-position law of the exact label vector on a half-open
integer subinterval. -/
noncomputable def regularityIntervalLabelLaw {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L len : ℕ}
    (hL : ∀ j, (cfg j).last ≤ L) (hl : 0 < len) (left : ℤ) : ProbDist (J → Fin (L+2)) :=
  dyadicLawMean hl fun i => regularityLabelAt g cfg hL (left+(i.val : ℤ))

private theorem regularityLabelLaw_ext {X : Type*} [Fintype X] {P Q : ProbDist X}
    (h : ∀ x, P.pmf x = Q.pmf x) : P=Q := by
  cases P
  cases Q
  congr
  exact funext h

/-- Splitting a half-open interval into equal-width children gives exactly the
arithmetic mean of their conditional label laws. -/
theorem regularityIntervalLabelLaw_refine {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L m n : ℕ}
    (hL : ∀ j, (cfg j).last ≤ L) (hm : 0 < m) (hn : 0 < n) (left : ℤ) :
    regularityIntervalLabelLaw g cfg hL (Nat.mul_pos hm hn) left =
      dyadicLawMean hm (fun i => regularityIntervalLabelLaw g cfg hL hn (left+((i.val*n : ℕ) : ℤ))) := by
  classical
  let f (i : Fin (m*n)) := regularityLabelAt g cfg hL (left+(i.val : ℤ))
  have hf (i : Fin m) (j : Fin n) :
      f (finProdFinEquiv (i,j)) = regularityLabelAt g cfg hL (left+((i.val*n : ℕ) : ℤ)+(j.val : ℤ)) := by
    apply congrArg (regularityLabelAt g cfg hL)
    dsimp [finProdFinEquiv]
    push_cast
    ring
  apply regularityLabelLaw_ext
  intro x
  unfold regularityIntervalLabelLaw dyadicLawMean
  dsimp only
  have hh : ∑ k : Fin (m*n), (f k).pmf x = ∑ i : Fin m, ∑ j : Fin n,
      (regularityLabelAt g cfg hL (left+((i.val*n : ℕ) : ℤ)+(j.val : ℤ))).pmf x := by
    rw [← Fintype.sum_equiv finProdFinEquiv (fun ij => (f (finProdFinEquiv ij)).pmf x)
      (fun k => (f k).pmf x) (fun _ => rfl),Fintype.sum_prod_type]
    simp only [hf]
  change (∑ k, (f k).pmf x)/((m*n : ℕ) : ℝ) = _
  rw [hh,← Finset.sum_div,Nat.cast_mul,div_div]
  ring

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
