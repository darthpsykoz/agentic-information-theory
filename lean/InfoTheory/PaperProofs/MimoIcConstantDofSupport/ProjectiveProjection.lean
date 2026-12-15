import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectiveFiber
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AlgebraicNull
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConicVanishing

/-! Closedness of the image after projecting out a nonzero conic block. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MvPolynomial

variable {ι σ : Type}

private def fiberEval (x : ι → ℂ) (y : σ → ℂ) :
    MvPolynomial σ (MvPolynomial ι ℂ) →+* ℂ :=
  (eval y).comp (MvPolynomial.map (eval x))

private def splitPolynomial :
    MvPolynomial (ι ⊕ σ) ℂ →+* MvPolynomial σ (MvPolynomial ι ℂ) :=
  eval₂Hom (C.comp C) (Sum.elim (fun i => C (X i)) X)

private theorem fiberEval_split (x : ι → ℂ) (y : σ → ℂ) (p : MvPolynomial (ι ⊕ σ) ℂ) :
    fiberEval x y (splitPolynomial p) = eval (Sum.elim x y) p := by
  have h : (fiberEval x y).comp splitPolynomial = eval (Sum.elim x y) := by
    ext a
    · simp [fiberEval, splitPolynomial]
    · cases a <;> simp [fiberEval, splitPolynomial]
  exact DFunLike.congr_fun h p

private def fiberIdeal (S : Set ((ι ⊕ σ) → ℂ)) :
    Ideal (MvPolynomial σ (MvPolynomial ι ℂ)) where
  carrier := {p | ∀ x y, Sum.elim x y ∈ S → fiberEval x y p = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro p q hp hq x y h
    rw [map_add, hp x y h, hq x y h, add_zero]
  smul_mem' := by
    intro a p hp x y h
    rw [smul_eq_mul, map_mul, hp x y h, mul_zero]

theorem projective_projection (ι σ : Type) [Fintype ι] [Fintype σ]
    (S : Set ((ι ⊕ σ) → ℂ)) (hS : AlgebraicSet S)
    (hc : ∀ (x : ι → ℂ) (y : σ → ℂ), Sum.elim x y ∈ S →
      ∀ c : ℂ, Sum.elim x (c • y) ∈ S) :
    AlgebraicSet {x : ι → ℂ | ∃ y : σ → ℂ, y ≠ 0 ∧ Sum.elim x y ∈ S} := by
  intro a ha
  have hI : ∀ p ∈ fiberIdeal S, ∀ n, homogeneousComponent n p ∈ fiberIdeal S := by
    intro p hp n x y h
    exact homogeneous_eval_vanish p x y (fun c => hp x (c • y) (hc x y h c)) n
  have hz : ∀ y : σ → ℂ, (∀ p ∈ fiberIdeal S, fiberEval a y p = 0) → y = 0 := by
    intro y hy
    by_contra hne
    obtain ⟨p, hp, hvan⟩ := hS (Sum.elim a y) (fun h => ha ⟨y, hne, h⟩)
    have hmem : splitPolynomial p ∈ fiberIdeal S := by
      intro x z hx
      rw [fiberEval_split]
      exact hvan _ hx
    exact hp ((fiberEval_split a y p).symm.trans (hy _ hmem))
  obtain ⟨r, hr, n, hn⟩ := projectiveFiber_separator (eval a)
    (fun z => ⟨C z, by simp⟩) (fiberIdeal S) hI hz
  refine ⟨r, hr.trans_ne one_ne_zero, ?_⟩
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  have h := hn i x y hxy
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_pow] at h
  simpa [fiberEval, pow_ne_zero n hi, hi] using h


run_cmd do
  for result in #[``projective_projection] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
