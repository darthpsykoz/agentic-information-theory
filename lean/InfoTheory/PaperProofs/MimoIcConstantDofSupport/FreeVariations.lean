module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Smooth.Field

/-! Algebraic variations of independent channel coefficients for Proposition 3.
A lift to the dual numbers supplies a Leibniz rule on all complex numbers.
These additive maps need not be continuous. -/

public section

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open TrivSqZeroExt MvPolynomial Cardinal

private theorem lift_variation {A : Type} [CommRing A] [Algebra A ℂ]
    [Algebra.FormallySmooth A ℂ] (f : A →+* DualNumber ℂ)
    (hf : ∀ a, (f a).fst = algebraMap A ℂ a) :
    ∃ d : ℂ →+ ℂ, (∀ x y, d (x*y) = d x * y + x * d y) ∧
      ∀ a : A, d (algebraMap A ℂ a) = (f a).snd := by
  let : Algebra A (DualNumber ℂ) := f.toAlgebra
  let π : DualNumber ℂ →ₐ[A] ℂ :=
    { (fstHom ℂ ℂ ℂ).toRingHom with commutes' := hf }
  have hπ : Function.Surjective π := fun z => ⟨inl z, rfl⟩
  have hk : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq ℂ ℂ⟩
  let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A ℂ) π hπ hk
  have hl (z : ℂ) : (l z).fst = z :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A ℂ) π hπ hk z
  let d : ℂ →+ ℂ :=
    { toFun := fun z => (l z).snd
      map_zero' := by simp
      map_add' := by intros; simp }
  refine ⟨d, ?_, ?_⟩
  · intro x y
    change (l (x*y)).snd = (l x).snd * y + x * (l y).snd
    rw [map_mul, DualNumber.snd_mul, hl, hl, add_comm]
  · intro a
    change (l (algebraMap A ℂ a)).snd = _
    rw [l.commutes]
    rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem basis_variation {σ : Type} {b : σ → ℂ} (hb : IsTranscendenceBasis ℚ b)
    (v : σ → ℂ) :
    ∃ d : ℂ →+ ℂ, (∀ x y, d (x*y) = d x * y + x * d y) ∧ ∀ i, d (b i) = v i := by
  let A := Algebra.adjoin ℚ (Set.range b)
  let L := IntermediateField.adjoin ℚ (Set.range b)
  have : Algebra.IsAlgebraic L ℂ := hb.isAlgebraic_field
  have : Algebra.FormallyEtale L ℂ := Algebra.FormallyEtale.of_isSeparable L ℂ
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth A ℂ := .comp A L ℂ
  let w : σ → DualNumber ℂ := fun i => (b i, v i)
  let e := hb.1.aevalEquiv
  let f : A →ₐ[ℚ] DualNumber ℂ := (aeval w).comp e.symm.toAlgHom
  have hp : (fstHom ℚ ℂ ℂ).comp (aeval w) = aeval b := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  have hf (a : A) : (f a).fst = algebraMap A ℂ a := by
    change ((fstHom ℚ ℂ ℂ).comp (aeval w)) (e.symm a) = _
    rw [hp]
    exact hb.1.aeval_repr a
  obtain ⟨d, hd, he⟩ := lift_variation f.toRingHom hf
  refine ⟨d, hd, fun i => ?_⟩
  have h := he (e (X i))
  change d (aeval b (X i)) = (aeval w (e.symm (e (X i)))).snd at h
  rw [e.symm_apply_apply, aeval_X, aeval_X] at h
  exact h

/-- Choose a finite array of complex coefficients on which an additive
Leibniz map can take any prescribed array of first variations. -/
theorem exists_free_variations (ι : Type) [Fintype ι] :
    ∃ f : ι → ℂ, ∀ v : ι → ℂ, ∃ d : ℂ →+ ℂ,
      (∀ x y, d (x*y) = d x * y + x * d y) ∧ ∀ i, d (f i) = v i := by
  obtain ⟨σ, b, hb⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have hc : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    b hb mk_le_aleph0 hc
  have hi : #ι ≤ #σ := mk_le_aleph0.trans (hc.le.trans_eq he)
  obtain ⟨e⟩ : Nonempty (ι ↪ σ) := hi
  refine ⟨b ∘ e, fun v => ?_⟩
  obtain ⟨d, hd, h⟩ := basis_variation hb (Function.extend e v 0)
  exact ⟨d, hd, fun i => (h (e i)).trans (e.injective.extend_apply v 0 i)⟩

run_cmd do
  for result in #[``lift_variation, ``basis_variation, ``exists_free_variations] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
