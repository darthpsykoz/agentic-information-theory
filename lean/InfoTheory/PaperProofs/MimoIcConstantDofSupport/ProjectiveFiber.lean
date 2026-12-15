import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Finiteness.Ideal

/-! Elimination of one projective block for Lemma 1. If the special fiber
of a homogeneous ideal has no nonzero point, Nullstellensatz puts an entire
degree in the specialized ideal. Nakayama gives a polynomial separating this
fiber from all fibers that have nonzero solutions. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MvPolynomial
open scoped Pointwise

variable {σ : Type} {R : Type} [CommRing R]

private theorem homogeneous_mem_irrelevant_pow {n : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ homogeneousSubmodule σ R n) :
    p ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ R))) ^ n := by
  let J := Ideal.span (Set.range (X : σ → MvPolynomial σ R))
  have h : homogeneousSubmodule σ R 1 ≤ J.restrictScalars R := by
    rw [homogeneousSubmodule_one_eq_span_X]
    exact Submodule.span_le.mpr fun _ hx => Ideal.subset_span hx
  rw [← homogeneousSubmodule_one_pow] at hp
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hp ⊢
    exact Submodule.mul_induction_on hp
      (fun _ hx _ hy => Ideal.mul_mem_mul (ih hx) (h hy))
      (fun _ _ hx hy => Submodule.add_mem _ hx hy)

private theorem homogeneous_kernel {n : ℕ} (e : R →+* ℂ) {p : MvPolynomial σ R}
    (hp : p ∈ homogeneousSubmodule σ R n) (he : MvPolynomial.map e p = 0) :
    p ∈ RingHom.ker e • homogeneousSubmodule σ R n := by
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro d hd
  have hz : p.coeff d ∈ RingHom.ker e := by
    rw [RingHom.mem_ker, ← coeff_map, he]; simp
  have hm : monomial d (1 : R) ∈ homogeneousSubmodule σ R n :=
    isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hd))
  simpa only [smul_monomial, smul_eq_mul, mul_one] using Submodule.smul_mem_smul hz hm


theorem projectiveFiber_separator [Fintype σ] (e : R →+* ℂ) (he : Function.Surjective e)
    (I : Ideal (MvPolynomial σ R))
    (hI : ∀ p ∈ I, ∀ n, homogeneousComponent n p ∈ I)
    (hz : ∀ y : σ → ℂ, (∀ p ∈ I, eval y (MvPolynomial.map e p) = 0) → y = 0) :
    ∃ r : R, e r = 1 ∧ ∃ n : ℕ, ∀ i : σ, r • (X i : MvPolynomial σ R) ^ n ∈ I := by
  let f := MvPolynomial.map (σ := σ) e
  let J := I.map f
  let B := Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ))
  have hrad : B ≤ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    have hzero := hz y fun p hp => (mem_zeroLocus_iff.mp hy) (f p) (Ideal.mem_map_of_mem f hp)
    simp [hzero]
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (Submodule.fg_span (Set.finite_range _))
  let H := homogeneousSubmodule σ R n
  have hle : H ≤ I.restrictScalars R ⊔ RingHom.ker e • H := by
    intro p hp
    have hm : f p ∈ J := hn (homogeneous_mem_irrelevant_pow
      (IsHomogeneous.map (show p.IsHomogeneous n from hp) e))
    obtain ⟨q, hq, hqp⟩ := (Ideal.mem_map_iff_of_surjective f
      (MvPolynomial.map_surjective e he)).mp hm
    have hker : MvPolynomial.map e (p - homogeneousComponent n q) = 0 := by
      change f _ = 0
      rw [map_sub, sub_eq_zero, ← hqp]
      have hcomm : f (homogeneousComponent n q) = homogeneousComponent n (f q) := by
        ext1 d
        by_cases hd : d.degree = n <;> simp [f, coeff_map, coeff_homogeneousComponent, hd]
      rw [hcomm, hqp]
      exact (homogeneousComponent_eq_self (IsHomogeneous.map
        (show p.IsHomogeneous n from hp) e)).symm
    exact Submodule.mem_sup.mpr ⟨_, hI q hq n, _, homogeneous_kernel e
      (H.sub_mem hp (homogeneousComponent_mem n q)) hker, add_sub_cancel _ _⟩
  obtain ⟨r, hr, hmul⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (homogeneousSubmodule_fg σ R n) le_rfl hle
  refine ⟨r, ?_, n, fun i => hmul (Submodule.smul_mem_pointwise_smul _ _ _
    (isHomogeneous_X_pow i n))⟩
  simpa [RingHom.mem_ker, sub_eq_zero] using hr


run_cmd do
  for result in #[``projectiveFiber_separator] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
