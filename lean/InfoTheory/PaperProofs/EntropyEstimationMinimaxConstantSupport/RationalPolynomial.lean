import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic
import Lean

open scoped Polynomial

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

open Polynomial

noncomputable def rationalPolynomialMap (l u : ℝ) : ℚ[X] →+* C(Set.Icc l u, ℝ) :=
  (Polynomial.toContinuousMapOnAlgHom (Set.Icc l u)).toRingHom.comp
    (Polynomial.mapRingHom (Rat.castHom ℝ))

theorem exists_rat_polynomial_Icc {l u : ℝ} (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc l u)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℚ[X], ∀ x ∈ Set.Icc l u,
      |(p.map (Rat.castHom ℝ)).eval x - f x| < ε := by
  let S := (rationalPolynomialMap l u).range
  let T := S.topologicalClosure
  have hconst : ∀ a : ℝ, (a • (1 : C(Set.Icc l u, ℝ))) ∈ T := by
    intro a
    refine (Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ))).induction_on (p := fun a : ℝ => a • (1 : C(Set.Icc l u, ℝ)) ∈ T) a ?_ ?_
    · exact S.isClosed_topologicalClosure.preimage (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => (1 : C(Set.Icc l u, ℝ)))))
    · intro q
      apply S.le_topologicalClosure
      refine ⟨Polynomial.C q, ?_⟩
      ext x
      simp [rationalPolynomialMap]
  have hpoly : ∀ p : ℝ[X], p.toContinuousMapOn (Set.Icc l u) ∈ T := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      convert T.add_mem hp hq using 1 <;> ext x <;> simp
    | monomial n a =>
      have hx : (Polynomial.X : ℝ[X]).toContinuousMapOn (Set.Icc l u) ∈ T := by
        apply S.le_topologicalClosure
        refine ⟨Polynomial.X, ?_⟩
        ext x
        simp [rationalPolynomialMap]
      convert T.mul_mem (hconst a) (T.pow_mem hx n) using 1 <;> ext x <;> simp
  let F : C(Set.Icc l u, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hF : F ∈ T := by
    have hcl : (polynomialFunctions (Set.Icc l u) : Set C(Set.Icc l u, ℝ)) ⊆ T := by
      rw [polynomialFunctions_coe]
      rintro g ⟨p, rfl⟩
      exact hpoly p
    exact closure_minimal hcl S.isClosed_topologicalClosure
      (continuousMap_mem_polynomialFunctions_closure l u F)
  have hnear := Metric.mem_closure_iff.mp hF ε hε
  obtain ⟨g, hgS, hg⟩ := hnear
  obtain ⟨p, rfl⟩ := hgS
  refine ⟨p, ?_⟩
  intro x hx
  have hn : ‖rationalPolynomialMap l u p - F‖ < ε := by simpa [dist_eq_norm, norm_sub_rev] using hg
  have he := (ContinuousMap.norm_lt_iff _ hε).mp hn ⟨x, hx⟩
  change |(p.map (Rat.castHom ℝ)).eval x - f x| < ε at he
  exact he

run_cmd do
  let axioms ← Lean.collectAxioms ``exists_rat_polynomial_Icc
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_rat_polynomial_Icc depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
