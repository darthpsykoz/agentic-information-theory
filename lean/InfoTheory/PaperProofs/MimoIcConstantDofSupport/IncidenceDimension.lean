import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CoordinateCharts
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FunProp

/-! The dimension obstruction in Proposition 3(2). Covering all link
arrays by the coordinate charts forces the source dimension to be at
least the target dimension, by the dimension bound on smooth images. -/

open Module Finset Metric
namespace InfoTheory.PaperProofs.MimoIcConstantDof

variable {K M N x y : ℕ}

theorem chart_differentiable (s : Charts K M N x y) : Differentiable ℝ (chart s) := by
  apply differentiable_pi.mpr
  intro l
  apply differentiable_pi.mpr
  intro i
  simp only [chart,chartLink]
  split
  · apply Differentiable.sub
    · apply Differentiable.fun_sum
      intro j _
      apply Differentiable.fun_smul
      · fun_prop
      · apply differentiable_pi.mpr
        intro k
        simp only [graphVector,Pi.add_apply,Finset.sum_apply]
        apply Differentiable.add (by fun_prop)
        apply Differentiable.fun_sum
        intro r _
        by_cases hk : k = r.val
        · subst k
          simp
          fun_prop
        · simp [hk]
    · apply Differentiable.fun_sum
      intro r _
      fun_prop
  · fun_prop

theorem dimension_cover {p : DimensionPair M N} (hp : Attainable K M N p) :
    let x := p.1.val
    let y := p.2.val
    K*(K-1)*(M*N) ≤ K*(x*(M-x)) + (K*(y*(N-y)) + K*(K-1)*((M-x)*N + x*y)) := by
  classical
  let S := Charts K M N p.1.val p.2.val
  have he : (Set.univ : Set (LinkData K M N)) = ⋃ s : S, Set.range (chart s) := by
    ext H
    exact ⟨fun _ => Set.mem_iUnion.mpr (chart_cover hp H),fun _ => Set.mem_univ H⟩
  have hd := congrArg dimH he
  rw [Real.dimH_univ_eq_finrank,dimH_iUnion] at hd
  have hR (s : S) := (chart_differentiable s).dimH_range_le
  let x := p.1.val
  let y := p.2.val
  let D := K*(x*(M-x)) + (K*(y*(N-y)) + K*(K-1)*((M-x)*N + x*y))
  have hh : finrank ℝ (LinkData K M N) ≤ 2*D := by
    apply Nat.cast_le (α:=ENNReal) |>.mp
    rw [hd]
    apply iSup_le
    intro s
    apply (hR s).trans_eq
    congr 1
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,chart_dimension]
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,link_dimension] at hh
  exact Nat.le_of_mul_le_mul_left hh (by decide)

/-- Proposition 3(2). This proof uses the full cross-link array, including
only off-diagonal entries as chart targets. It does not require a
generic-smoothness or Jacobian criterion hypothesis. -/
theorem attainableDimensionCount (hK : 2 ≤ K) (M N : ℕ) : AttainableDimensionCount K M N := by
  intro p hp _ _
  have hh := dimension_cover hp
  dsimp only at hh ⊢
  have h1 : 1 ≤ K := by omega
  have hx : p.1.val ≤ M := by omega
  have hy : p.2.val ≤ N := by omega
  have hreal := (Nat.cast_le (α:=ℝ)).mpr hh
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h1,Nat.cast_sub hx,
    Nat.cast_sub hy,Nat.cast_one] at hreal
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ))
  linarith only [hreal]

run_cmd do
  for result in #[``chart_differentiable, ``dimension_cover, ``attainableDimensionCount] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
