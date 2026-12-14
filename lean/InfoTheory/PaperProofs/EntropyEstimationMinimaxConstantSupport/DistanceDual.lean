import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-! Supporting functionals for distance from a subspace in a real seminorm. -/

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private noncomputable def seminormDistance (p : Seminorm ℝ E) (S : Submodule ℝ E) (x : E) :
    ℝ :=
  sInf (Set.range fun y : S => p (x - y))

private theorem seminormDistance_bdd (p : Seminorm ℝ E) (S : Submodule ℝ E) (x : E) :
    BddBelow (Set.range fun y : S => p (x - y)) := by
  exact ⟨0, by rintro _ ⟨y, rfl⟩; exact apply_nonneg p _⟩

private theorem seminormDistance_nonneg (p : Seminorm ℝ E) (S : Submodule ℝ E) (x : E) :
    0 ≤ seminormDistance p S x := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨y, rfl⟩
  exact apply_nonneg p _

private theorem seminormDistance_le (p : Seminorm ℝ E) (S : Submodule ℝ E) (x : E) (y : S) :
    seminormDistance p S x ≤ p (x - y) :=
  csInf_le (seminormDistance_bdd p S x) ⟨y, rfl⟩

private theorem seminormDistance_eq_zero (p : Seminorm ℝ E) (S : Submodule ℝ E)
    {x : E} (hx : x ∈ S) : seminormDistance p S x = 0 := by
  have h := seminormDistance_le p S x ⟨x, hx⟩
  exact le_antisymm (by simpa using h) (seminormDistance_nonneg p S x)

private noncomputable def distanceSeminorm (p : Seminorm ℝ E) (S : Submodule ℝ E) :
    Seminorm ℝ E :=
  Seminorm.ofSMulLE (seminormDistance p S) (seminormDistance_eq_zero p S S.zero_mem)
    (by
      intro x y
      rw [le_iff_forall_pos_lt_add]
      intro ε hε
      obtain ⟨_, ⟨sx, rfl⟩, hx⟩ :=
        Real.lt_sInf_add_pos (Set.range_nonempty (fun s : S => p (x - s))) (half_pos hε)
      obtain ⟨_, ⟨sy, rfl⟩, hy⟩ :=
        Real.lt_sInf_add_pos (Set.range_nonempty (fun s : S => p (y - s))) (half_pos hε)
      have hs := seminormDistance_le p S (x + y) (sx + sy)
      rw [Submodule.coe_add, add_sub_add_comm] at hs
      have htri := map_add_le_add p (x - sx) (y - sy)
      change p (x - sx) < seminormDistance p S x + ε/2 at hx
      change p (y - sy) < seminormDistance p S y + ε/2 at hy
      linarith)
    (by
      intro c x
      rcases eq_or_ne c 0 with rfl | hc
      · simpa only [zero_smul, norm_zero, zero_mul] using
          (seminormDistance_eq_zero p S S.zero_mem).le
      have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [mul_comm, ← div_le_iff₀ hc']
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨s, rfl⟩
      apply (div_le_iff₀ hc').2
      have hs := seminormDistance_le p S (c • x) (c • s)
      rw [Submodule.coe_smul, ← smul_sub, map_smul_eq_mul, mul_comm] at hs
      exact hs)

/-- The distance to a subspace is attained by a seminorm-bounded linear functional
that annihilates the subspace. -/
theorem exists_supportingFunctional (p : Seminorm ℝ E) (S : Submodule ℝ E) (x : E) :
    ∃ L : E →ₗ[ℝ] ℝ, (∀ y ∈ S, L y = 0) ∧
      (∀ y, |L y| ≤ p y) ∧ L x = sInf (Set.range fun y : S => p (x - y)) := by
  let q := distanceSeminorm p S
  change ∃ L : E →ₗ[ℝ] ℝ, (∀ y ∈ S, L y = 0) ∧ (∀ y, |L y| ≤ p y) ∧ L x = q x
  by_cases hx : x = 0
  · refine ⟨0, by simp, ?_, by simp [hx]⟩
    intro y
    simpa using (apply_nonneg p y)
  let f := LinearMap.toSpanSingleton ℝ E x
  have hf : Function.Injective f := by
    intro a b hab
    have hh : (a - b) • x = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hx)
  let e := LinearEquiv.ofInjective f hf
  let g : f.range →ₗ[ℝ] ℝ := (LinearMap.toSpanSingleton ℝ ℝ (q x)).comp e.symm.toLinearMap
  have hg (c : ℝ) : g (e c) = c * q x := by
    simp [g, smul_eq_mul]
  have hcoe (c : ℝ) : ((e c : f.range) : E) = c • x := rfl
  have hdom (u : f.range) : g u ≤ q u := by
    obtain ⟨c, rfl⟩ := e.surjective u
    rw [hg, hcoe, map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg q x)
  obtain ⟨L, hext, hL⟩ := Module.Dual.exists_extension_of_le_seminorm_real f.range g hdom
  refine ⟨L, ?_, ?_, ?_⟩
  · intro y hy
    have hq : q y = 0 := seminormDistance_eq_zero p S hy
    exact abs_eq_zero.mp (le_antisymm ((hL y).trans_eq hq) (abs_nonneg _))
  · intro y
    apply (hL y).trans
    change seminormDistance p S y ≤ p y
    simpa using seminormDistance_le p S y 0
  · have h := hext (e 1)
    rw [hcoe, one_smul, hg, one_mul] at h
    exact h

open Lean in
run_cmd do
  for result in #[``exists_supportingFunctional] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
