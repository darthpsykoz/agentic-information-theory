import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A local solvability step for the sufficiency part of the Jacobian criterion. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Filter Set
open scoped Topology

/-- When the equation at the base parameter is exactly a surjective linear
map of the unknowns, its zero set projects onto a neighborhood. -/
theorem implicit_range {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [FiniteDimensional ℂ E]
    (a : F) (f : E × F → G) (hf : ContDiff ℂ 1 f) (L : E →ₗ[ℂ] G)
    (hL : Function.Surjective L) (he : ∀ z, f (z, a) = L z) :
    ∀ᶠ b in 𝓝 a, ∃ z, f (z, b) = 0 := by
  let D := fderiv ℂ f (0, a)
  have hd : HasStrictFDerivAt f D (0, a) := hf.hasStrictFDerivAt one_ne_zero
  have hc : HasFDerivAt (fun z => f (z, a))
      (D.comp (ContinuousLinearMap.inl ℂ E F)) 0 :=
    hd.hasFDerivAt.comp (0 : E) (hasFDerivAt_prodMk_left 0 a)
  have hD : ∀ z, D (z, 0) = L z := by
    rw [show (fun z => f (z, a)) = L.toContinuousLinearMap from funext he] at hc
    exact fun z => DFunLike.congr_fun (hc.unique L.toContinuousLinearMap.hasFDerivAt) z
  let g := fun p : E × F => (f p, p.2)
  have hg : HasStrictFDerivAt g (D.prod (ContinuousLinearMap.snd ℂ E F)) (0,a) :=
    hd.prodMk hasStrictFDerivAt_snd
  have hs : (D.prod (ContinuousLinearMap.snd ℂ E F)).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨v, w⟩
    obtain ⟨z, hz⟩ := hL (v - D (0, w))
    refine ⟨(z, w), Prod.ext ?_ rfl⟩
    change D (z,w) = v
    rw [show (z,w) = (z, (0 : F)) + ((0 : E),w) by simp, map_add, hD, hz, sub_add_cancel]
  have hm : Set.range g ∈ 𝓝 ((0 : G), a) := by
    rw [show ((0 : G), a) = g (0,a) by simp [g, he], ← hg.map_nhds_eq_of_surj hs]
    exact Filter.range_mem_map
  have ht : Tendsto (fun b => ((0 : G), b)) (𝓝 a) (𝓝 ((0 : G),a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht hm] with b hb
  obtain ⟨⟨z,w⟩, hzw⟩ := hb
  have hw : w = b := congrArg Prod.snd hzw
  subst w
  exact ⟨z, congrArg Prod.fst hzw⟩


run_cmd do
  for result in #[``implicit_range] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
