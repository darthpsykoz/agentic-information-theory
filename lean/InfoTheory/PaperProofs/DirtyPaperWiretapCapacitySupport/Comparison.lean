import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Deterministic comparison steps of the finite-blocklength converse. -/

open Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- The scalar conclusion of the conditional-estimation argument in Lemma 4.
The hypothesis with square roots is the paper's normalized Minkowski bound. -/
theorem mmse_comparison {e eStar m c lambda : ℝ}
    (he : 0 < e) (heStar : 0 < eStar) (hm : 0 ≤ m) (hc : 0 < c)
    (hlambda : 0 ≤ lambda)
    (hInformation : -Real.log e / 2 ≤ -Real.log eStar / 2)
    (hMinkowski : Real.sqrt e ≤ (1 - c * lambda) * Real.sqrt eStar + c * Real.sqrt m) :
    eStar ≤ e ∧ lambda ^ 2 * eStar ≤ m := by
  have he' : eStar ≤ e := by
    by_contra! h
    have := Real.log_lt_log he h
    linarith
  have hroot := Real.sqrt_le_sqrt he'
  have hprod : lambda * Real.sqrt eStar ≤ Real.sqrt m := by
    apply (le_of_mul_le_mul_left ?_ hc)
    nlinarith
  refine ⟨he', ?_⟩
  calc
    lambda ^ 2 * eStar = (lambda * Real.sqrt eStar)^2 := by
      rw [mul_pow, Real.sq_sqrt heStar.le]
    _ ≤ (Real.sqrt m)^2 := pow_le_pow_left₀ (by positivity) hprod 2
    _ = m := Real.sq_sqrt hm

/-- A differentiable comparison cannot move above its starting difference when
its derivative has the required sign at every nonnegative difference. -/
theorem interior_endpoint_comparison {F g : ℝ → ℝ} {a b : ℝ}
    (hab : b < a) (hF : ContinuousOn F (Icc b a)) (hg : ContinuousOn g (Icc b a))
    (hdF : ∀ t ∈ Ioo b a, DifferentiableAt ℝ F t)
    (hdg : ∀ t ∈ Ioo b a, DifferentiableAt ℝ g t)
    (hFb : 0 ≤ F b) (hgb : g b = 0)
    (hDeriv : ∀ t ∈ Ioo b a, g t ≤ F t → deriv F t ≤ deriv g t) :
    F a - F b ≤ g a := by
  let D := fun t => F t - g t
  let K := Icc b a ∩ D ⁻¹' Iic (D b)
  have hDB : 0 ≤ D b := by dsimp [D]; linarith
  have hcD : ContinuousOn D (Icc b a) := hF.sub hg
  have hK : IsCompact K := hcD.lowerSemicontinuousOn.isCompact_inter_preimage_Iic
    isCompact_Icc (D b)
  have hb : b ∈ K := ⟨⟨le_rfl, hab.le⟩, by show D b ≤ D b; exact le_rfl⟩
  obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn ⟨b, hb⟩ continuous_id.continuousOn
  have ht_mem : t ∈ Icc b a := ht.1
  have ht_bd : D t ≤ D b := ht.2
  suffices hda : D a ≤ D b by
    dsimp [D] at hda
    linarith
  by_contra! hbad
  have hta : t < a := lt_of_le_of_ne ht_mem.2 (fun h => by subst t; exact hbad.not_ge ht_bd)
  have hsub : Icc t a ⊆ Icc b a := Icc_subset_Icc_left ht_mem.1
  have hdsub : DifferentiableOn ℝ D (Ioo t a) := by
    intro u hu
    have hu' : u ∈ Ioo b a := ⟨ht_mem.1.trans_lt hu.1, hu.2⟩
    exact ((hdF u hu').sub (hdg u hu')).differentiableWithinAt
  obtain ⟨u, hu, hmean⟩ := exists_deriv_eq_slope D hta (hcD.mono hsub) hdsub
  have hu' : u ∈ Ioo b a := ⟨ht_mem.1.trans_lt hu.1, hu.2⟩
  have hDu : D b < D u := by
    by_contra! hle
    exact hu.1.not_ge (hmax ⟨⟨hu'.1.le, hu'.2.le⟩, hle⟩)
  have hFu : g u ≤ F u := by dsimp [D] at hDu; linarith
  have hn : deriv D u ≤ 0 := by
    change deriv (fun t => F t - g t) u ≤ 0
    rw [deriv_fun_sub (hdF u hu') (hdg u hu')]
    exact sub_nonpos.2 (hDeriv u hu' hFu)
  exact (div_pos (sub_pos.2 (ht_bd.trans_lt hbad)) (sub_pos.2 hta)).not_ge (hmean ▸ hn)

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
