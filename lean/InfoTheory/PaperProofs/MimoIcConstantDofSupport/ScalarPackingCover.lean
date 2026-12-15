import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScalarMassSet

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory Set
open scoped ENNReal

/-- Uniform positive ball mass forces a finite maximal separated family,
whose open balls of twice the radius cover the original set. -/
theorem scalar_mass_finite_cover (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Set ℝ) (r : ℝ) (hr : 0 < r) (m : ℝ≥0∞) (hm0 : 0 < m)
    (hm : ∀ x ∈ A, m ≤ μ (Metric.ball x r)) :
    ∃ C : Finset ℝ, (∀ x ∈ C, x ∈ A) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → r + r ≤ dist x y) ∧
      (C.card : ℝ≥0∞) * m ≤ 1 ∧
      ∀ x ∈ A, ∃ y ∈ C, dist x y < r + r := by
  classical
  by_cases hA : A.Nonempty
  swap
  · refine ⟨∅, by simp, by simp, by simp, ?_⟩
    exact fun x hx => False.elim (hA ⟨x,hx⟩)
  obtain ⟨a,ha⟩ := hA
  have hm1 : m ≤ 1 := (hm a ha).trans prob_le_one
  have hmfin : m ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm1
  have hmr : 0 < m.toReal := ENNReal.toReal_pos hm0.ne' hmfin
  let P : Finset ℝ → Prop := fun C =>
    (∀ x ∈ C, x ∈ A) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → r + r ≤ dist x y)
  let S : Set ℕ := {k | ∃ C : Finset ℝ, P C ∧ C.card = k}
  have hSne : S.Nonempty := ⟨0,⟨∅,by simp [P],rfl⟩⟩
  obtain ⟨B,hB⟩ := exists_nat_gt (1 / m.toReal)
  have hbound : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro k ⟨C,hC,rfl⟩
    have hp := scalar_disjoint_ball_packing μ C r m (fun x hx => hm x (hC.1 x hx)) hC.2
    have hp' := ENNReal.toReal_mono ENNReal.one_ne_top hp
    have hp'' : (C.card : ℝ) * m.toReal ≤ 1 := by simpa [ENNReal.toReal_mul] using hp'
    have hc : (C.card : ℝ) ≤ 1 / m.toReal := (le_div_iff₀ hmr).mpr hp''
    exact_mod_cast (hc.trans hB.le)
  obtain ⟨C,hC,hcard⟩ := Nat.sSup_mem hSne hbound
  refine ⟨C,hC.1,hC.2,scalar_disjoint_ball_packing μ C r m (fun x hx => hm x (hC.1 x hx)) hC.2,?_⟩
  intro x hx
  by_contra! hnot
  have hxnot : x ∉ C := by
    intro hxC
    have hh := hnot x hxC
    simp only [dist_self] at hh
    linarith
  have hin : P (insert x C) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hC.1 y hy
    · intro y hy z hz hyz
      by_cases hyx : y = x
      · subst y
        have hzC : z ∈ C := (Finset.mem_insert.mp hz).resolve_left (Ne.symm hyz)
        exact hnot z hzC
      · have hyC : y ∈ C := (Finset.mem_insert.mp hy).resolve_left hyx
        by_cases hzx : z = x
        · subst z
          simpa [dist_comm] using hnot y hyC
        · have hzC : z ∈ C := (Finset.mem_insert.mp hz).resolve_left hzx
          exact hC.2 y hyC z hzC hyz

  have hi : (insert x C).card ∈ S := ⟨insert x C,hin,rfl⟩
  have hmax := le_csSup hbound hi
  rw [Finset.card_insert_of_notMem hxnot, hcard] at hmax
  omega

/-- A bounded s-dimensional cost for the doubled-radius covering. -/
theorem scalar_mass_finite_cover_cost (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Set ℝ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hm : ∀ x ∈ A, ENNReal.ofReal (r ^ s) ≤ μ (Metric.ball x r)) :
    ∃ C : Finset ℝ, (∀ x ∈ A, ∃ y ∈ C, dist x y < r + r) ∧
      (C.card : ℝ≥0∞) * ENNReal.ofReal ((4 * r) ^ s) ≤ ENNReal.ofReal (4 ^ s) := by
  have hm0 : 0 < ENNReal.ofReal (r ^ s) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)
  obtain ⟨C,_,_,hcount,hcover⟩ := scalar_mass_finite_cover μ A r hr _ hm0 hm
  refine ⟨C,hcover,?_⟩
  have heq : ENNReal.ofReal ((4 * r) ^ s) = ENNReal.ofReal (4 ^ s) * ENNReal.ofReal (r ^ s) := by
    rw [Real.mul_rpow (by norm_num) hr.le, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  rw [heq, mul_left_comm]
  calc
    _ ≤ ENNReal.ofReal (4 ^ s) * 1 := by gcongr
    _ = _ := mul_one _

open Lean in
run_cmd do
  for decl in #[``scalar_mass_finite_cover, ``scalar_mass_finite_cover_cost] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
