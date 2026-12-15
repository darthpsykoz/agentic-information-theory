import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalCode
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The sum-capacity supremum and its countable measurable representation. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Set Filter MeasureTheory
open scoped Topology ENNReal

private def mimoZeroCode (K M N n : ℕ) : ConstantMimoCode K M N n where
  messages := fun _ => 1
  messages_pos := fun _ => zero_lt_one
  encode := fun _ _ _ _ => 0
  decode := fun _ _ => 0
  measurable_decode := fun _ => measurable_const

private theorem mimoRateAchievable_zero {K M N : ℕ} (H : ConstantMimoChannel K M N)
    {P : ℝ} (hP : 0 ≤ P) : mimoRateAchievable H P (fun _ => 0) := by
  intro ε hε
  exact Eventually.of_forall fun n => by
    let D := mimoZeroCode K M N n
    refine ⟨D,?_ ,?_ ,?_⟩
    · intro i w
      simp [D,mimoZeroCode,show 0 ≤ (n : ℝ)*P by positivity]
    · intro i
      simp [D,mimoZeroCode]
    · have hR (w : ∀ i, Fin (D.messages i)) : mimoErrorRegion D w = ∅ := by
        ext y
        simp only [mimoErrorRegion,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_exists,not_not]
        intro i
        change (0 : Fin 1) = w i
        exact Subsingleton.elim _ _
      have hE : D.averageError H = 0 := by
        unfold ConstantMimoCode.averageError
        simp only [hR,setIntegral_empty,Finset.sum_const_zero,zero_div]
      rw [hE]
      exact hε

private theorem rational_subrate {K : ℕ} {R : Fin K → ℝ} (hR : ∀ i, 0 ≤ R i)
    {c : ℝ} (hc : c < ∑ i, R i) :
    ∃ q : Fin K → ℚ, (∀ i, 0 ≤ (q i : ℝ)) ∧ (∀ i, (q i : ℝ) ≤ R i) ∧ c < ∑ i, (q i : ℝ) := by
  let δ := ((∑ i, R i)-c)/(2*((K : ℝ)+1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hc) (by positivity)
  have h (i : Fin K) : ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R i ∧ R i-δ < r := by
    rcases (hR i).eq_or_lt with he | hp
    · refine ⟨0,by norm_num,by simp only [Rat.cast_zero,← he,le_rfl],?_⟩
      rw [← he,Rat.cast_zero,zero_sub]
      exact neg_neg_of_pos hδ
    have hmin : max (0 : ℝ) (R i-δ) < R i := max_lt hp (sub_lt_self _ hδ)
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hmin
    exact ⟨r,((le_max_left _ _).trans_lt hr).le,hr'.le,(le_max_right _ _).trans_lt hr⟩
  choose q hq₀ hq hq' using h
  refine ⟨q,hq₀,hq,?_⟩
  have hh : ∑ i, (R i-δ) ≤ ∑ i, (q i : ℝ) := Finset.sum_le_sum (fun i _ => (hq' i).le)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hEq : 2*((K : ℝ)+1)*δ = (∑ i, R i)-c := by
    dsimp [δ]
    field_simp
  have hK : (0 : ℝ) ≤ K := by positivity
  nlinarith only [hh,hEq,hδ,hK]

/-- The actual supremum over nonnegative rate tuples. Extended nonnegative
reals also expose any failure of an a priori finiteness bound. -/
noncomputable def mimoExtendedSumCapacity {K M N : ℕ} (H : ConstantMimoChannel K M N) (P : ℝ) : ℝ≥0∞ := by
  classical
  exact ⨆ R : Fin K → ℝ,
    if (∀ i, 0 ≤ R i) ∧ mimoRateAchievable H P R then ENNReal.ofReal (∑ i, R i) else 0

private noncomputable def mimoRationalCapacity {K M N : ℕ} (H : ConstantMimoChannel K M N) (P : ℝ) : ℝ≥0∞ := by
  classical
  exact ⨆ q : Fin K → ℚ,
    if (∀ i, 0 ≤ (q i : ℝ)) ∧ mimoRateAchievable H P (fun i => (q i : ℝ)) then
      ENNReal.ofReal (∑ i, (q i : ℝ)) else 0

theorem mimoExtendedSumCapacity_eq_rational {K M N : ℕ}
    (H : ConstantMimoChannel K M N) (P : ℝ) :
    mimoExtendedSumCapacity H P = mimoRationalCapacity H P := by
  classical
  apply le_antisymm
  · unfold mimoExtendedSumCapacity
    apply iSup_le
    intro R
    split_ifs with hR
    · by_cases ht : mimoRationalCapacity H P = ∞
      · rw [ht]
        exact le_top
      · apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
        by_contra! h
        obtain ⟨q,hq₀,hq,hqsum⟩ := rational_subrate hR.1 h
        have ha := mimoRateAchievable_mono_rate hR.2 hq
        have hle : ENNReal.ofReal (∑ i, (q i : ℝ)) ≤ mimoRationalCapacity H P := by
          have hh : (∀ i, 0 ≤ (q i : ℝ)) ∧ mimoRateAchievable H P (fun i => (q i : ℝ)) := ⟨hq₀,ha⟩
          unfold mimoRationalCapacity
          have hh' := le_iSup (fun r : Fin K → ℚ => if (∀ i, 0 ≤ (r i : ℝ)) ∧
            mimoRateAchievable H P (fun i => (r i : ℝ)) then ENNReal.ofReal (∑ i, (r i : ℝ)) else 0) q
          simpa only [ite_eq_left hh] using hh'
        exact (not_le_of_gt hqsum) ((ENNReal.ofReal_le_iff_le_toReal ht).mp hle)
    · exact zero_le
  · unfold mimoRationalCapacity
    apply iSup_le
    intro q
    split_ifs with hq
    · let R := fun i => (q i : ℝ)
      have hle := le_iSup (fun R : Fin K → ℝ => if (∀ i, 0 ≤ R i) ∧ mimoRateAchievable H P R then
        ENNReal.ofReal (∑ i, R i) else 0) R
      have hq' : (∀ i, 0 ≤ R i) ∧ mimoRateAchievable H P R := hq
      simpa only [mimoExtendedSumCapacity,R,ite_eq_left hq] using hle
    · exact zero_le

theorem mimoExtendedSumCapacity_measurable {K M N : ℕ} (P : ℝ) :
    Measurable (fun H : ConstantMimoChannel K M N => mimoExtendedSumCapacity H P) := by
  classical
  simp only [mimoExtendedSumCapacity_eq_rational]
  unfold mimoRationalCapacity
  apply Measurable.iSup
  intro q
  have h : MeasurableSet {H : ConstantMimoChannel K M N |
      (∀ i, 0 ≤ (q i : ℝ)) ∧ mimoRateAchievable H P (fun i => (q i : ℝ))} :=
    (MeasurableSet.const _).inter (mimoRateAchievable_measurableSet P _)
  exact Measurable.ite h measurable_const measurable_const

theorem mimoExtendedSumCapacity_mono_power {K M N : ℕ} (H : ConstantMimoChannel K M N) :
    Monotone (mimoExtendedSumCapacity H) := by
  classical
  intro P Q hPQ
  unfold mimoExtendedSumCapacity
  apply iSup_mono
  intro R
  split_ifs with hP hQ hQ
  · rfl
  · exfalso
    apply hQ
    refine ⟨hP.1,fun ε hε => ?_⟩
    filter_upwards [hP.2 ε hε] with n hn
    obtain ⟨code,hA,hB,hE⟩ := hn
    exact ⟨code,fun i w => (hA i w).trans (mul_le_mul_of_nonneg_left hPQ (by positivity)),hB,hE⟩
  · exact zero_le
  · rfl

/-- The real supremum in the manuscript. -/
noncomputable def mimoSumCapacity {K M N : ℕ} (H : ConstantMimoChannel K M N) (P : ℝ) : ℝ :=
  sSup {c | ∃ R : Fin K → ℝ, (∀ i, 0 ≤ R i) ∧ mimoRateAchievable H P R ∧ c = ∑ i, R i}

/-- The real and extended formulations have the same capacity under
Lean's real supremum convention. -/
theorem mimoSumCapacity_eq_toReal {K M N : ℕ} (H : ConstantMimoChannel K M N) {P : ℝ}
    (hP : 0 ≤ P) : mimoSumCapacity H P = (mimoExtendedSumCapacity H P).toReal := by
  classical
  let S : Set ℝ := {c | ∃ R : Fin K → ℝ, (∀ i, 0 ≤ R i) ∧ mimoRateAchievable H P R ∧ c = ∑ i, R i}
  have hzero : 0 ∈ S := ⟨fun _ => 0,fun _ => le_rfl,mimoRateAchievable_zero H hP,by simp⟩
  have hn : S.Nonempty := ⟨0,hzero⟩
  have hLe (c : ℝ) (hc : c ∈ S) : ENNReal.ofReal c ≤ mimoExtendedSumCapacity H P := by
    obtain ⟨R,hR,hA,rfl⟩ := hc
    have he := le_iSup (fun R : Fin K → ℝ => if (∀ i, 0 ≤ R i) ∧ mimoRateAchievable H P R then
      ENNReal.ofReal (∑ i, R i) else 0) R
    have hh : (∀ i, 0 ≤ R i) ∧ mimoRateAchievable H P R := ⟨hR,hA⟩
    simpa only [mimoExtendedSumCapacity,ite_eq_left hh] using he
  by_cases hBd : BddAbove S
  · have h₀ : 0 ≤ sSup S := le_csSup hBd hzero
    have hupper : mimoExtendedSumCapacity H P ≤ ENNReal.ofReal (sSup S) := by
      unfold mimoExtendedSumCapacity
      apply iSup_le
      intro R
      split_ifs with hR
      · exact ENNReal.ofReal_le_ofReal (le_csSup hBd ⟨R,hR.1,hR.2,rfl⟩)
      · exact zero_le
    have ht : mimoExtendedSumCapacity H P ≠ ∞ :=
      (hupper.trans_lt ENNReal.ofReal_lt_top).ne
    have hlower : sSup S ≤ (mimoExtendedSumCapacity H P).toReal :=
      csSup_le hn (fun c hc => (ENNReal.ofReal_le_iff_le_toReal ht).mp (hLe c hc))
    exact le_antisymm hlower ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper).trans_eq
      (ENNReal.toReal_ofReal h₀))
  · have ht : mimoExtendedSumCapacity H P = ∞ := by
      by_contra! h
      exact hBd ⟨_,fun c hc => (ENNReal.ofReal_le_iff_le_toReal h).mp (hLe c hc)⟩
    change sSup S = _
    rw [Real.sSup_of_not_bddAbove hBd,ht,ENNReal.toReal_top]

theorem mimoSumCapacity_measurable {K M N : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    Measurable (fun H : ConstantMimoChannel K M N => mimoSumCapacity H P) := by
  simp only [mimoSumCapacity_eq_toReal _ hP]
  exact (mimoExtendedSumCapacity_measurable P).ennreal_toReal

open Lean in
run_cmd do
  for decl in #[``mimoExtendedSumCapacity_eq_rational, ``mimoExtendedSumCapacity_measurable,
      ``mimoExtendedSumCapacity_mono_power, ``mimoSumCapacity_eq_toReal, ``mimoSumCapacity_measurable] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
