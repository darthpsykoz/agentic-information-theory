import InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! A uniform intrinsic-information lower bound for the three-bit source with
posterior parameters `-1/2, 1` and weights `2/3, 1/3`. -/

open InfoTheory InfoTheory.Bridge
open InfoTheory.Solutions.IntrinsicVsSecretKeyGap (ivskCI ivsk_condIndep_pmf)
open scoped BigOperators

namespace InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion

/-- The entries of the two joint slices in units of `1/900`, in sign order
`+, -` for both honest variables. -/
private def sliceEntry (x y z : Fin 2) : ℝ :=
  if z = 0 then
    if x ≠ y then 144 else if x = 0 then 106 else 206
  else
    if x ≠ y then 72 else if x = 0 then 128 else 28

/-- The full-support binary-binary-binary source from the rank-two attempt. -/
noncomputable def binaryEveSource : ProbDist (Fin 2 × Fin 2 × Fin 2) where
  pmf s := sliceEntry s.1 s.2.1 s.2.2 / 900
  nonneg := by
    rintro ⟨x, y, z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [sliceEntry]
  sum_one := by
    norm_num [sliceEntry, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem binaryEveSource_full_support (s : Fin 2 × Fin 2 × Fin 2) :
    0 < binaryEveSource.pmf s := by
  obtain ⟨x, y, z⟩ := s
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [binaryEveSource, sliceEntry]

/-- The entrywise distance to the conditional product in a positive-mass
binary slice is four times its absolute determinant divided by its mass. -/
private theorem binary_slice_l1 (a b c d m : ℝ)
    (hm : 0 < m) (hmass : a + b + (c + d) = m) :
    |a - ivskCI m (a + b) (a + c)| + |b - ivskCI m (a + b) (b + d)| +
        (|c - ivskCI m (c + d) (a + c)| + |d - ivskCI m (c + d) (b + d)|) =
      4 * |a * d - b * c| / m := by
  simp only [ivskCI, hm.ne', ite_false]
  have ha : a - (a + b) * (a + c) / m = (a * d - b * c) / m := by
    field_simp [hm.ne']
    linear_combination -a * hmass
  have hb : b - (a + b) * (b + d) / m = -((a * d - b * c) / m) := by
    field_simp [hm.ne']
    linear_combination -b * hmass
  have hc : c - (c + d) * (a + c) / m = -((a * d - b * c) / m) := by
    field_simp [hm.ne']
    linear_combination -c * hmass
  have hd : d - (c + d) * (b + d) / m = (a * d - b * c) / m := by
    field_simp [hm.ne']
    linear_combination -d * hmass
  simp only [ha, hb, hc, hd, abs_neg, abs_div, abs_of_pos hm]
  ring

/-- The right side is the entrywise distance for a degraded slice. The
signed lower bound can be summed because the first moments cancel. -/
private theorem binaryEve_slice (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let a := (106 * u + 128 * v) / 900
    let b := (144 * u + 72 * v) / 900
    let d := (206 * u + 28 * v) / 900
    let m := a + b + (b + d)
    ((3 / 5 : ℝ) * ((2 * u + v) / 3) - (v - u) / 3) / 90 ≤
      |a - ivskCI m (a + b) (a + b)| + |b - ivskCI m (a + b) (b + d)| +
        (|b - ivskCI m (b + d) (a + b)| + |d - ivskCI m (b + d) (b + d)|) := by
  dsimp only
  set a := (106 * u + 128 * v) / 900
  set b := (144 * u + 72 * v) / 900
  set d := (206 * u + 28 * v) / 900
  set m := (2 * u + v) / 3
  set t := (v - u) / 3
  have hmass : a + b + (b + d) = m := by dsimp [a, b, d, m]; ring
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  rcases hm0.eq_or_lt with hm | hm
  · have hu0 : u = 0 := by dsimp [m] at hm; linarith
    have hv0 : v = 0 := by dsimp [m] at hm; linarith
    have ht0 : t = 0 := by simp [t, hu0, hv0]
    rw [← hm, ht0]
    simp only [mul_zero, sub_zero, zero_div]
    positivity
  rw [hmass, binary_slice_l1 a b b d m hm hmass]
  have hdet : a * d - b * b = ((3 / 5 * m - t) * (3 / 5 * m + t)) / 36 := by
    dsimp [a, b, d, m, t]
    ring
  have hfactor : m / 10 ≤ 3 / 5 * m + t := by dsimp [m, t]; linarith
  by_cases h : 0 ≤ 3 / 5 * m - t
  · rw [hdet, abs_of_nonneg (div_nonneg (mul_nonneg h (by linarith)) (by norm_num)),
      le_div_iff₀ hm]
    nlinarith only [mul_le_mul_of_nonneg_left hfactor h]
  · exact (by linarith : (3 / 5 * m - t) / 90 ≤ 0).trans (by positivity)

/-- The total variation from conditional independence after any stochastic
degradation of this binary Eve observation is at least `1/300`. -/
theorem binaryEve_tv_ge {J : Type*} [Fintype J] (W : DMC (Fin 2) J)
    (Q : ProbDist (Fin 2 × Fin 2 × J))
    (hQ : ∀ x y j, Q.pmf (x, y, j) = ∑ z, binaryEveSource.pmf (x, y, z) * W.trans z j) :
    1 / 300 ≤ tvDistance Q (condIndepDist Q) := by
  let lower (j : J) := ((3 / 5 : ℝ) * ((2 * W.trans 0 j + W.trans 1 j) / 3) -
    (W.trans 1 j - W.trans 0 j) / 3) / 90
  have hslice (j : J) : lower j ≤
      ∑ x : Fin 2, ∑ y : Fin 2, |Q.pmf (x, y, j) - (condIndepDist Q).pmf (x, y, j)| := by
    simp only [ivsk_condIndep_pmf, Fin.sum_univ_two]
    simp only [hQ, Fin.sum_univ_two, binaryEveSource]
    have h00 : (sliceEntry 0 0 0 / 900 * W.trans 0 j +
        sliceEntry 0 0 1 / 900 * W.trans 1 j) =
        (106 * W.trans 0 j + 128 * W.trans 1 j) / 900 := by
      norm_num [sliceEntry]
      ring
    have h01 : (sliceEntry 0 1 0 / 900 * W.trans 0 j +
        sliceEntry 0 1 1 / 900 * W.trans 1 j) =
        (144 * W.trans 0 j + 72 * W.trans 1 j) / 900 := by
      norm_num [sliceEntry]
      ring
    have h10 : (sliceEntry 1 0 0 / 900 * W.trans 0 j +
        sliceEntry 1 0 1 / 900 * W.trans 1 j) =
        (144 * W.trans 0 j + 72 * W.trans 1 j) / 900 := by
      norm_num [sliceEntry]
      ring
    have h11 : (sliceEntry 1 1 0 / 900 * W.trans 0 j +
        sliceEntry 1 1 1 / 900 * W.trans 1 j) =
        (206 * W.trans 0 j + 28 * W.trans 1 j) / 900 := by
      norm_num [sliceEntry]
      ring
    rw [h00, h01, h10, h11]
    exact binaryEve_slice _ _ (W.nonneg _ _) (W.nonneg _ _)
  have hsum : ∑ j, lower j = 1 / 150 := by
    dsimp [lower]
    simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, W.sum_one]
    norm_num
  have htotal := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hslice j)
  rw [hsum] at htotal
  unfold tvDistance
  simp only [Fintype.sum_prod_type]
  have reorder (f : Fin 2 → Fin 2 → J → ℝ) :
      (∑ x, ∑ y, ∑ j, f x y j) = ∑ j, ∑ x, ∑ y, f x y j := by
    calc
      _ = ∑ x, ∑ j, ∑ y, f x y j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [reorder]
  linarith

private theorem binaryEve_cmi_ge {J : Type*} [Fintype J] (W : DMC (Fin 2) J)
    (Q : ProbDist (Fin 2 × Fin 2 × J))
    (hQ : ∀ x y j, Q.pmf (x, y, j) = ∑ z, binaryEveSource.pmf (x, y, z) * W.trans z j) :
    1 / (45000 * Real.log 2) ≤ condMutualInfo Q := by
  rw [condMutualInfo_eq_klDivergence]
  have htv := binaryEve_tv_ge W Q hQ
  have hp := pinsker_inequality Q _ (absCont_condIndepDist Q)
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 300) htv 2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hp, hsq]

/-- The three-bit example has strictly positive intrinsic information, with
the advertised bound in bits and no restriction on degraded alphabet size. -/
theorem binaryEve_intrinsicInfo_ge :
    1 / (45000 * Real.log 2) ≤ intrinsicInfo binaryEveSource := by
  unfold intrinsicInfo
  apply le_csInf
  · let constant : DMC (Fin 2) (Fin 1) :=
      ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
    exact ⟨_, 1, constant, rfl⟩
  · rintro r ⟨k, W, hr⟩
    dsimp only at hr
    rw [hr]
    exact binaryEve_cmi_ge W _ (fun _ _ _ => rfl)

end InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion

open Lean Elab Command

run_cmd do
  for decl in [
      ``InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion.binaryEveSource,
      ``InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion.binaryEveSource_full_support,
      ``InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion.binaryEve_tv_ge,
      ``InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion.binaryEve_intrinsicInfo_ge] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
