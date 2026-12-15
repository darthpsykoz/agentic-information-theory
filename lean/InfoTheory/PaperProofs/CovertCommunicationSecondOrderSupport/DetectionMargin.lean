import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceCDF

/-! Threshold calibration for a deterministic binary converse test. -/

open InfoTheory InfoTheory.Bridge Real
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

/-- A fixed multiple of the inverse square root of the blocklength
pays for the two approximation errors and the reliability shortfall. -/
theorem detection_margin {α δ s K L : ℝ}
    (ha : 0 < α) (ha' : α < 1) (hs : 0 < s)
    (he : stdNormalCDF (gaussQinv α - s) = 1 - α - δ)
    (hk : 0 < K) (hl : 0 < L) :
    ∃ A > 0, ∃ B > A, ∀ d : ℝ, 0 < d → B ≤ d →
      ∀ r : ℝ, s + B/d ≤ r → r ≤ s + 1 →
      let u := gaussQinv α + A/d
      |u| ≤ |gaussQinv α| + 1 ∧
      1 - α + K/d ≤ stdNormalCDF u ∧
      stdNormalCDF (u-r) + L/d < 1 - α - δ := by
  let t := gaussQinv α
  let C := |t| + s + 1
  let p := gaussianPdf1D 1 C
  have hp : 0 < p := gaussianPdf1D_pos (by norm_num) _
  let A := K/p
  let B := A + (L+1)/p
  have hA : 0 < A := by unfold A; positivity
  have hB : A < B := lt_add_of_pos_right _ (by positivity)
  refine ⟨A,hA,B,hB,?_⟩
  intro d hd hbd r hr hr' u
  have h1 : A/d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have h2 : 0 < A/d := by positivity
  have h3 : B/d ≤ r-s := by linarith
  change stdNormalCDF (t-s) = _ at he
  change |t + A/d| ≤ |t|+1 ∧ _ ∧ _
  have hab := le_abs_self t
  have hba := neg_abs_le t
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_,?_⟩
  · have h := (normalCDF_increment_bounds (a := t) (b := t+A/d) (K := C)
      (by linarith) (by unfold C; linarith) (by unfold C; linarith)).1
    have hid : p * (t+A/d-t) = K/d := by unfold A; field_simp; ring
    rw [show gaussianPdf1D 1 C = p from rfl, hid, show t = gaussQinv α from rfl,
      gaussQinv_cdf ha ha'] at h
    exact le_sub_iff_add_le'.mp h
  · have h4 : A/d < B/d := div_lt_div_of_pos_right hB hd
    have h := (normalCDF_increment_bounds (a := t+A/d-r) (b := t-s) (K := C)
      (by linarith) (by unfold C; linarith) (by unfold C; linarith)).1
    have hid : p * (B/d-A/d) = (L+1)/d := by unfold B; field_simp; ring
    have hi : L/d < p * (t-s-(t+A/d-r)) := by
      calc
        _ < (L+1)/d := div_lt_div_of_pos_right (by linarith) hd
        _ = _ := hid.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hp.le
    change p * (t-s-(t+A/d-r)) ≤ stdNormalCDF (t-s) - stdNormalCDF (u-r) at h
    rw [he] at h
    exact lt_sub_iff_add_lt'.mp (hi.trans_le h)


run_cmd do
  for result in #[``detection_margin] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
