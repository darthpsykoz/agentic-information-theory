import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.JointProductTransfer
import InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc

/-! The exact punctured Reed–Muller joint law and the removed channel coordinate. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open scoped BigOperators
open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (one_mem_rm_zero reedMullerCode_mono)

private abbrev Point (m : ℕ) := Fin m → ZMod 2

/-- The evaluation coordinates other than the origin. -/
abbrev NonOrigin (m : ℕ) := {x : Point m // x ≠ 0}

noncomputable instance (m : ℕ) : Fintype (NonOrigin m) := Fintype.ofFinite _

/-- The outputs available to the extrinsic decoder. -/
abbrev PuncturedOutput (m k : ℕ) := NonOrigin m → Fin k

/-- Restriction of a full output to the non-origin coordinates. -/
def punctureOutput {m k : ℕ} (y : Point m → Fin k) : PuncturedOutput m k := fun x => y x.val

private noncomputable def insertOrigin {m k : ℕ} (z : PuncturedOutput m k) (v : Fin k) (i : Point m) : Fin k := by
  classical
  exact if hi : i = 0 then v else z ⟨i, hi⟩

@[simp] private theorem insertOrigin_zero {m k : ℕ} (z : PuncturedOutput m k) (v : Fin k) :
    insertOrigin z v 0 = v := by simp [insertOrigin]

@[simp] private theorem puncture_insertOrigin {m k : ℕ} (z : PuncturedOutput m k) (v : Fin k) :
    punctureOutput (insertOrigin z v) = z := by
  funext i
  simp [punctureOutput, insertOrigin, i.property]

/-- Split an observed word into its punctured word and the origin output. -/
noncomputable def splitOriginOutput (m k : ℕ) : (Point m → Fin k) ≃ PuncturedOutput m k × Fin k where
  toFun y := (punctureOutput y, y 0)
  invFun z := insertOrigin z.1 z.2
  left_inv y := by
    classical
    funext i
    by_cases hi : i = 0 <;> simp [punctureOutput, insertOrigin, hi]
  right_inv z := by simp

/-- The mass of a codeword and its punctured output. -/
noncomputable def puncturedAtom {m r k : ℕ} (W : DMC Bool (Fin k))
    (c : reedMullerCode m r) (z : PuncturedOutput m k) : ℝ :=
  (1 / (Nat.card (reedMullerCode m r) : ℝ)) * ∏ i, W.trans (decide (c.val i.val = 1)) (z i)

/-- A punctured atom is nonnegative, including for channels with null transitions. -/
theorem puncturedAtom_nonneg {m r k : ℕ} (W : DMC Bool (Fin k))
    (c : reedMullerCode m r) (z : PuncturedOutput m k) : 0 ≤ puncturedAtom W c z :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ => W.nonneg _ _)

/-- The full joint atom splits into the punctured law and the origin channel factor. -/
theorem jointAtom_eq_puncturedAtom_mul {m r k : ℕ} (W : DMC Bool (Fin k)) (a : JointState m r k) :
    jointAtom W a = puncturedAtom W a.1 (punctureOutput a.2) * W.trans (decide (a.1.val 0 = 1)) (a.2 0) := by
  classical
  let q (i : Point m) := W.trans (decide (a.1.val i = 1)) (a.2 i)
  have hh : (∏ i ∈ univ.erase 0, q i) = ∏ i : NonOrigin m, q i.val :=
    prod_subtype _ (fun i => by simp) q
  unfold jointAtom puncturedAtom
  change _ * (∏ i, q i) = _ * _
  rw [← prod_erase_mul _ q (mem_univ (0 : Point m)), hh, mul_assoc]
  rfl

/-- Summing the punctured channel outputs leaves the uniform codeword mass. -/
theorem sum_puncturedAtom {m r k : ℕ} (W : DMC Bool (Fin k)) (c : reedMullerCode m r) :
    (∑ z, puncturedAtom W c z) = 1 / (Nat.card (reedMullerCode m r) : ℝ) := by
  unfold puncturedAtom
  rw [← mul_sum, ← Fintype.prod_sum]
  simp only [W.sum_one, prod_const_one, mul_one]

/-- Integrating an observable that omits the origin output uses exactly the punctured law. -/
theorem jointAtom_expectation_eq_punctured {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : reedMullerCode m r → PuncturedOutput m k → ℝ) :
    (by classical exact ∑ a : JointState m r k, jointAtom W a * f a.1 (punctureOutput a.2)) =
      (by classical exact ∑ c : reedMullerCode m r, ∑ z, puncturedAtom W c z * f c z) := by
  classical
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [← (splitOriginOutput m k).symm.sum_comp (fun y => jointAtom W (c,y) * f c (punctureOutput y)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  calc
    _ = ∑ v : Fin k, (puncturedAtom W c z * f c z) * W.trans (decide (c.val 0 = 1)) v := by
      apply sum_congr rfl
      intro v _
      rw [jointAtom_eq_puncturedAtom_mul]
      change puncturedAtom W c (punctureOutput (insertOrigin z v)) *
        W.trans (decide (c.val 0 = 1)) (insertOrigin z v 0) * f c (punctureOutput (insertOrigin z v)) = _
      rw [puncture_insertOrigin, insertOrigin_zero, mul_right_comm]
    _ = _ := by rw [← mul_sum, W.sum_one, mul_one]

/-- The joint integral over a fiber of the origin word and observation.
The factor for the removed coordinate is constant on this fiber. -/
theorem jointOrigin_fiber_expectation {m r k : ℕ} (W : DMC Bool (Fin k)) (a : JointState m r k)
    (f : PuncturedOutput m k → ℝ) :
    (by classical exact ∑ b : JointState m r k,
      if jointAgree ({0} : Set (Point m)) a b then jointAtom W b * f (punctureOutput b.2) else 0) =
      (by classical exact W.trans (decide (a.1.val 0 = 1)) (a.2 0) *
        ∑ c : reedMullerCode m r, if c.val 0 = a.1.val 0 then ∑ z, puncturedAtom W c z * f z else 0) := by
  classical
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro c _
  have he (y : Point m → Fin k) : jointAgree ({0} : Set (Point m)) a (c,y) ↔
      c.val 0 = a.1.val 0 ∧ y 0 = a.2 0 := by
    simp only [jointAgree, Set.mem_singleton_iff, forall_eq]
    exact and_congr eq_comm eq_comm
  by_cases hc : c.val 0 = a.1.val 0
  · rw [ite_eq_left hc, mul_sum, ← (splitOriginOutput m k).symm.sum_comp
      (fun y => if jointAgree ({0} : Set (Point m)) a (c,y) then jointAtom W (c,y) * f (punctureOutput y) else 0),
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro z _
    simp_rw [he, hc, true_and]
    change (∑ v : Fin k, if insertOrigin z v 0 = a.2 0 then
        jointAtom W (c, insertOrigin z v) * f (punctureOutput (insertOrigin z v)) else 0) = _
    rw [sum_congr rfl (fun v _ => if_congr (by rw [insertOrigin_zero]) rfl rfl),
      sum_ite_eq', ite_eq_left (mem_univ _), jointAtom_eq_puncturedAtom_mul]
    simp only [puncture_insertOrigin, insertOrigin_zero, hc]
    ring
  · rw [ite_eq_right hc, mul_zero]
    exact sum_eq_zero fun y _ => ite_eq_right fun h => hc (he y |>.mp h).1

private def complementCodeword (m r : ℕ) : reedMullerCode m r ≃ reedMullerCode m r :=
  Equiv.addRight ⟨fun _ => 1, reedMullerCode_mono m (Nat.zero_le r) (one_mem_rm_zero m)⟩

/-- Under the uniform binary Reed–Muller codeword, either prescribed bit at any site has mass one half. -/
theorem uniform_codeword_bit_at {m r : ℕ} [Fintype (reedMullerCode m r)] (x : Point m) (b : ZMod 2) :
    (by classical exact ∑ c : reedMullerCode m r, if c.val x = b then
      1 / (Nat.card (reedMullerCode m r) : ℝ) else 0) = (1 / 2 : ℝ) := by
  classical
  let ω : ℝ := 1 / (Nat.card (reedMullerCode m r) : ℝ)
  let A (c : reedMullerCode m r) := if c.val x = b then ω else 0
  let B (c : reedMullerCode m r) := if c.val x = b then 0 else ω
  have hab (a b : ZMod 2) : a + 1 = b ↔ a ≠ b := by decide +revert
  have h : (∑ c, A c) = ∑ c, B c := by
    rw [← (complementCodeword m r).sum_comp A]
    apply sum_congr rfl
    intro c _
    change (if c.val x + 1 = b then ω else 0) = if c.val x = b then 0 else ω
    rw [if_congr (hab _ _) rfl rfl, ite_not]
  have hω : (∑ _ : reedMullerCode m r, ω) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact mul_one_div_cancel (by exact_mod_cast Nat.card_pos.ne')
  have hAll : (∑ c, A c) + (∑ c, B c) = 1 := by
    rw [← sum_add_distrib, ← hω]
    apply sum_congr rfl
    intro c _
    simp only [A, B]
    split <;> simp
  change (∑ c, A c) = _
  linarith

/-- Under the uniform binary Reed–Muller codeword, either prescribed origin bit has mass one half. -/
theorem uniform_origin_bit {m r : ℕ} (b : ZMod 2) :
    (by classical exact ∑ c : reedMullerCode m r, if c.val 0 = b then
      1 / (Nat.card (reedMullerCode m r) : ℝ) else 0) = (1 / 2 : ℝ) := by
  classical
  exact uniform_codeword_bit_at 0 b

run_cmd do
  for result in #[``jointAtom_eq_puncturedAtom_mul, ``sum_puncturedAtom,
      ``jointAtom_expectation_eq_punctured, ``jointOrigin_fiber_expectation,
      ``uniform_codeword_bit_at, ``uniform_origin_bit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
