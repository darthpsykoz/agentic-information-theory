import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceCDF

open InfoTheory InfoTheory.Bridge Finset
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section
variable {Z : Type*} [Fintype Z]

def scoreTest (W : DMC Bool Z) (n w : ℕ) (t : ℝ) (y : Fin n → Z) : ℝ :=
  if t < ∑ i, Real.log (1 + referenceScore (dmcRow W false)
    (fun _ : Unit => dmcRow W true) n (fun _ => w) (y i)) then 1 else 0

theorem scoreTest_symm (W : DMC Bool Z) (n w : ℕ) (t : ℝ) :
    ∀ σ : Equiv.Perm (Fin n), ∀ y, scoreTest W n w t (y ∘ σ) = scoreTest W n w t y := by
  intro σ y
  unfold scoreTest
  have h := Equiv.sum_comp σ (fun j => Real.log (1 + referenceScore (dmcRow W false)
    (fun _ : Unit => dmcRow W true) n (fun _ => w) (y j)))
  simp only [Function.comp_apply] at *
  rw [h]

theorem scoreTest_mono (W : DMC Bool Z) (n w : ℕ) (t : ℝ)
    (hs : ∀ z, |referenceScore (dmcRow W false) (fun _ : Unit => dmcRow W true)
      n (fun _ => w) z| ≤ 1/2) :
    ∀ (i : Fin n) (z : Fin n → Z) (a b : Z),
      W.trans true a / W.trans false a ≤ W.trans true b / W.trans false b →
      scoreTest W n w t (Function.update z i a) ≤ scoreTest W n w t (Function.update z i b) := by
  classical
  intro i z a b hab
  let r := referenceScore (dmcRow W false) (fun _ : Unit => dmcRow W true) n (fun _ => w)
  have hr : r a ≤ r b := by
    dsimp [r, referenceScore, dmcRow]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    simp only [Fintype.sum_unique]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hab 1) (Nat.cast_nonneg w)
  have ha : 0 < 1 + r a := by have h := (abs_le.mp (hs a)).1; linarith
  have hl : Real.log (1 + r a) ≤ Real.log (1 + r b) := Real.log_le_log ha (by linarith)
  have hsum : (∑ j, Real.log (1 + r (Function.update z i a j))) ≤
      ∑ j, Real.log (1 + r (Function.update z i b j)) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases h : j = i
    · subst j; simpa using hl
    · simp [Function.update, h]
  unfold scoreTest
  change (if t < ∑ j, Real.log (1 + r (Function.update z i a j)) then (1 : ℝ) else 0) ≤
    (if t < ∑ j, Real.log (1 + r (Function.update z i b j)) then 1 else 0)
  split_ifs with h₁ h₂ <;> try norm_num
  exact False.elim (h₂ (h₁.trans_le hsum))

theorem scoreTest_power (W : DMC Bool Z) (n w : ℕ) (t : ℝ) (P : ProbDist (Fin n → Z)) :
    (∑ y, P.pmf y * scoreTest W n w t y) =
      1 - scoreCDF P (fun y => ∑ i, Real.log (1 + referenceScore (dmcRow W false)
        (fun _ : Unit => dmcRow W true) n (fun _ => w) (y i))) t := by
  classical
  unfold scoreTest scoreCDF
  have he : (∑ y, P.pmf y * (if t < ∑ i, Real.log (1 + referenceScore (dmcRow W false)
        (fun _ : Unit => dmcRow W true) n (fun _ => w) (y i)) then 1 else 0)) +
      (∑ y, if (∑ i, Real.log (1 + referenceScore (dmcRow W false)
        (fun _ : Unit => dmcRow W true) n (fun _ => w) (y i))) ≤ t then P.pmf y else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ y, P.pmf y := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : t < ∑ i, Real.log (1 + referenceScore (dmcRow W false)
            (fun _ : Unit => dmcRow W true) n (fun _ => w) (y i))
        · simp [h, not_le_of_gt h]
        · simp [h, le_of_not_gt h]
      _ = 1 := P.sum_one
  linarith

end
run_cmd do
  for result in #[``scoreTest_symm, ``scoreTest_mono, ``scoreTest_power] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
