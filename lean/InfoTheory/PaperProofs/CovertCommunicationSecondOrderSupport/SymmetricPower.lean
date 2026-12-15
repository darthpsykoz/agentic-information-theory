import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PermutationKey
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WordScores

/-! Symmetric tests have the same power under every word of a fixed weight. -/

open InfoTheory InfoTheory.Bridge Finset
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section
variable {n : ℕ} {Z : Type*} [Fintype Z]

theorem symmetric_word_power (W : DMC Bool Z) (T : (Fin n → Z) → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin n), ∀ y, T (y ∘ σ) = T y)
    (S : Finset (Fin n)) {w : ℕ} (hw : w ≤ n) (hs : S.card = w) :
    (∑ y, wordMass W S y * T y) =
      ∑ y, (binaryShell (dmcRow W false) (dmcRow W true) hw).pmf y * T y := by
  let X : Unit → ShellWord n w := fun _ => ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩⟩
  let C : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hC : C ≠ 0 := by dsimp [C]; exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm (Fin n))
  have hp (σ : Equiv.Perm (Fin n)) :
      (∑ y, (W.power n).trans (permutationKeyEncoder X (σ, ())) y * T y) =
        ∑ y, wordMass W S y * T y := by
    refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl Z)) _ _ fun y => ?_
    rw [permutationKey_row]
    change shellMLLaw W (X ()) (y ∘ σ) * T y =
      wordMass W S (y ∘ σ) * T (y ∘ σ)
    rw [hsym]
    rfl
  calc
    _ = (∑ σ : Equiv.Perm (Fin n), ∑ y,
      (W.power n).trans (permutationKeyEncoder X (σ, ())) y * T y) / C := by
        simp_rw [hp, sum_const, card_univ, nsmul_eq_mul]
        exact (mul_div_cancel_left₀ _ hC).symm
    _ = ∑ y, (binaryShell (dmcRow W false) (dmcRow W true) hw).pmf y * T y := by
      rw [sum_comm, Finset.sum_div]
      apply sum_congr rfl
      intro y _
      rw [← sum_mul, ← div_mul_eq_mul_div]
      change ((∑ σ : Equiv.Perm (Fin n), (W.power n).trans
        (permutationKeyEncoder X (σ, ())) y) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) * T y = _
      rw [permutationKey_single W hw X () y]

end
run_cmd do
  for result in #[``symmetric_word_power] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
