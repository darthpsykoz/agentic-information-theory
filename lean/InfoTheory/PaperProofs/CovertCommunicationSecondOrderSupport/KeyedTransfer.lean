import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedConverse
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PermutationKey

/-! Theorem 2(1). Relabel the permutation-key code for the operational maximum. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z : Type*} [Fintype Y] [Fintype Z] {n w M : ℕ} {ε δ : ℝ}

theorem keyedKL_relabel {S A : Type} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq A] (B : DMC Bool Y) (W : DMC Bool Z)
    (enc : S × A → Fin n → Bool) (dec : S → (Fin n → Y) → A)
    (herr : ∀ s m, (∑ y, if dec s y ≠ m then (B.power n).trans (enc (s,m)) y else 0) ≤ ε)
    (hkl : klNats (codebookWardenLaw W ProbDist.uniform enc)
      (iidDist (dmcRow W false) n) ≤ δ) : KeyedKL B W ε δ n (Fintype.card A) := by
  let e := Fintype.equivFin S
  let d := Fintype.equivFin A
  let : Nonempty (Fin (Fintype.card S)) := ⟨⟨0, Fintype.card_pos⟩⟩
  let : Nonempty (Fin (Fintype.card A)) := ⟨⟨0, Fintype.card_pos⟩⟩
  let r := Equiv.prodCongr e.symm d.symm
  refine ⟨Fintype.card_pos, Fintype.card S, Fintype.card_pos,
    fun i j => enc (e.symm i,d.symm j), fun i y => d (dec (e.symm i) y), ?_, ?_⟩
  · intro i j
    simpa only [Ne, Equiv.apply_eq_iff_eq_symm_apply] using herr (e.symm i) (d.symm j)
  · have he : codebookWardenLaw W ProbDist.uniform (enc ∘ r) =
        codebookWardenLaw W ProbDist.uniform enc := by
      have hext (P Q : ProbDist (Fin n → Z)) (h : P.pmf = Q.pmf) : P = Q := by
        cases P; cases Q; congr
      apply hext
      funext z
      unfold codebookWardenLaw mixtureDist
      apply Fintype.sum_equiv r
      intro a
      simp only [ProbDist.uniform, Fintype.card_prod, Fintype.card_fin, Function.comp_apply]
    exact he.symm ▸ hkl

theorem keyedKL_of_shell (B : DMC Bool Y) (W : DMC Bool Z) (hw : w ≤ n)
    {X : Fin M → ShellWord n w} (h : MLGood B ε X)
    (hkl : klNats (binaryShell (dmcRow W false) (dmcRow W true) hw)
      (iidDist (dmcRow W false) n) ≤ δ) :
    ∃ m : ℕ, (M : ℝ) - √M ≤ m ∧ m ≤ M ∧ KeyedKL B W ε δ n m := by
  obtain ⟨K,hK,hs,d,_,herr,he⟩ := permutationKey_MLGood B W hw h
  let : Nonempty ↥K := hK.to_subtype
  refine ⟨K.card, hs, by simpa using card_le_univ K, ?_⟩
  rw [← he] at hkl
  simpa using keyedKL_relabel B W _ d herr hkl


run_cmd do
  for result in #[``keyedKL_relabel, ``keyedKL_of_shell] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
