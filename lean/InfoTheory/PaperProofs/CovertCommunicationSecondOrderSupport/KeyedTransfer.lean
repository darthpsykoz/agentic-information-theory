import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedConverse
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PermutationKey

/-! Theorem 2(1). Relabel the permutation-key code for the operational maximum. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z : Type*} [Fintype Y] [Fintype Z] {n w M : ℕ} {ε δ : ℝ}

/-- Maximal-error codes with arbitrary keys and a specified constraint on
the induced warden output distribution. -/
def KeyedMeasure (B : DMC Bool Y) (W : DMC Bool Z) (ε : ℝ) (n : ℕ)
    (cover : ProbDist (Fin n → Z) → Prop) (M : ℕ) : Prop :=
  ∃ (hM : 0 < M) (K : ℕ) (hK : 0 < K)
    (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M),
    letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0, hK⟩, ⟨0, hM⟩⟩⟩
    (∀ s m, (∑ y, if dec s y ≠ m then (B.power n).trans (enc s m) y else 0) ≤ ε) ∧
    cover (codebookWardenLaw W ProbDist.uniform (fun a : Fin K × Fin M => enc a.1 a.2))

theorem keyedMeasure_relabel {S A : Type} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq A] (B : DMC Bool Y) (W : DMC Bool Z)
    (cover : ProbDist (Fin n → Z) → Prop)
    (enc : S × A → Fin n → Bool) (dec : S → (Fin n → Y) → A)
    (herr : ∀ s m, (∑ y, if dec s y ≠ m then (B.power n).trans (enc (s,m)) y else 0) ≤ ε)
    (hcover : cover (codebookWardenLaw W ProbDist.uniform enc)) : KeyedMeasure B W ε n cover (Fintype.card A) := by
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
    exact he.symm ▸ hcover

theorem keyedMeasure_of_shell (B : DMC Bool Y) (W : DMC Bool Z)
    (cover : ProbDist (Fin n → Z) → Prop) (hw : w ≤ n)
    {X : Fin M → ShellWord n w} (h : MLGood B ε X)
    (hcover : cover (binaryShell (dmcRow W false) (dmcRow W true) hw)) :
    ∃ m : ℕ, (M : ℝ) - √M ≤ m ∧ m ≤ M ∧ KeyedMeasure B W ε n cover m := by
  obtain ⟨K,hK,hs,d,_,herr,he⟩ := permutationKey_MLGood B W hw h
  let : Nonempty ↥K := hK.to_subtype
  refine ⟨K.card, hs, by simpa using card_le_univ K, ?_⟩
  rw [← he] at hcover
  simpa using keyedMeasure_relabel B W cover _ d herr hcover


theorem keyedKL_relabel {S A : Type} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq A] (B : DMC Bool Y) (W : DMC Bool Z)
    (enc : S × A → Fin n → Bool) (dec : S → (Fin n → Y) → A)
    (herr : ∀ s m, (∑ y, if dec s y ≠ m then (B.power n).trans (enc (s,m)) y else 0) ≤ ε)
    (hkl : klNats (codebookWardenLaw W ProbDist.uniform enc)
      (iidDist (dmcRow W false) n) ≤ δ) : KeyedKL B W ε δ n (Fintype.card A) :=
  keyedMeasure_relabel B W (fun R => klNats R (iidDist (dmcRow W false) n) ≤ δ) enc dec herr hkl

theorem keyedKL_of_shell (B : DMC Bool Y) (W : DMC Bool Z) (hw : w ≤ n)
    {X : Fin M → ShellWord n w} (h : MLGood B ε X)
    (hkl : klNats (binaryShell (dmcRow W false) (dmcRow W true) hw)
      (iidDist (dmcRow W false) n) ≤ δ) :
    ∃ m : ℕ, (M : ℝ) - √M ≤ m ∧ m ≤ M ∧ KeyedKL B W ε δ n m :=
  keyedMeasure_of_shell B W (fun R => klNats R (iidDist (dmcRow W false) n) ≤ δ) hw h hkl

run_cmd do
  for result in #[``KeyedMeasure, ``keyedMeasure_relabel, ``keyedMeasure_of_shell,
      ``keyedKL_relabel, ``keyedKL_of_shell] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
