import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RateUpper
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SharpWeight
import InfoTheory.Bridge.ContinuityAndShearer

/-! Theorem 2(1). Third-order converse under KL covertness with an arbitrary key. -/

open InfoTheory InfoTheory.Bridge Real Finset Filter

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u v
variable {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z]

/-- Feasibility for a maximal-error code with an unrestricted uniform independent key. -/
def KeyedKL (B : DMC Bool Y) (W : DMC Bool Z) (ε δ : ℝ) (n M : ℕ) : Prop :=
  ∃ (hM : 0 < M) (K : ℕ) (hK : 0 < K)
    (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M),
    letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0, hK⟩, ⟨0, hM⟩⟩⟩
    (∀ s m, (∑ y, if dec s y ≠ m then (B.power n).trans (enc s m) y else 0) ≤ ε) ∧
    klNats (codebookWardenLaw W ProbDist.uniform (fun a : Fin K × Fin M => enc a.1 a.2))
      (iidDist (dmcRow W false) n) ≤ δ

theorem chi_pos_of_ne (P Q : ProbDist Z) (h₀ : ∀ z, 0 < Q.pmf z) (hne : P ≠ Q) :
    0 < chiSqDivergence P Q := by
  have h : ∃ z, P.pmf z ≠ Q.pmf z := by
    by_contra! ha
    have he := funext ha
    apply hne
    cases P; cases Q; congr
  obtain ⟨z,hz⟩ := h
  unfold chiSqDivergence
  apply sum_pos'
  · intro y _
    rw [ite_eq_right (not_le.mpr (h₀ y))]
    exact div_nonneg (sq_nonneg _) (h₀ _).le
  · refine ⟨z,mem_univ z,?_⟩
    rw [ite_eq_right (not_le.mpr (h₀ z))]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hz)) (h₀ _)

theorem keyedKL_converse (hBE : PetrovBerryEsseenFiniteIID.{u})
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    let a := √(2*δ) / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, KeyedKL B W ε δ n M →
      log M ≤ f (a*√n) + L := by
  intro a f
  have hχ := chi_pos_of_ne _ _ hw hne
  have ha : 0 < a := by unfold a; positivity
  have ht := lt_of_le_of_ne (tvDistance_nonneg (dmcRow W true) (dmcRow W false))
    (Ne.symm (mt (tvDistance_eq_zero_iff _ _).mp hne))
  obtain ⟨C,hC,N,hN⟩ := averageActiveWeight_le_kl_sharp W hw ht rfl hχ hδ
  obtain ⟨L,hL,hlog⟩ := logMessage_le_binaryRate_of_averageWeight B
    (weightShortfall hBE B hb hD hε hε') C hC
  obtain ⟨R,hR⟩ := exists_nat_ge ((1/a)^2)
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop N] with n hn hn'
  rintro M ⟨hm,K,hk,enc,dec,herr,hkl⟩
  have h1 : 1 ≤ a * √n := by
    rw [mul_comm, ← div_le_iff₀ ha]
    exact le_trans (sqrt_sq (by positivity : 0 ≤ 1/a)).symm.le (sqrt_le_sqrt (hR.trans (Nat.cast_le.mpr hn)))
  exact hlog hm hk enc dec herr _ h1 (hN n hn' _ _ hkl)


run_cmd do
  for result in #[``KeyedKL, ``chi_pos_of_ne, ``keyedKL_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
