import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MLReliability

open Finset InfoTheory InfoTheory.Bridge Real
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
universe u

/-- A deterministic shell book exists with the same survivor-size guarantee. -/
theorem shellML_exists {Y : Type u} [Fintype Y]
    (hBE : PetrovBerryEsseenFiniteIID.{u}) (B : DMC Bool Y)
    (hb : ∀ y, 0 < B.trans false y)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε C : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hC : 0 < C) :
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ L > 0, ∃ N : ℕ, ∀ w ≥ N, ∀ n : ℕ, w ≤ n → (w:ℝ) ≤ C * √n →
      ∃ M : ℕ, ∃ X : Fin M → ShellWord n w, MLGood B ε X ∧
        ∀ m : ℕ, (M:ℝ) - √M ≤ m → m ≤ M → |log m - f w| ≤ L := by
  classical
  intro f
  obtain ⟨c, hc, A, hA, W, hW⟩ := shellML_reliability hBE B hb hD hε hε' hC
  obtain ⟨N, hN⟩ := binaryRate_large hD (binaryVariance B) ε ((A^2+2)/c)
  refine ⟨1 + |log (4/c)|, by positivity, max W N, ?_⟩
  intro w hw n hwn hs
  let M := ⌊c * exp (f w)⌋₊
  obtain ⟨h4, hfail, hlog⟩ := hW w ((max_le_iff.mp hw).1) n hs
  have hbig : A^2 < (M : ℝ) := by
    have hf := hN w ((max_le_iff.mp hw).2)
    have he : f w ≤ exp (f w) := by linarith [add_one_le_exp (f w)]
    have hl : A^2 + 2 ≤ c * exp (f w) := by
      have := (div_le_iff₀ hc).mp (hf.trans he)
      nlinarith
    have hfloor := Nat.lt_floor_add_one (c * exp (f w))
    change c * exp (f w) < (M : ℝ) + 1 at hfloor
    linarith
  have hsqrt : A < √(M : ℝ) := by
    have hsq := sq_sqrt (show (0:ℝ) ≤ M by positivity)
    nlinarith [sqrt_nonneg (M : ℝ)]
  have hlt : shellMLFailure B ε n w M < 1 :=
    hfail.trans_lt ((div_lt_one (by positivity : 0 < √(M : ℝ))).2 hsqrt)
  let : Nonempty (ShellWord n w) := by
    obtain ⟨S, hS⟩ := powersetCard_nonempty.mpr (show w ≤ (univ : Finset (Fin n)).card by simpa using hwn)
    exact ⟨⟨S, hS⟩⟩
  have hex : ∃ X : Fin M → ShellWord n w, MLGood B ε X := by
    by_contra h
    have hall : univ.filter (fun X : Fin M → ShellWord n w => ¬ MLGood B ε X) = univ := by
      ext X
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact fun hg => h ⟨X, hg⟩
    have hcard : (0 : ℝ) < Fintype.card (Fin M → ShellWord n w) := by exact_mod_cast Fintype.card_pos
    unfold shellMLFailure at hlt
    rw [hall, card_univ, div_self hcard.ne'] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  obtain ⟨X, hX⟩ := hex
  refine ⟨M, X, hX, ?_⟩
  intro m hm hm'
  exact (hlog m hm hm').trans (by linarith [le_abs_self (log (4/c))])

run_cmd do
  for result in #[``shellML_exists] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
