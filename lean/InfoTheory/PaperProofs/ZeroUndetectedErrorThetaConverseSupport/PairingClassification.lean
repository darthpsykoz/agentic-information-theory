import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.PairingSlope
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.PairingGlobal
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.PairingProduct

/-! Proposition 1: a maximum pentagon code has slope minus one exactly when it is paired affine. -/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open PentagonFourierRigidity

/-- A coordinate partition with one signed affine equation and offset on each pair. -/
def IsPairedAffinePentagonCode {n : ℕ} (A : Finset (Fin n → ZMod 5)) : Prop :=
  ∃ (m : ℕ) (e : Fin n ≃ Fin m × Fin 2) (t c : Fin m → ZMod 5),
    (∀ j, IsPentagonSign (t j)) ∧
    ∀ x, x ∈ A ↔ ∀ j, x (e.symm (j,0)) - 2 * t j * x (e.symm (j,1)) = c j

/-- Every paired affine code has the paper's quadratic normalized Forney value. -/
theorem pairedAffinePentagonCode_forney {n : ℕ} (hn : 2 ≤ n) {A : Finset (Fin n → ZMod 5)}
    (hA : IsPairedAffinePentagonCode A) (ε : ℝ) :
    forney ε A / n = Real.logb 2 5 / 2 - ε + ε ^ 2 / 2 := by
  obtain ⟨m, e, t, c, ht, hm⟩ := hA
  exact forney_eq_of_paired_affine hn A e t c ht hm ε

private theorem pairedAffinePentagonCode_slope {n : ℕ} (hn : 2 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : IsPairedAffinePentagonCode A) :
    derivWithin (fun ε => forney ε A / (n : ℝ)) (Set.Ici 0) 0 = -1 := by
  have heq : (fun ε => forney ε A / (n : ℝ)) =
      fun ε => Real.logb 2 5 / 2 - ε + ε ^ 2 / 2 :=
    funext (pairedAffinePentagonCode_forney hn hA)
  rw [heq]
  have hl : HasDerivAt (fun ε : ℝ => Real.logb 2 5 / 2 - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (Real.logb 2 5 / 2)
  have hq : HasDerivAt (fun ε : ℝ => ε ^ 2 / 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2
  have hd' : HasDerivAt (fun ε : ℝ => Real.logb 2 5 / 2 - ε + ε ^ 2 / 2) (-1) 0 := by
    convert hl.add hq using 1 <;> simp
  exact hd'.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)

/-- The slope classification of maximum independent sets, with the actual right derivative. -/
theorem maximumPentagonCode_pairing_classification {n : ℕ} (hn : 2 ≤ n)
    {A : Finset (Fin n → ZMod 5)} (hA : IsMaxIndep A) :
    let slope := derivWithin (fun ε => forney ε A / (n : ℝ)) (Set.Ici 0) 0
    slope ≤ -1 ∧ (slope = -1 ↔ IsPairedAffinePentagonCode A) := by
  obtain ⟨_, hle, hiff⟩ := forney_pairing_right_slope (show 0 < n by omega) hA
  exact ⟨hle, fun hs => pairing_global_classification hA ((hiff.mp hs) : HasTwoShiftCounts A),
    pairedAffinePentagonCode_slope hn⟩

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
