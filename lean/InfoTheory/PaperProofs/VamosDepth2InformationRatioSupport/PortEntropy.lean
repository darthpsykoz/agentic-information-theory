import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.PortLP
import InfoTheory.Bridge.CoverThomas

/-! The rank equations and the Shannon rows for an actual normalized
perfect secret-sharing scheme on a Vámos port. -/

open InfoTheory
open InfoTheory.Problems.LinearInformationInequalityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

/-- The finite joint entropy referred to by a subset mask. -/
def maskEntropy {n k : ℕ} (P : ProbDist (Fin n → Fin k)) (s : ℕ) : ℝ :=
  subsetEntropyVec P (maskSubset n s)

theorem maskSubset_union (n a b : ℕ) :
    maskSubset n (a ||| b) = maskSubset n a ∪ maskSubset n b := by
  ext i
  simp [maskSubset, Nat.testBit_or]

theorem maskSubset_inter (n a b : ℕ) :
    maskSubset n (a &&& b) = maskSubset n a ∩ maskSubset n b := by
  ext i
  simp [maskSubset, Nat.testBit_and]

theorem maskSubset_bit (i : Fin 8) : maskSubset 8 (2^i.val) = {i} := by
  ext j
  by_cases hij : i = j
  · subst i
    simp [maskSubset, Nat.testBit_two_pow]
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [maskSubset, Nat.testBit_two_pow, hij, Ne.symm hij, hv, Ne.symm hv]

/-- Rank-based recovery or privacy on the actual finite joint law. -/
structure PerfectPort {k : ℕ} (e : Fin 8) (P : ProbDist (Fin 8 → Fin k)) : Prop where
  secretPos : 0 < maskEntropy P (2^e.val)
  recover : ∀ m : ℕ, m < 256 → m &&& (2^e.val) = 0 → qualified e.val m →
    maskEntropy P (m ||| 2^e.val) - maskEntropy P m = 0
  privateShare : ∀ m : ℕ, m < 256 → m &&& (2^e.val) = 0 → ¬qualified e.val m →
    maskEntropy P (m ||| 2^e.val) - maskEntropy P m = maskEntropy P (2^e.val)

def normalizedEntropy {k : ℕ} (e : Fin 8) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ) : ℝ :=
  maskEntropy P m / maskEntropy P (2^e.val)

/-- Feasibility of the base profile prior to symmetry compression. -/
structure BaseEntropyRows (e : Fin 8) (M : ℝ) (g : ℕ → ℝ) : Prop where
  empty : g 0 = 0
  cap : ∀ i : Fin 8, i ≠ e → g (2^i.val) ≤ M
  mono : ∀ a b, maskSubset 8 a ⊆ maskSubset 8 b → g a ≤ g b
  submod : ∀ a b, g (a ||| b) + g (a &&& b) ≤ g a + g b
  secret : ∀ m, m < 256 → m &&& (2^e.val) = 0 → m ||| 2^e.val < 256 →
    g (m ||| 2^e.val) - g m = (rankMask (m ||| 2^e.val) : ℝ) - rankMask m

private def gainCheck (e : ℕ) : Bool :=
  (List.range 256).all fun m =>
    rankMask m ≤ rankMask (m ||| 2^e) && rankMask (m ||| 2^e) ≤ rankMask m+1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem gainCheck_valid : gainCheck 0 = true ∧ gainCheck 4 = true := by decide

private theorem gain_bounds {m : ℕ} (hm : m < 256) (c : Case) :
    rankMask m ≤ rankMask (m ||| 2^c.dealer) ∧
      rankMask (m ||| 2^c.dealer) ≤ rankMask m+1 := by
  have hc : gainCheck c.dealer = true := by
    cases c with
    | twoPure => exact gainCheck_valid.2
    | twoCoupled => exact gainCheck_valid.2
    | threeThree => exact gainCheck_valid.1
    | threeFour => exact gainCheck_valid.1
  unfold gainCheck at hc
  have h := List.all_eq_true.mp hc m (List.mem_range.mpr hm)
  simpa using h

/-- Normalization by the secret entropy gives the actual rank-increment
equations, cap inequalities, and elemental Shannon inequalities on the
base coordinates of all four certificates. -/
theorem normalized_port_base {k : ℕ} (c : Case) (e : Fin 8) (he : e.val = c.dealer)
    (P : ProbDist (Fin 8 → Fin k)) (hP : PerfectPort e P) (M : ℝ)
    (hcap : ∀ i : Fin 8, i ≠ e → normalizedEntropy e P (2^i.val) ≤ M) :
    BaseEntropyRows e M (normalizedEntropy e P) := by
  have hp := InfoTheory.Bridge.subsetEntropyVec_isPolymatroid P
  constructor
  · unfold normalizedEntropy maskEntropy
    rw [show maskSubset 8 0 = ∅ by decide, hp.1, zero_div]
  · exact hcap
  · intro a b hab
    exact div_le_div_of_nonneg_right (hp.2.1 _ _ hab) hP.secretPos.le
  · intro a b
    unfold normalizedEntropy maskEntropy
    rw [← add_div, ← add_div, maskSubset_union, maskSubset_inter]
    exact div_le_div_of_nonneg_right (hp.2.2 _ _) hP.secretPos.le
  · intro m hm hbit hmask
    unfold normalizedEntropy
    rw [← sub_div]
    have hb := gain_bounds hm c
    rw [← he] at hb
    by_cases hq : qualified e.val m
    · have hr := (rankQualification e.val m hm hmask).1 hq
      rw [hP.recover m hm hbit hq, hr, sub_self, zero_div]
    · have hne : rankMask (m ||| 2^e.val) ≠ rankMask m :=
        fun h => hq ((rankQualification e.val m hm hmask).2 h)
      have hr : rankMask (m ||| 2^e.val) = rankMask m+1 := by omega
      rw [hP.privateShare m hm hbit hq, div_self hP.secretPos.ne', hr, Nat.cast_succ]
      ring

/-- The exact domain of ranked coalitions needed by the base secrecy rows. -/
theorem dealerFour_is_twoTriple : Case.twoPure.dealer = 4 := rfl

theorem dealerZero_is_threeTriple : Case.threeThree.dealer = 0 := rfl

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
