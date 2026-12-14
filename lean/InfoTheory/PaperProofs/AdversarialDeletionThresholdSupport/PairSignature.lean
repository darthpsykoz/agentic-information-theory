import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.SlidingDeficit
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The integer encoding of deficit scores in the two-ended pair signatures. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Integer deficit coordinate of the pair signature at threshold `p/q` and width `v`. -/
def pairDeficitNumerator (g : ℕ → ℕ) (B p q v : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (B + 1 - v), (p*v - q * (∑ j ∈ Finset.range v, g (i+j)))

/-- An actual rational deficit coordinate becomes an integer after multiplying by `q*v`. -/
theorem pairDeficitNumerator_eq (g : ℕ → ℕ) (B p : ℕ) {q v : ℕ}
    (hq : 0 < q) (hv : 0 < v) :
    (q : ℝ) * v * slidingDeficit (fun j => (g j : ℝ)) B ((p : ℝ)/q) v =
      (pairDeficitNumerator g B p q v : ℝ) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  rw [slidingDeficit_eq_total _ _ _ hv]
  let summand (i : ℕ) : ℝ := max ((p : ℝ) / q * v - windowZeroCount (fun j => (g j : ℝ)) i v) 0
  let s := Finset.range (B+1-v)
  change (q : ℝ) * v * ((∑ i ∈ s, summand i) / v) = _
  rw [show (q : ℝ) * v * ((∑ i ∈ s, summand i) / v) = q * (∑ i ∈ s, summand i) by
    field_simp]
  unfold pairDeficitNumerator
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  let Z : ℕ := ∑ j ∈ Finset.range v, g (i+j)
  have hz : (Z : ℝ) = windowZeroCount (fun j => (g j : ℝ)) i v := by
    simp [Z, windowZeroCount, Nat.cast_sum]
  change (q : ℝ) * max ((p : ℝ) / q * v - windowZeroCount (fun j => (g j : ℝ)) i v) 0 =
    ((p*v-q*Z : ℕ) : ℝ)
  rw [← hz, mul_max_of_nonneg _ _ hq'.le, mul_zero]
  have he : (q : ℝ) * ((p : ℝ)/q * v - Z) = (p : ℝ)*v-q*Z := by field_simp
  rw [he]
  by_cases h : q * Z ≤ p * v
  · have h' : (q : ℝ)*Z ≤ (p : ℝ)*v := by exact_mod_cast h
    rw [max_eq_left (sub_nonneg.mpr h'), Nat.cast_sub h]
    push_cast
    rfl
  · have h' : (p : ℝ)*v ≤ (q : ℝ)*Z := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge h))
    rw [max_eq_right (sub_nonpos.mpr h'), Nat.sub_eq_zero_of_le (Nat.le_of_lt (lt_of_not_ge h)), Nat.cast_zero]

/-- The exact coordinate lies in the finite integer range from the signature-count proof. -/
theorem pairDeficitNumerator_le (g : ℕ → ℕ) {B n p q v : ℕ}
    (hv : 0 < v) (hvB : v ≤ B) (hBn : B ≤ n) :
    pairDeficitNumerator g B p q v ≤ p*n^2 := by
  have hw : v ≤ n := hvB.trans hBn
  have hs : B + 1 - v ≤ n := by omega
  unfold pairDeficitNumerator
  calc
    _ ≤ ∑ _ ∈ Finset.range (B+1-v), p*v := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = (B+1-v)*(p*v) := by simp
    _ ≤ n*(p*n) := Nat.mul_le_mul hs (Nat.mul_le_mul_left _ hw)
    _ = p*n^2 := by ring

/-- The rational deficit field can be stored exactly using `p*n^2 + 1` possible codes. -/
def pairDeficitSignatureDigit (g : ℕ → ℕ) {B n p q v : ℕ}
    (hv : 0 < v) (hvB : v ≤ B) (hBn : B ≤ n) : Fin (p*n^2 + 1) :=
  ⟨pairDeficitNumerator g B p q v, Nat.lt_succ_of_le (pairDeficitNumerator_le g hv hvB hBn)⟩

theorem pairDeficitSignatureDigit_eq_iff (g h : ℕ → ℕ) {B n p q v : ℕ}
    (hq : 0 < q) (hv : 0 < v) (hvB : v ≤ B) (hBn : B ≤ n) :
    pairDeficitSignatureDigit g (p := p) (q := q) hv hvB hBn =
      pairDeficitSignatureDigit h (q := q) hv hvB hBn ↔
      slidingDeficit (fun j => (g j : ℝ)) B ((p : ℝ)/q) v =
        slidingDeficit (fun j => (h j : ℝ)) B ((p : ℝ)/q) v := by
  have hp : (q : ℝ) * v ≠ 0 := (mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hv)).ne'
  rw [Fin.ext_iff]
  change pairDeficitNumerator g B p q v = pairDeficitNumerator h B p q v ↔ _
  constructor
  · intro he
    apply mul_left_cancel₀ hp
    rw [pairDeficitNumerator_eq g B p hq hv, pairDeficitNumerator_eq h B p hq hv, he]
  · intro he
    exact_mod_cast (pairDeficitNumerator_eq g B p hq hv).symm.trans
      ((congrArg ((q : ℝ) * v * ·) he).trans (pairDeficitNumerator_eq h B p hq hv))

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
