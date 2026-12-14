import InfoTheory.Problems.PerfectHashingFourCapacity
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Linarith

/-! Removing a rare symbol and its coordinate from a perfect four-hash code. -/

open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

/-- The empirical probability of a symbol in a column of the finite code. -/
noncomputable def symbolFrequency {n : ℕ} (C : Finset (Fin n → Fin 4))
    (i : Fin n) (a : Fin 4) : ℝ :=
  ((C.filter fun x => x i = a).card : ℝ) / C.card

/-- All code marginals lie in the manuscript's polytope when every letter has
frequency at least 0.18 in each column. -/
def Balanced {n : ℕ} (C : Finset (Fin n → Fin 4)) : Prop :=
  ∀ i a, (9/50 : ℝ) ≤ symbolFrequency C i a

/-- The loss in bits from retaining 41/50 of a code before puncturing. -/
noncomputable def punctureCost : ℝ := log2 (50/41)

private theorem punctureCost_pos : 0 < punctureCost :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two)

private theorem four_symbols_use_all :
    ∀ a b c d e : Fin 4, b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      b = a ∨ c = a ∨ d = a ∨ e = a := by decide +kernel

private theorem separating_coordinate_survives {n : ℕ} {D : Finset (Fin (n+1) → Fin 4)}
    (hD : IsFourHashCode (n+1) D) {i : Fin (n+1)} {a : Fin 4}
    (ha : ∀ x ∈ D, x i ≠ a)
    {x y z w : Fin (n+1) → Fin 4} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∃ j : Fin n, x (i.succAbove j) ≠ y (i.succAbove j) ∧
      x (i.succAbove j) ≠ z (i.succAbove j) ∧ x (i.succAbove j) ≠ w (i.succAbove j) ∧
      y (i.succAbove j) ≠ z (i.succAbove j) ∧ y (i.succAbove j) ≠ w (i.succAbove j) ∧
      z (i.succAbove j) ≠ w (i.succAbove j) := by
  obtain ⟨j, hj⟩ := hD x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw
  have hne : j ≠ i := by
    intro hji
    subst j
    obtain h | h | h | h := four_symbols_use_all a (x i) (y i) (z i) (w i)
      hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2
    · exact ha x hx h
    · exact ha y hy h
    · exact ha z hz h
    · exact ha w hw h
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hne
  exact ⟨k, hj⟩

private theorem puncture_injective {n : ℕ} {D : Finset (Fin (n+1) → Fin 4)}
    (hD : IsFourHashCode (n+1) D) (hcard : 4 ≤ D.card)
    {i : Fin (n+1)} {a : Fin 4} (ha : ∀ x ∈ D, x i ≠ a) :
    Set.InjOn (fun x : Fin (n+1) → Fin 4 => x ∘ i.succAbove) D := by
  intro x hx y hy he
  change x ∈ D at hx
  change y ∈ D at hy
  by_contra hxy
  have hy' : y ∈ D.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  have hc : ((D.erase x).erase y).card = D.card-2 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
    omega
  obtain ⟨z, hz'⟩ := Finset.card_pos.mp (show 0 < ((D.erase x).erase y).card by omega)
  have hz := Finset.mem_erase.mp hz'
  have hzd := Finset.mem_erase.mp hz.2
  have hc' := Finset.card_erase_of_mem hz'
  obtain ⟨w, hw'⟩ := Finset.card_pos.mp
    (show 0 < (((D.erase x).erase y).erase z).card by omega)
  have hw := Finset.mem_erase.mp hw'
  have hwy := Finset.mem_erase.mp hw.2
  have hwx := Finset.mem_erase.mp hwy.2
  obtain ⟨j, hj⟩ :=
    separating_coordinate_survives hD ha hx hy hzd.2 hwx.2 hxy hzd.1.symm
      hwx.1.symm hz.1.symm hwy.1.symm hw.1.symm
  exact hj.1 (congrFun he j)

private theorem puncture_fourHash {n : ℕ} (D : Finset (Fin (n+1) → Fin 4))
    (hD : IsFourHashCode (n+1) D) {i : Fin (n+1)} {a : Fin 4}
    (ha : ∀ x ∈ D, x i ≠ a) :
    IsFourHashCode n (D.image fun x => x ∘ i.succAbove) := by
  intro x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
  let eraseCoord (u : Fin (n+1) → Fin 4) := u ∘ i.succAbove
  exact separating_coordinate_survives hD ha hx' hy' hz' hw' (ne_of_apply_ne eraseCoord hxy)
    (ne_of_apply_ne eraseCoord hxz) (ne_of_apply_ne eraseCoord hxw) (ne_of_apply_ne eraseCoord hyz)
    (ne_of_apply_ne eraseCoord hyw) (ne_of_apply_ne eraseCoord hzw)

private theorem card_ge_four_of_log_ge_two {m : ℕ} (hm : 0 < m)
    (h : 2 ≤ log2 (m : ℝ)) : 4 ≤ m := by
  have hlog2 := Real.log_pos one_lt_two
  have h' := (le_div_iff₀ hlog2).mp h
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [← h4] at h'
  exact_mod_cast (Real.log_le_log_iff (by norm_num) (by exact_mod_cast hm)).mp h'

private theorem puncture_once {n : ℕ} {C : Finset (Fin (n+1) → Fin 4)}
    (hC : IsFourHashCode (n+1) C) (hCsize : punctureCost + 2 ≤ log2 (C.card : ℝ))
    {i : Fin (n+1)} {a : Fin 4} (ha : symbolFrequency C i a < 9/50) :
    ∃ D : Finset (Fin n → Fin 4), IsFourHashCode n D ∧
      log2 (C.card : ℝ) - punctureCost ≤ log2 (D.card : ℝ) := by
  have hcard : 0 < C.card := by
    by_contra hn
    have hz : C.card = 0 := Nat.eq_zero_of_not_pos hn
    simp [hz, log2] at hCsize
    linarith [punctureCost_pos]
  have hcard' : (0 : ℝ) < C.card := by exact_mod_cast hcard
  let U := C.filter (fun x => x i ≠ a)
  have hsum : ((C.filter fun x => x i = a).card : ℝ) + U.card = C.card := by
    exact_mod_cast C.card_filter_add_card_filter_not (fun x => x i = a)
  have hlt := (div_lt_iff₀ hcard').mp ha
  have hu : (C.card : ℝ) * (41/50) ≤ U.card := by linarith
  have hu₀ : (0 : ℝ) < U.card := (mul_pos hcard' (by norm_num)).trans_le hu
  have hlog : log2 (C.card : ℝ) - punctureCost ≤ log2 (U.card : ℝ) := by
    have h := Real.log_le_log (mul_pos hcard' (by norm_num : (0 : ℝ) < 41/50)) hu
    rw [Real.log_mul hcard'.ne' (by norm_num), show (41/50 : ℝ) = (50/41)⁻¹ by norm_num,
      Real.log_inv] at h
    unfold punctureCost log2
    rw [← sub_div]
    exact div_le_div_of_nonneg_right h (Real.log_nonneg one_le_two)
  have hU : IsFourHashCode (n+1) U := by
    intro x hx y hy z hz w hw
    exact hC x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1
  have hUa : ∀ x ∈ U, x i ≠ a := fun _ hx => (Finset.mem_filter.mp hx).2
  have hUcard : 4 ≤ U.card := card_ge_four_of_log_ge_two
    (by exact_mod_cast hu₀) (by linarith)
  refine ⟨U.image (fun x => x ∘ i.succAbove), puncture_fourHash U hU hUa, ?_⟩
  rwa [Finset.card_image_of_injOn (puncture_injective hU hUcard hUa)]

private theorem puncturing_induction (n : ℕ) (C : Finset (Fin n → Fin 4))
    (hC : IsFourHashCode n C) {R D : ℝ} (hR : punctureCost ≤ R) (hD : 2 ≤ D)
    (hsize : (n : ℝ) * punctureCost + D ≤ log2 (C.card : ℝ))
    (hrate : (n : ℝ)*R ≤ log2 (C.card : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ A : Finset (Fin m → Fin 4),
      IsFourHashCode m A ∧ Balanced A ∧ max ((m : ℝ)*R) D ≤ log2 (A.card : ℝ) := by
  induction n with
  | zero =>
    have hc : C.card ≤ 1 := Finset.card_le_one.mpr (fun x _ y _ => Subsingleton.elim x y)
    have hl : log2 (C.card : ℝ) ≤ 0 := by
      rcases (show C.card = 0 ∨ C.card = 1 by omega) with h | h <;> simp [h, log2]
    simp only [Nat.cast_zero, zero_mul, zero_add] at hsize
    linarith
  | succ n ih =>
    by_cases hb : Balanced C
    · exact ⟨n+1, by omega, le_rfl, C, hC, hb, max_le hrate
        (by linarith [mul_nonneg (Nat.cast_nonneg (n+1)) punctureCost_pos.le])⟩
    · unfold Balanced at hb
      push Not at hb
      obtain ⟨i, a, ha⟩ := hb
      obtain ⟨A, hA, hAlog⟩ := puncture_once hC (by
        push_cast at hsize
        linarith [mul_nonneg (Nat.cast_nonneg n) punctureCost_pos.le]) ha
      have hsizeA : (n : ℝ) * punctureCost + D ≤ log2 (A.card : ℝ) := by
        push_cast at hsize
        linarith
      have hrateA : (n : ℝ)*R ≤ log2 (A.card : ℝ) := by
        push_cast at hrate
        linarith
      obtain ⟨m, hm, hmn, E, hE, hEb, hElog⟩ := ih A hA hsizeA hrateA
      exact ⟨m, hm, by omega, E, hE, hEb, hElog⟩

/-- Lemma 6. Puncturing leaves all four symbol frequencies at least 0.18 while
preserving both the initial rate and the stated logarithmic size bound. -/
theorem balanced_puncturing {n₀ : ℕ} {C₀ : Finset (Fin n₀ → Fin 4)}
    (hC : IsFourHashCode n₀ C₀)
    (hsize : (n₀ : ℝ) * punctureCost + 2 ≤ log2 (C₀.card : ℝ)) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ n₀ ∧ ∃ C : Finset (Fin n → Fin 4),
      IsFourHashCode n C ∧ Balanced C ∧
        max ((n : ℝ) * (log2 (C₀.card : ℝ) / n₀))
          (log2 (C₀.card : ℝ) - (n₀ : ℝ) * punctureCost) ≤ log2 (C.card : ℝ) := by
  have hn₀ : 0 < n₀ := by
    by_contra hn
    have hz : n₀ = 0 := by omega
    subst n₀
    have hc : C₀.card ≤ 1 := Finset.card_le_one.mpr (fun x _ y _ => Subsingleton.elim x y)
    have hl : log2 (C₀.card : ℝ) ≤ 0 := by
      rcases (show C₀.card = 0 ∨ C₀.card = 1 by omega) with h | h <;> simp [h, log2]
    simp only [Nat.cast_zero, zero_mul, zero_add] at hsize
    linarith
  have hn₀' : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  let R₀ := log2 (C₀.card : ℝ) / n₀
  let D := log2 (C₀.card : ℝ) - (n₀ : ℝ) * punctureCost
  have hR₀ : punctureCost ≤ R₀ := (le_div_iff₀ hn₀').2 (by linarith)
  have hD : 2 ≤ D := by dsimp [D]; linarith
  apply puncturing_induction n₀ C₀ hC hR₀ hD
  · dsimp [D]; linarith
  · dsimp [R₀]
    rw [mul_div_cancel₀ _ hn₀'.ne']

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
