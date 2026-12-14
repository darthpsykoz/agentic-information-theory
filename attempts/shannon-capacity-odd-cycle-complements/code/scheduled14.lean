import InfoTheory.Known.ZeroError

/-! A recursive lower bound for the Shannon capacity of the complement of C₇.
Run from lean/ after building InfoTheory.Known.ZeroError. -/

open InfoTheory InfoTheory.Known
namespace SevenComplement

abbrev G := (cycleGraph 7)ᶜ
noncomputable def A (n : ℕ) := indepNumber (strongPower G n)

-- 0 through 6 are constants. 7 and 8 copy successive input symbols.
def row : Fin 24 → Fin 5 → ℕ := ![
  ![4,5,5,6,6], ![6,6,5,5,0], ![1,0,0,0,4], ![5,3,1,2,1],
  ![4,1,5,5,6], ![2,4,5,6,6], ![2,2,3,5,6], ![6,5,5,5,5],
  ![3,4,1,0,1], ![3,1,1,1,6], ![5,2,2,0,3], ![3,1,0,3,6],
  ![1,6,0,4,4], ![5,3,2,2,3],
  ![1,7,1,6,0], ![1,7,6,0,2], ![2,7,4,3,4], ![4,7,6,4,1],
  ![6,7,0,6,5], ![3,0,7,1,6], ![5,7,2,1,5], ![4,7,4,5,3],
  ![0,7,4,2,2], ![0,7,3,8,0]]

def free (i : Fin 24) : ℕ := if i.val < 14 then 0 else if i.val < 23 then 1 else 2

set_option maxHeartbeats 4000000 in
theorem cross : ∀ i j : Fin 24, i ≠ j → ∃ k : Fin 5,
    row i k < 7 ∧ row j k < 7 ∧
    (cycleGraph 7).Adj (row i k) (row j k) := by decide +kernel

theorem slots : ∀ i : Fin 24, ∀ j : Fin (free i), ∃ k, row i k = 7 + j.val := by
  decide +kernel

def encode {n : ℕ} (i : Fin 24) (x : Fin (free i + n) → ZMod 7) : Fin (5 + n) → ZMod 7 :=
  Fin.append (fun k => if h : 7 ≤ row i k ∧ row i k - 7 < free i then
    x (Fin.castAdd n ⟨row i k - 7, h.2⟩) else (row i k : ZMod 7))
    (fun j => x (Fin.natAdd (free i) j))

theorem const_pos {n : ℕ} (i : Fin 24) (x : Fin (free i + n) → ZMod 7)
    (k : Fin 5) (h : row i k < 7) :
    encode i x (Fin.castAdd n k) = (row i k : ZMod 7) := by
  simp [encode, not_le.mpr h]

theorem copy_pos {n : ℕ} (i : Fin 24) (j : Fin (free i + n)) :
    ∃ k : Fin (5 + n), ∀ x, encode (n := n) i x k = x j := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) j
  · obtain ⟨k, hk⟩ := slots i t
    refine ⟨Fin.castAdd n k, fun x => ?_⟩
    simp [encode, hk, t.isLt]
    rfl
  · exact ⟨Fin.natAdd 5 t, fun x => by simp [encode]⟩

private theorem count (a : ℕ → ℕ) :
    (∑ i : Fin 24, a (free i)) = 14 * a 0 + 9 * a 1 + a 2 := by
  rw [Fin.sum_univ_add (a := 14) (b := 10),
    Fin.sum_univ_add (a := 9) (b := 1)]
  have h₀ : ∀ i : Fin 14, free (Fin.castAdd 10 i) = 0 := by decide
  have h₁ : ∀ i : Fin 9, free (Fin.natAdd 14 (Fin.castAdd 1 i)) = 1 := by decide
  have h₂ : ∀ i : Fin 1, free (Fin.natAdd 14 (Fin.natAdd 9 i)) = 2 := by decide
  simp only [h₀, h₁, h₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, one_mul, add_assoc]

/-- Each pattern carries a code on its free positions and the entire suffix. -/
theorem recurrence (n : ℕ) : 14 * A n + 9 * A (1 + n) + A (2 + n) ≤ A (5 + n) := by
  classical
  choose S hS hcard using fun m => exists_indepSet_card_eq_indepNumber (strongPower G m)
  let D := (i : Fin 24) × ↥(S (free i + n))
  let f : D → Fin (5 + n) → ZMod 7 := fun z => encode z.1 z.2.val
  have unique : ∀ u v : D, (∀ k, f u k = f v k ∨ G.Adj (f u k) (f v k)) → u = v := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    change ∀ k, encode i x k = encode j y k ∨ G.Adj (encode i x k) (encode j y k) at h
    by_cases hij : i = j
    · subst j
      have hxy : x = y := by
        by_contra hn
        refine hS _ x hx y hy ⟨hn, fun t => ?_⟩
        obtain ⟨k, hk⟩ := copy_pos (n := n) i t
        simpa only [hk] using h k
      subst y
      rfl
    · obtain ⟨k, hi, hj, he⟩ := cross i j hij
      specialize h (Fin.castAdd n k)
      rw [const_pos i x k hi, const_pos j y k hj] at h
      exact (h.elim he.ne (fun ha => ha.2 he)).elim
  have inj : Function.Injective f := fun u v h =>
    unique u v (fun k => .inl (congrFun h k))
  have hind : IsIndepSet (strongPower G (5 + n)) (Finset.univ.image f) := by
    intro x hx y hy ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    exact ha.1 (congrArg f (unique u v ha.2))
  have h := card_le_indepNumber hind
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ] at h
  simp only [D, Fintype.card_sigma, Fintype.card_coe, hcard] at h
  change (∑ i : Fin 24, A (free i + n)) ≤ A (5 + n) at h
  rw [count (fun m => A (m + n)), zero_add] at h
  exact h

theorem fifth : 36 ≤ indepNumber (strongPower (cycleGraph 7)ᶜ 5) := by
  have h : 2 ≤ indepNumber G := by
    apply le_indepNumber_iff.mpr
    refine ⟨{0, 1}, ?_, by decide⟩
    simp [IsIndepSet, G, SimpleGraph.compl_adj, cycleGraph]
  have base (m : ℕ) : 2 ^ m ≤ A m :=
    (Nat.pow_le_pow_left h m).trans (pow_indepNumber_le_indepNumber_strongPower G m)
  exact (show 36 ≤ 14 * A 0 + 9 * A 1 + A 2 from by
    have := base 0
    have := base 1
    have := base 2
    omega).trans (recurrence 0)

private theorem growth {r : ℝ} (hr : 1 ≤ r) (hp : r ^ 5 ≤ 14 + 9 * r + r ^ 2)
    (m : ℕ) : r ^ m ≤ r ^ 4 * (A m : ℝ) := by
  have hr0 : 0 < r := by linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ 4
    · have ha : (1 : ℝ) ≤ A m := by
        exact_mod_cast (one_le_indepNumber (strongPower G m))
      exact (pow_le_pow_right₀ hr hm).trans (le_mul_of_one_le_right (by positivity) ha)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ m by omega)
    have recast : 14 * (A n : ℝ) + 9 * A (1 + n) + A (2 + n) ≤ (A (5 + n) : ℝ) := by
      exact_mod_cast recurrence n
    calc
      r ^ (5 + n) = r ^ 5 * r ^ n := pow_add _ _ _
      _ ≤ (14 + 9 * r + r ^ 2) * r ^ n := by gcongr
      _ = 14 * r ^ n + 9 * r ^ (1 + n) + r ^ (2 + n) := by rw [pow_add, pow_add r 2 n]; ring
      _ ≤ 14 * (r ^ 4 * A n) + 9 * (r ^ 4 * A (1 + n)) + r ^ 4 * A (2 + n) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih n (by omega)) (by norm_num))
          (mul_le_mul_of_nonneg_left (ih (1 + n) (by omega)) (by norm_num))) (ih (2 + n) (by omega))
      _ = r ^ 4 * (14 * A n + 9 * A (1 + n) + A (2 + n)) := by ring
      _ ≤ r ^ 4 * A (5 + n) := mul_le_mul_of_nonneg_left recast (by positivity)

theorem lower {r : ℝ} (hr : 1 ≤ r) (hp : r ^ 5 ≤ 14 + 9 * r + r ^ 2) :
    r ≤ shannonCapacity (cycleGraph 7)ᶜ := by
  have hr0 : 0 < r := by linarith
  by_contra! h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (r ^ 4)⁻¹ by positivity)
    ((div_lt_one hr0).mpr h)
  rw [div_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at hm
  have hm0 : m ≠ 0 := by
    intro hz
    subst m
    simp at hm
    exact (not_lt_of_ge (one_le_pow₀ hr)) hm
  have hu := indepNumber_strongPower_rpow_le_shannonCapacity G (Nat.pos_of_ne_zero hm0)
  rw [one_div] at hu
  have hpow := pow_le_pow_left₀ (by positivity) hu m
  rw [Real.rpow_inv_natCast_pow (by positivity) hm0] at hpow
  have hh := (growth hr hp m).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  exact (not_lt.mpr hh) hm

/-- Strict rational lower bound, using an intermediate rational below the root. -/
theorem numerical : (2055909902827 : ℝ) / 1000000000000 < shannonCapacity (cycleGraph 7)ᶜ := by
  exact lt_of_lt_of_le (b := (20559099028275 : ℝ) / 10000000000000)
    (by norm_num) (lower (by norm_num) (by norm_num))

run_cmd do
  for result in [``fifth, ``recurrence, ``lower, ``numerical] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on unexpected axioms {extra}"

end SevenComplement
