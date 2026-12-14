import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ConvexMinorant
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Algebra.BigOperators.Fin

/-! The finite product-law Harris decoupling used in the local deletion bound. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

section BernoulliCube

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Mass of a configuration of independent Bernoulli variables. -/
def bernoulliCubeMass (p : V → ℝ) (x : V → Bool) : ℝ :=
  ∏ i, if x i then p i else 1 - p i

/-- Expectation on the finite product Bernoulli cube. -/
def bernoulliCubeExpect (p : V → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  ∑ x, bernoulliCubeMass p x * f x

omit [DecidableEq V] in
theorem bernoulliCubeMass_nonneg (p : V → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (x : V → Bool) : 0 ≤ bernoulliCubeMass p x := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact hp₀ i
  · exact sub_nonneg.mpr (hp₁ i)

theorem bernoulliCubeMass_sum (p : V → ℝ) : ∑ x, bernoulliCubeMass p x = 1 := by
  unfold bernoulliCubeMass
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1-p i)]
  simp

private theorem expect_add (p : V → ℝ) (f g : (V → Bool) → ℝ) :
    bernoulliCubeExpect p (fun x => f x + g x) =
      bernoulliCubeExpect p f + bernoulliCubeExpect p g := by
  simp only [bernoulliCubeExpect, mul_add, Finset.sum_add_distrib]

private theorem expect_sub (p : V → ℝ) (f g : (V → Bool) → ℝ) :
    bernoulliCubeExpect p (fun x => f x - g x) =
      bernoulliCubeExpect p f - bernoulliCubeExpect p g := by
  simp only [bernoulliCubeExpect, mul_sub, Finset.sum_sub_distrib]

private theorem expect_mul_const (p : V → ℝ) (f : (V → Bool) → ℝ) (c : ℝ) :
    bernoulliCubeExpect p (fun x => f x * c) = bernoulliCubeExpect p f * c := by
  simp only [bernoulliCubeExpect, Finset.sum_mul, mul_assoc]

private theorem expect_const (p : V → ℝ) (c : ℝ) :
    bernoulliCubeExpect p (fun _ => c) = c := by
  unfold bernoulliCubeExpect
  rw [← Finset.sum_mul, bernoulliCubeMass_sum, one_mul]

omit [DecidableEq V] in
private theorem bernoulliCubeMass_modular (p : V → ℝ) (x y : V → Bool) :
    bernoulliCubeMass p x * bernoulliCubeMass p y =
      bernoulliCubeMass p (x ⊓ y) * bernoulliCubeMass p (x ⊔ y) := by
  unfold bernoulliCubeMass
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.inf_apply, Pi.sup_apply]
  have hh (a b : Bool) :
      (if a then p i else 1-p i) * (if b then p i else 1-p i) =
        (if a ⊓ b then p i else 1-p i) * (if a ⊔ b then p i else 1-p i) := by
    cases a <;> cases b <;> simp [mul_comm]
  exact hh (x i) (y i)

/-- Harris's inequality on the actual product weights, for real-valued
coordinatewise decreasing functions. Real signs are handled by translation. -/
theorem bernoulliCube_harris_antitone (p : V → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (f g : (V → Bool) → ℝ) (hf : Antitone f) (hg : Antitone g) :
    bernoulliCubeExpect p f * bernoulliCubeExpect p g ≤
      bernoulliCubeExpect p (fun x => f x * g x) := by
  let T : V → Bool := ⊤
  let f₀ := f T
  let g₀ := g T
  let f' (x : (V → Bool)ᵒᵈ) := f x - f₀
  let g' (x : (V → Bool)ᵒᵈ) := g x - g₀
  let μ (x : (V → Bool)ᵒᵈ) := bernoulliCubeMass p x
  have ht (x : (V → Bool)ᵒᵈ) : OrderDual.ofDual x ≤ T := le_top
  have hf' : 0 ≤ f' := fun x => sub_nonneg.mpr (hf (ht x))
  have hg' : 0 ≤ g' := fun x => sub_nonneg.mpr (hg (ht x))
  have hfm : Monotone f' := fun _ _ h => sub_le_sub_right (hf h) _
  have hgm : Monotone g' := fun _ _ h => sub_le_sub_right (hg h) _
  have hm (x y : (V → Bool)ᵒᵈ) : μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y) := by
    change bernoulliCubeMass p x * bernoulliCubeMass p y ≤
      bernoulliCubeMass p (x ⊔ y : V → Bool) * bernoulliCubeMass p (x ⊓ y : V → Bool)
    exact le_of_eq ((bernoulliCubeMass_modular p x y).trans (mul_comm _ _))
  have he := fkg (μ := μ) (f := f') (g := g')
    (bernoulliCubeMass_nonneg p hp₀ hp₁) hf' hg' hfm hgm hm
  change bernoulliCubeExpect p (fun x => f x-f₀) * bernoulliCubeExpect p (fun x => g x-g₀) ≤
    (∑ x, bernoulliCubeMass p x) * bernoulliCubeExpect p (fun x => (f x-f₀)*(g x-g₀)) at he
  have hh : (fun x => (f x-f₀)*(g x-g₀)) =
      fun x => (f x*g x - f x*g₀ - g x*f₀) + f₀*g₀ := by funext x; ring
  rw [bernoulliCubeMass_sum, one_mul, hh, expect_add] at he
  simp only [expect_sub, expect_mul_const, expect_const] at he
  linarith

/-- A row's cavity pool avoids the independent background. -/
def rowAvoidance (row : Finset V) (x : V → Bool) : ℕ :=
  if ∀ v ∈ row, x v = false then 1 else 0

private theorem rowAvoidance_le_one (row : Finset V) (x : V → Bool) : rowAvoidance row x ≤ 1 := by
  unfold rowAvoidance
  split_ifs <;> decide

theorem rowAvoidance_antitone (row : Finset V) : Antitone (rowAvoidance row) := by
  intro x y hxy
  unfold rowAvoidance
  by_cases hy : ∀ v ∈ row, y v = false
  · have hx v (hv : v ∈ row) : x v = false := by
      exact (show ∀ a b : Bool, a ≤ b → b = false → a = false by decide)
        (x v) (y v) (hxy v) (hy v hv)
    rw [ite_eq_left hy, ite_eq_left hx]
  · rw [ite_eq_right hy]
    exact Nat.zero_le _

/-- The exact probability of row avoidance. Empty cavity pools have mean one. -/
theorem rowAvoidance_mean (p : V → ℝ) (row : Finset V) :
    bernoulliCubeExpect p (fun x => (rowAvoidance row x : ℝ)) =
      ∏ v ∈ row, (1-p v) := by
  let a (i : V) (b : Bool) := if b then p i else 1-p i
  let b (i : V) (x : Bool) := if i ∈ row ∧ x = true then 0 else a i x
  have hf (x : V → Bool) : bernoulliCubeMass p x * (rowAvoidance row x : ℝ) =
      ∏ i, b i (x i) := by
    by_cases hx : ∀ v ∈ row, x v = false
    · rw [rowAvoidance, ite_eq_left hx, Nat.cast_one, mul_one]
      unfold bernoulliCubeMass
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ row
      · simp [b, a, hi, hx i hi]
      · simp [b, a, hi]
    · have hn : ∃ v ∈ row, x v = true := by
        by_contra! h
        exact hx (fun v hv => Bool.eq_false_iff.mpr (h v hv))
      obtain ⟨i, hi, hxi⟩ := hn
      rw [rowAvoidance, ite_eq_right hx, Nat.cast_zero, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [b, hi, hxi])).symm
  unfold bernoulliCubeExpect
  simp_rw [hf]
  rw [← Fintype.prod_sum b]
  calc
    _ = ∏ i : V, if i ∈ row then 1-p i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ row <;> simp [b, a, hi]
    _ = _ := by rw [← Finset.prod_filter]; simp

end BernoulliCube

section Decoupling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of the independent Bernoulli indicators represented on their own cube. -/
def bernoulliTrueCount {d : ℕ} (x : Fin d → Bool) : ℕ :=
  ∑ j, if x j then 1 else 0

/-- The number of row cavities that avoid the common background. -/
def rowAvoidanceCount {d : ℕ} (rows : Fin d → Finset V) (x : V → Bool) : ℕ :=
  ∑ j, rowAvoidance (rows j) x

private theorem rowAvoidanceCount_le {d : ℕ} (rows : Fin d → Finset V) (x : V → Bool) :
    rowAvoidanceCount rows x ≤ d := by
  have he : rowAvoidanceCount rows x ≤ ∑ _ : Fin d, (1 : ℕ) :=
    Finset.sum_le_sum fun i _ => rowAvoidance_le_one (rows i) x
  simpa using he

private theorem rowAvoidanceCount_antitone {d : ℕ} (rows : Fin d → Finset V) :
    Antitone (rowAvoidanceCount rows) :=
  fun _ _ h => Finset.sum_le_sum fun i _ => rowAvoidance_antitone (rows i) h

/-- Split the finite product expectation by the first Bernoulli coordinate. -/
theorem bernoulliCubeExpect_fin_succ {d : ℕ} (q : Fin (d+1) → ℝ)
    (f : (Fin (d+1) → Bool) → ℝ) :
    bernoulliCubeExpect q f =
      (1-q 0) * bernoulliCubeExpect (fun i : Fin d => q i.succ) (fun x => f (Fin.cons false x)) +
        q 0 * bernoulliCubeExpect (fun i : Fin d => q i.succ) (fun x => f (Fin.cons true x)) := by
  unfold bernoulliCubeExpect
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Bool)),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, bernoulliCubeMass, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ite_false, ite_true, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact add_comm _ _

private theorem independentCount_expect_succ {d : ℕ} (q : Fin (d+1) → ℝ) (f : ℕ → ℝ) :
    bernoulliCubeExpect q (fun x => f (bernoulliTrueCount x)) =
      (1-q 0) * bernoulliCubeExpect (fun i : Fin d => q i.succ) (fun x => f (bernoulliTrueCount x)) +
        q 0 * bernoulliCubeExpect (fun i : Fin d => q i.succ) (fun x => f (bernoulliTrueCount x + 1)) := by
  rw [bernoulliCubeExpect_fin_succ]
  simp only [bernoulliTrueCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ite_false, ite_true, zero_add, Nat.add_comm 1]

/-- Discrete-convex functions of the overlapping row-avoidance count have
larger expectation than when each indicator is replaced by an independent
Bernoulli with its actual marginal. This is the replacement step in Lemma 3. -/
theorem rowAvoidanceCount_decouple (p : V → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    {d : ℕ} (rows : Fin d → Finset V) (f : ℕ → ℝ)
    (hconv : MonotoneOn (fun u => f (u+1) - f u) (Set.Iio d)) :
    bernoulliCubeExpect (fun j => ∏ v ∈ rows j, (1-p v))
        (fun x => f (bernoulliTrueCount x)) ≤
      bernoulliCubeExpect p (fun x => f (rowAvoidanceCount rows x)) := by
  induction d generalizing f with
  | zero =>
    have h₁ : (fun x : Fin 0 → Bool => f (bernoulliTrueCount x)) = fun _ => f 0 := by
      funext x
      simp [bernoulliTrueCount]
    have h₂ : (fun x => f (rowAvoidanceCount rows x)) = fun _ => f 0 := by
      funext x
      simp [rowAvoidanceCount]
    rw [h₁, h₂, expect_const, expect_const]
  | succ d ih =>
    let q (j : Fin (d+1)) := ∏ v ∈ rows j, (1-p v)
    let R (j : Fin d) := rows j.succ
    let T := rowAvoidanceCount R
    let H := rowAvoidance (rows 0)
    have hq₀ : 0 ≤ q 0 := Finset.prod_nonneg fun v _ => sub_nonneg.mpr (hp₁ v)
    have hq₁ : q 0 ≤ 1 := Finset.prod_le_one₀
      (fun v _ => sub_nonneg.mpr (hp₁ v)) (fun v _ => by linarith [hp₀ v])
    have hhead : bernoulliCubeExpect p (fun x => (H x : ℝ)) = q 0 :=
      rowAvoidance_mean p (rows 0)
    have hT (x : V → Bool) : T x < d+1 := Nat.lt_succ_of_le (rowAvoidanceCount_le R x)
    let Δ (r : ℕ) := f (r+1)-f r
    have hha : Antitone (fun x => (H x : ℝ)) := fun _ _ h => by
      dsimp [H]
      exact_mod_cast (rowAvoidance_antitone (rows 0) h)
    have hta : Antitone (fun x => Δ (T x)) :=
      fun x y h => hconv (hT y) (hT x) (rowAvoidanceCount_antitone R h)
    have hcov := bernoulliCube_harris_antitone p hp₀ hp₁ (fun x => (H x : ℝ))
      (fun x => Δ (T x)) hha hta
    rw [hhead] at hcov
    have hsplit : bernoulliCubeExpect p (fun x => f (rowAvoidanceCount rows x)) =
        bernoulliCubeExpect p (fun x => f (T x)) +
          bernoulliCubeExpect p (fun x => (H x : ℝ) * Δ (T x)) := by
      rw [← expect_add]
      congr 1
      funext x
      have hx : rowAvoidanceCount rows x = H x + T x := Fin.sum_univ_succ _
      have hcase : H x = 0 ∨ H x = 1 := by
        have hb : H x ≤ 1 := rowAvoidance_le_one (rows 0) x
        omega
      rw [hx]
      rcases hcase with hz | hz
      · simp [hz]
      · simp [hz, Δ, Nat.add_comm]
    have hconv₀ : MonotoneOn Δ (Set.Iio d) :=
      hconv.mono (Set.Iio_subset_Iio (Nat.le_succ d))
    have hconv₁ : MonotoneOn (fun u => f (u+1+1) - f (u+1)) (Set.Iio d) := by
      intro u hu v hv huv
      exact hconv (Nat.succ_lt_succ hu) (Nat.succ_lt_succ hv) (Nat.succ_le_succ huv)
    have h₀ := ih R f hconv₀
    have h₁ := ih R (fun u => f (u+1)) hconv₁
    change bernoulliCubeExpect q (fun x => f (bernoulliTrueCount x)) ≤ _
    rw [independentCount_expect_succ]
    calc
      _ ≤ (1-q 0) * bernoulliCubeExpect p (fun x => f (T x)) +
          q 0 * bernoulliCubeExpect p (fun x => f (T x+1)) :=
        add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq₁))
          (mul_le_mul_of_nonneg_left h₁ hq₀)
      _ = bernoulliCubeExpect p (fun x => f (T x)) +
          q 0 * bernoulliCubeExpect p (fun x => Δ (T x)) := by
        dsimp [Δ]
        rw [expect_sub]
        ring
      _ ≤ _ := by rw [hsplit]; exact add_le_add_right hcov _

end Decoupling

section RunningMaximum

open MeasureTheory

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

/-- Lemma 3 on the actual overlapping cavity pools and their independent
Bernoulli copies. The event definition includes the zero partial sum. -/
theorem runningMaximumMinorant_harris
    (μ : Measure Ω) [IsProbabilityMeasure μ] (increments : ℕ → Ω → ℝ)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {d D : ℕ} (hd : d ≤ D) (rows : Fin d → Finset V) (i : V)
    (hi : ∀ j, i ∈ rows j) (t : ℝ) :
    let w : ℕ → ℝ := fun u => μ.real {ω | ∀ r ≤ u, (∑ j ∈ Finset.range r, increments j ω) ≤ t}
    let f := convexMinorant D w
    AntitoneOn f (Set.Iic D) ∧
      MonotoneOn (fun u => f (u+1) - f u) (Set.Iio D) ∧
      (∀ u ≤ D, w u / ((D : ℝ) + 1) ≤ f u ∧ f u ≤ w u) ∧
      bernoulliCubeExpect (fun j => (1-ρ) ^ ((rows j).card-1))
          (fun x => f (bernoulliTrueCount x)) ≤
        bernoulliCubeExpect (fun _ => ρ)
          (fun x => f (rowAvoidanceCount (fun j => (rows j).erase i) x)) := by
  dsimp only
  obtain ⟨hdc, hcv, hsand⟩ := runningMaximumMinorant_properties μ increments D t
  refine ⟨hdc,hcv,hsand,?_⟩
  have hh := rowAvoidanceCount_decouple (fun _ : V => ρ) (fun _ => hρ₀) (fun _ => hρ₁)
    (fun j => (rows j).erase i) _ (hcv.mono (Set.Iio_subset_Iio hd))
  have hrow (j : Fin d) := Finset.card_erase_of_mem (hi j)
  simpa [hrow] using hh

end RunningMaximum

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
