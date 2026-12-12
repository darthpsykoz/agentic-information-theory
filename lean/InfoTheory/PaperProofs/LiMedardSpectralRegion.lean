import InfoTheory.PaperProofs.LiMedardQuadratic
import Mathlib.Analysis.MeanInequalities

/-!
# The frozen Li–Médard `Statement` on an explicit `(α, q)` region, for all `n`

Write `ρ = 1 - 2α`, `p = α`, `b = 1 - α`. We prove, for the exact objects of
`InfoTheory.Problems.LiMedardConjecture` (all `n ≥ 1`, all balanced Boolean `f`):

* `statement_on_region` — if `1 < q ≤ 2`, `0 < α < 1/2` and
  `ρ (q - 1) α^(q-2) ≤ q ((1-α)^(q-1) - α^(q-1))`
  (equivalently `q (x^(q-1) - 1) ≥ (q - 1)(x - 1)` with `x = (1-α)/α`), then
  `2^{-n} Σ_y (T_ρ f)(y)^q ≤ (α^q + (1-α)^q)/2`.

This is the one-sided region of the "Bregman–Fourier coupling" attempt of 2026-12-06
(e.g. `ρ ≤ 3/5` at `q = 3/2`). The proof here is Fourier-free:

1. (pointwise, weighted AM–GM) for `s > 0`, `t ≥ 0`, `1 < q ≤ 2`:
   `t^q ≤ s^q + q s^(q-1) (t-s) + (q-1) s^(q-2) (t-s)^2`
   (`(t/s)^q = ((t/s)^2)^(q-1) (t/s)^(2-q) ≤ (q-1)(t/s)^2 + (2-q)(t/s)`);
2. (spectral, by induction on `n`) for `0 ≤ ρ ≤ 1` and real `g` with `Σ g = 0`:
   `Σ (T_ρ g)^2 ≤ ρ Σ g T_ρ g` and `Σ g T_ρ g ≤ ρ Σ g^2`
   (Walsh eigenvalues `ρ^{2k} ≤ ρ^{k+1}` and `ρ^k ≤ ρ` for `k ≥ 1`);
3. couple `t = T_ρ f(y)` with `s = α + ρ f(y) ∈ {α, 1-α}` and sum.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LiMedardSpectralRegion

open InfoTheory.Problems.LiMedardConjecture
open InfoTheory.PaperProofs.LiMedardQuadratic

/-! ### Coordinate splitting -/

theorem N_zero (α : ℝ) (g : (Fin 0 → Bool) → ℝ) (y : Fin 0 → Bool) : N 0 α g y = g y := by
  unfold N K
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1; exact Subsingleton.elim _ _

/-- Sum part of a function on `{0,1}^{n+1}` w.r.t. the first coordinate. -/
def sumPart {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => g (Fin.cons true x) + g (Fin.cons false x)

/-- Difference part of a function on `{0,1}^{n+1}` w.r.t. the first coordinate. -/
def diffPart {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => g (Fin.cons true x) - g (Fin.cons false x)

theorem N_cons_true {n : ℕ} (α : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) (y : Fin n → Bool) :
    N (n + 1) α g (Fin.cons true y) =
      (N n α (sumPart g) y + (1 - 2 * α) * N n α (diffPart g) y) / 2 := by
  have hS : N n α (sumPart g) y =
      N n α (fun x => g (Fin.cons true x)) y + N n α (fun x => g (Fin.cons false x)) y :=
    N_add α (fun x => g (Fin.cons true x)) (fun x => g (Fin.cons false x)) y
  have hD : N n α (diffPart g) y =
      N n α (fun x => g (Fin.cons true x)) y - N n α (fun x => g (Fin.cons false x)) y :=
    N_sub α (fun x => g (Fin.cons true x)) (fun x => g (Fin.cons false x)) y
  rw [N_cons, hS, hD]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem N_cons_false {n : ℕ} (α : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) (y : Fin n → Bool) :
    N (n + 1) α g (Fin.cons false y) =
      (N n α (sumPart g) y - (1 - 2 * α) * N n α (diffPart g) y) / 2 := by
  have hS : N n α (sumPart g) y =
      N n α (fun x => g (Fin.cons true x)) y + N n α (fun x => g (Fin.cons false x)) y :=
    N_add α (fun x => g (Fin.cons true x)) (fun x => g (Fin.cons false x)) y
  have hD : N n α (diffPart g) y =
      N n α (fun x => g (Fin.cons true x)) y - N n α (fun x => g (Fin.cons false x)) y :=
    N_sub α (fun x => g (Fin.cons true x)) (fun x => g (Fin.cons false x)) y
  rw [N_cons, hS, hD]
  simp only [Fintype.sum_bool, Bool.true_eq_false, ite_true, ite_false]
  ring

theorem sum_split {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, g x = ∑ x, sumPart g x := by
  rw [sum_cons_split, Fintype.sum_bool, ← Finset.sum_add_distrib]; rfl

theorem sum_sq_split {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, (g x) ^ 2 = (∑ x, (sumPart g x) ^ 2) / 2 + (∑ x, (diffPart g x) ^ 2) / 2 := by
  rw [sum_cons_split, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.sum_div,
    Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [sumPart, diffPart]; ring

theorem sum_NN_split {n : ℕ} (α : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ y, (N (n + 1) α g y) ^ 2 =
      (∑ y, (N n α (sumPart g) y) ^ 2) / 2 +
        (1 - 2 * α) ^ 2 * (∑ y, (N n α (diffPart g) y) ^ 2) / 2 := by
  rw [sum_cons_split, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.sum_div,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [N_cons_true, N_cons_false]; ring

theorem sum_gN_split {n : ℕ} (α : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ y, g y * N (n + 1) α g y =
      (∑ y, sumPart g y * N n α (sumPart g) y) / 2 +
        (1 - 2 * α) * (∑ y, diffPart g y * N n α (diffPart g) y) / 2 := by
  rw [sum_cons_split, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.sum_div,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [N_cons_true, N_cons_false]; simp only [sumPart, diffPart]; ring

theorem sum_N_split {n : ℕ} (α : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ y, N (n + 1) α g y = ∑ y, N n α (sumPart g) y := by
  rw [sum_cons_split, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [N_cons_true, N_cons_false]; ring

/-! ### Spectral inequalities, by induction on `n` -/

/-- The noise operator preserves sums (it is doubly stochastic). -/
theorem sum_N (α : ℝ) : ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ), ∑ y, N n α g y = ∑ x, g x := by
  intro n
  induction n with
  | zero => intro g; simp only [N_zero]
  | succ n ih => intro g; rw [sum_N_split, ih, ← sum_split]

/-- Positivity: `Σ g T_ρ g ≥ 0` for `0 ≤ ρ`. -/
theorem gN_nonneg (α : ℝ) (hρ0 : 0 ≤ 1 - 2 * α) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ), 0 ≤ ∑ y, g y * N n α g y := by
  intro n
  induction n with
  | zero => intro g; simp only [N_zero]; exact Finset.sum_nonneg (fun y _ => mul_self_nonneg _)
  | succ n ih =>
    intro g
    rw [sum_gN_split]
    have h1 := ih (sumPart g)
    have h2 := ih (diffPart g)
    have h3 := mul_nonneg hρ0 h2
    linarith

/-- Contraction: `Σ g T_ρ g ≤ Σ g^2` for `0 ≤ ρ ≤ 1`. -/
theorem gN_le_sq (α : ℝ) (hρ0 : 0 ≤ 1 - 2 * α) (hρ1 : 1 - 2 * α ≤ 1) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ), ∑ y, g y * N n α g y ≤ ∑ x, (g x) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro g; simp only [N_zero]
    exact le_of_eq (Finset.sum_congr rfl (fun y _ => by ring))
  | succ n ih =>
    intro g
    rw [sum_gN_split, sum_sq_split]
    have h1 := ih (sumPart g)
    have h2 := ih (diffPart g)
    have h4 := gN_nonneg α hρ0 n (diffPart g)
    have h5 : 0 ≤ ∑ x, (diffPart g x) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ0]

/-- `Σ (T_ρ g)^2 ≤ Σ g T_ρ g` for `0 ≤ ρ ≤ 1` (eigenvalues `ρ^{2k} ≤ ρ^k`). -/
theorem NN_le_gN (α : ℝ) (hρ0 : 0 ≤ 1 - 2 * α) (hρ1 : 1 - 2 * α ≤ 1) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ), ∑ y, (N n α g y) ^ 2 ≤ ∑ y, g y * N n α g y := by
  intro n
  induction n with
  | zero =>
    intro g; simp only [N_zero]
    exact le_of_eq (Finset.sum_congr rfl (fun y _ => by ring))
  | succ n ih =>
    intro g
    rw [sum_NN_split, sum_gN_split]
    have h1 := ih (sumPart g)
    have h2 := ih (diffPart g)
    have h4 := gN_nonneg α hρ0 n (diffPart g)
    set ρ := 1 - 2 * α
    have hρρ : ρ ^ 2 ≤ ρ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ), mul_le_mul_of_nonneg_right hρρ h4]

/-- For mean-zero `g`: `Σ g T_ρ g ≤ ρ Σ g^2` (eigenvalues `ρ^k ≤ ρ`, `k ≥ 1`). -/
theorem gN_le_rho_sq (α : ℝ) (hρ0 : 0 ≤ 1 - 2 * α) (hρ1 : 1 - 2 * α ≤ 1) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ), ∑ x, g x = 0 →
      ∑ y, g y * N n α g y ≤ (1 - 2 * α) * ∑ x, (g x) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [Fintype.sum_unique] at hg
    simp only [N_zero, Fintype.sum_unique, hg]
    simp
  | succ n ih =>
    intro g hg
    rw [sum_split] at hg
    rw [sum_gN_split, sum_sq_split]
    have h1 := ih (sumPart g) hg
    have h2 := gN_le_sq α hρ0 hρ1 n (diffPart g)
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ0]

/-- For mean-zero `g`: `Σ (T_ρ g)^2 ≤ ρ Σ g T_ρ g` (eigenvalues `ρ^{2k} ≤ ρ^{k+1}`, `k ≥ 1`). -/
theorem NN_le_rho_gN (α : ℝ) (hρ0 : 0 ≤ 1 - 2 * α) (hρ1 : 1 - 2 * α ≤ 1) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ), ∑ x, g x = 0 →
      ∑ y, (N n α g y) ^ 2 ≤ (1 - 2 * α) * ∑ y, g y * N n α g y := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [Fintype.sum_unique] at hg
    simp only [N_zero, Fintype.sum_unique, hg]
    simp
  | succ n ih =>
    intro g hg
    rw [sum_split] at hg
    rw [sum_NN_split, sum_gN_split]
    have h1 := ih (sumPart g) hg
    have h2 := NN_le_gN α hρ0 hρ1 n (diffPart g)
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 - 2 * α))]

/-! ### Pointwise weighted AM–GM bound -/

/-- For `s > 0`, `t ≥ 0`, `1 < q ≤ 2`:
`t^q ≤ s^q + q s^(q-1) (t-s) + (q-1) s^(q-2) (t-s)^2`. -/
theorem rpow_le_quadratic {q s t : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (hs : 0 < s) (ht : 0 ≤ t) :
    t ^ q ≤ s ^ q + q * s ^ (q - 1) * (t - s) + (q - 1) * s ^ (q - 2) * (t - s) ^ 2 := by
  set a := s ^ (q - 2) with ha
  have hsq : s ^ q = a * s ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_add hs]; norm_num
  have hsq1 : s ^ (q - 1) = a * s := by
    rw [ha, ← Real.rpow_add_one hs.ne']; ring_nf
  have hapos : 0 < a := Real.rpow_pos_of_pos hs _
  set r := t / s with hr
  have hr0 : 0 ≤ r := div_nonneg ht hs.le
  -- weighted AM–GM on `r^2` and `r` with weights `q-1`, `2-q`
  have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := q - 1) (w₂ := 2 - q)
    (p₁ := r * r) (p₂ := r) (by linarith) (by linarith) (mul_nonneg hr0 hr0) hr0 (by ring)
  have hlhs : (r * r) ^ (q - 1) * r ^ (2 - q) = r ^ q := by
    rw [Real.mul_rpow hr0 hr0, ← Real.rpow_add' hr0 (by linarith),
      ← Real.rpow_add' hr0 (by linarith)]
    ring_nf
  rw [hlhs] at amgm
  have htq : t ^ q = s ^ q * r ^ q := by
    rw [← Real.mul_rpow hs.le hr0, hr, mul_div_cancel₀ _ hs.ne']
  have hsq_pos : 0 < s ^ q := Real.rpow_pos_of_pos hs _
  have key : t ^ q ≤ s ^ q * ((q - 1) * (r * r) + (2 - q) * r) := by
    rw [htq]; exact mul_le_mul_of_nonneg_left amgm hsq_pos.le
  have e : s ^ q * ((q - 1) * (r * r) + (2 - q) * r) =
      s ^ q + q * s ^ (q - 1) * (t - s) + (q - 1) * s ^ (q - 2) * (t - s) ^ 2 := by
    rw [← ha, hsq1, hsq, hr]
    field_simp
    ring
  linarith

/-! ### The region theorem -/

theorem N_nonneg {n : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ x, 0 ≤ g x) (y : Fin n → Bool) : 0 ≤ N n α g y := by
  unfold N K
  refine Finset.sum_nonneg (fun x _ => mul_nonneg (Finset.prod_nonneg (fun i _ => ?_)) (hg x))
  split_ifs <;> linarith

/-- **The frozen Li–Médard `Statement` on the region
`ρ (q-1) α^(q-2) ≤ q ((1-α)^(q-1) - α^(q-1))`, `ρ = 1 - 2α`, for every `n ≥ 1` and every
balanced Boolean `f`.** -/
theorem statement_on_region (n : ℕ) (α q : ℝ) (_hn : 1 ≤ n) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hreg : (1 - 2 * α) * (q - 1) * α ^ (q - 2) ≤ q * ((1 - α) ^ (q - 1) - α ^ (q - 1)))
    (f : (Fin n → Bool) → Bool)
    (hbal : 2 * (Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card = 2 ^ n) :
    ((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ y : Fin n → Bool, (noiseOp n α f y) ^ q ≤
      (α ^ q + (1 - α) ^ q) / 2 := by
  simp only [noiseOp_eq_N]
  set ρ := 1 - 2 * α with hρdef
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  set φ : (Fin n → Bool) → ℝ := fun x => if f x then 1 else 0 with hφ
  set t : (Fin n → Bool) → ℝ := fun y => N n α φ y with ht
  set H : ℝ := (2 : ℝ) ^ n / 2 with hH
  -- constants
  set P := α ^ q
  set Bq := (1 - α) ^ q
  set P1 := α ^ (q - 1)
  set D := (1 - α) ^ (q - 1) - α ^ (q - 1) with hD
  set C := (q - 1) * α ^ (q - 2) with hC
  have hC0 : 0 ≤ C := mul_nonneg (by linarith) (Real.rpow_pos_of_pos hα0 _).le
  -- basic sums
  have hφsum : ∑ x, φ x = H := by
    rw [hφ, Finset.sum_boole]
    have : ((Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card : ℝ) * 2 =
        (2 : ℝ) ^ n := by exact_mod_cast (by rw [mul_comm]; exact hbal)
    rw [hH]; linarith
  have htsum : ∑ y, t y = H := by rw [ht, sum_N, hφsum]
  have hφsq : ∀ x, φ x * φ x = φ x := by
    intro x; rw [hφ]; dsimp only; split_ifs <;> norm_num
  have ht0 : ∀ y, 0 ≤ t y := fun y =>
    N_nonneg hα0.le (by linarith) φ (fun x => by rw [hφ]; dsimp only; split_ifs <;> norm_num) y
  -- centred function
  set ψ : (Fin n → Bool) → ℝ := fun x => φ x - 1 / 2 with hψ
  have hψsum : ∑ x, ψ x = 0 := by
    rw [hψ, Finset.sum_sub_distrib, hφsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, hH, nsmul_eq_mul]
    push_cast; ring
  have hNψ : ∀ y, N n α ψ y = t y - 1 / 2 := by
    intro y
    have := N_sub α φ (fun _ => (1 : ℝ) / 2) y
    rw [hψ, this, ht]
    have hc : N n α (fun _ => (1 : ℝ) / 2) y = 1 / 2 := by
      -- direct: kernel row sums to one
      unfold N
      rw [← Finset.sum_mul]
      have hK : ∑ x : Fin n → Bool, K n α x y = 1 := by
        have := sum_N α n (fun x => if x = y then (1 : ℝ) else 0)
        unfold N at this
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          ] at this
        -- `this : Σ_y' K y y' = 1`; use symmetry of the kernel
        rw [← this]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        unfold K
        refine Finset.prod_congr rfl (fun i _ => ?_)
        by_cases h : x i = y i
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hK, one_mul]
    rw [hc]
  -- spectral facts in terms of `t`, `φ`
  set E := ∑ y, φ y * t y with hE
  set Q2 := ∑ y, (t y) ^ 2 with hQ2
  have hA := NN_le_rho_gN α hρ0 hρ1 n ψ hψsum
  have hB := gN_le_rho_sq α hρ0 hρ1 n ψ hψsum
  simp only [hNψ] at hA hB
  have hψψ : ∑ x, (ψ x) ^ 2 = H / 2 := by
    have : ∀ x, (ψ x) ^ 2 = 1 / 4 := by
      intro x; rw [hψ]; dsimp only; rw [hφ]; dsimp only; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, hH]
    push_cast; ring
  have hcross : ∑ y, ψ y * (t y - 1 / 2) = E - H / 2 := by
    have : ∀ y, ψ y * (t y - 1 / 2) = φ y * t y - t y / 2 - φ y / 2 + 1 / 4 := by
      intro y; rw [hψ]; ring
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, htsum, hφsum, ← hE,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, hH]
    push_cast; ring
  have hsqc : ∑ y, (t y - 1 / 2) ^ 2 = Q2 - H / 2 := by
    have : ∀ y, (t y - 1 / 2) ^ 2 = (t y) ^ 2 - t y + 1 / 4 := by intro y; ring
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      htsum, ← hQ2, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, hH]
    push_cast; ring
  rw [hcross, hsqc] at hA
  rw [hcross, hψψ] at hB
  -- pointwise coupling bound
  set K0 := P - q * P1 * α + C * α ^ 2
  set K1 := (Bq - P) - q * P1 * ρ - q * D * α - q * D * ρ + C * ρ ^ 2 + 2 * C * α * ρ
  set K2 := q * P1 - 2 * C * α
  set K3 := q * D - 2 * C * ρ
  have hpt : ∀ y, (t y) ^ q ≤ K0 + K1 * φ y + K2 * t y + K3 * (φ y * t y) + C * (t y) ^ 2 := by
    intro y
    by_cases hfy : f y
    · have hφy : φ y = 1 := by simp [hφ, hfy]
      have hb : 0 < 1 - α := by linarith
      have h := rpow_le_quadratic (s := 1 - α) (t := t y) hq1 hq2 hb (ht0 y)
      have hmono : (1 - α) ^ (q - 2) ≤ α ^ (q - 2) :=
        Real.rpow_le_rpow_of_nonpos hα0 (by linarith) (by linarith)
      have hq1' : 0 ≤ q - 1 := by linarith
      have h2 : (q - 1) * (1 - α) ^ (q - 2) * (t y - (1 - α)) ^ 2 ≤
          C * (t y - (1 - α)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hq1') (sq_nonneg _)
      rw [hφy]
      have e : K0 + K1 * 1 + K2 * t y + K3 * (1 * t y) + C * (t y) ^ 2 =
          Bq + q * (1 - α) ^ (q - 1) * (t y - (1 - α)) + C * (t y - (1 - α)) ^ 2 := by
        simp only [K0, K1, K2, K3, hD, hρdef]; ring
      linarith
    · have hφy : φ y = 0 := by simp [hφ, hfy]
      have h := rpow_le_quadratic (s := α) (t := t y) hq1 hq2 hα0 (ht0 y)
      rw [hφy]
      have e : K0 + K1 * 0 + K2 * t y + K3 * (0 * t y) + C * (t y) ^ 2 =
          P + q * P1 * (t y - α) + C * (t y - α) ^ 2 := by
        simp only [K0, K2]; ring
      linarith
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpt y)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, hφsum, htsum, ← hE, ← hQ2] at hsum
  have h2n : ((2 ^ n : ℕ) : ℝ) = 2 * H := by rw [hH]; push_cast; ring
  rw [h2n] at hsum
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  have h2H : (2 : ℝ) ^ n = 2 * H := by rw [hH]; ring
  rw [h2H]
  -- final algebra
  have hreg' : 0 ≤ q * D - C * ρ := by
    have : ρ * (q - 1) * α ^ (q - 2) = C * ρ := by rw [hC]; ring
    linarith
  have hgap : 0 ≤ ρ * (H / 2) - (E - H / 2) := by linarith
  have k1 := mul_nonneg hgap hreg'
  have k2 : 0 ≤ C * (ρ * (E - H / 2) - (Q2 - H / 2)) := mul_nonneg hC0 (by linarith)
  have hαρ : α = (1 - ρ) / 2 := by rw [hρdef]; ring
  have e : 2 * H * K0 + K1 * H + K2 * H + K3 * E + C * Q2 =
      (P + Bq) / 2 * (2 * H) - (ρ * (H / 2) - (E - H / 2)) * (q * D - C * ρ)
        - C * (ρ * (E - H / 2) - (Q2 - H / 2)) := by
    simp only [K0, K1, K2, K3]
    rw [hαρ]; ring
  linarith

/-- Example instance: the frozen `Statement` at `q = 3/2` for every `α ∈ [1/5, 1/2)`
(i.e. `ρ ≤ 3/5`), all `n ≥ 1`, all balanced `f`. -/
theorem statement_q_three_halves (n : ℕ) (α : ℝ) (hn : 1 ≤ n) (hα0 : 1 / 5 ≤ α)
    (hα1 : α < 1 / 2) (f : (Fin n → Bool) → Bool)
    (hbal : 2 * (Finset.univ.filter (fun x : Fin n → Bool => f x = true)).card = 2 ^ n) :
    ((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ y : Fin n → Bool, (noiseOp n α f y) ^ (3 / 2 : ℝ) ≤
      (α ^ (3 / 2 : ℝ) + (1 - α) ^ (3 / 2 : ℝ)) / 2 := by
  have hαpos : 0 < α := by linarith
  refine statement_on_region n α (3 / 2) hn hαpos hα1 (by norm_num) (by norm_num) ?_ f hbal
  -- region condition at q = 3/2:  3 √(α(1-α)) ≥ 1 + α  ⇔  (√b - √p)(√b - 2√p) ≤ 0
  have hb : 0 < 1 - α := by linarith
  set a := Real.sqrt α with ha
  set c := Real.sqrt (1 - α) with hc
  have ha0 : 0 < a := Real.sqrt_pos.mpr hαpos
  have hc0 : 0 < c := Real.sqrt_pos.mpr hb
  have haa : a * a = α := Real.mul_self_sqrt hαpos.le
  have hcc : c * c = 1 - α := Real.mul_self_sqrt hb.le
  have e1 : α ^ ((3 / 2 : ℝ) - 2) = 1 / a := by
    rw [show (3 / 2 : ℝ) - 2 = -(1 / 2) by norm_num, Real.rpow_neg hαpos.le, ← Real.sqrt_eq_rpow,
      one_div]
  have e2 : α ^ ((3 / 2 : ℝ) - 1) = a := by
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have e3 : (1 - α) ^ ((3 / 2 : ℝ) - 1) = c := by
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [e1, e2, e3]
  -- goal: (1 - 2α) * (1/2) * (1/a) ≤ (3/2) * (c - a)
  have hac : a ≤ c := Real.sqrt_le_sqrt (by linarith)
  have hc2a : c ≤ 2 * a := by nlinarith
  have hkey : 1 - 2 * α ≤ 3 * a * (c - a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hc2a)]
  have e4 : (1 - 2 * α) * (3 / 2 - 1) * (1 / a) = (1 - 2 * α) / (2 * a) := by
    field_simp
    ring
  rw [e4, div_le_iff₀ (by positivity)]
  nlinarith

run_cmd do
  for result in #[``sum_N, ``gN_nonneg, ``gN_le_sq, ``NN_le_gN, ``gN_le_rho_sq, ``NN_le_rho_gN,
      ``rpow_le_quadratic, ``statement_on_region, ``statement_q_three_halves] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LiMedardSpectralRegion
