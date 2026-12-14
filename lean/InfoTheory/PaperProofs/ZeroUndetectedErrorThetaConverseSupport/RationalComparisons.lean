import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ComputableBrackets

/-! Exact rational comparisons for the positive primal and dual objectives of the theta SDP. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The product of the entry denominators is a positive common denominator. -/
def transitionDenominator (q : X → Y → ℚ) : ℕ := ∏ i : X × Y, (q i.1 i.2).den

/-- Numerators with respect to `transitionDenominator`, for nonnegative entries. -/
def transitionNumerator (q : X → Y → ℚ) (x : X) (y : Y) : ℕ :=
  (q x y).num.toNat * (transitionDenominator q / (q x y).den)

theorem transitionDenominator_pos (q : X → Y → ℚ) : 0 < transitionDenominator q :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

theorem transitionNumerator_spec (q : X → Y → ℚ) (x : X) (y : Y) (hq : 0 ≤ q x y) :
    (q x y : ℝ) * (transitionDenominator q : ℝ) = (transitionNumerator q x y : ℝ) := by
  have hd : (q x y).den ∣ transitionDenominator q :=
    Finset.dvd_prod_of_mem (fun i : X × Y => (q i.1 i.2).den) (Finset.mem_univ (x, y))
  have hn : 0 ≤ (q x y).num := Rat.num_nonneg.mpr hq
  have he : ((q x y).den : ℝ) * ((transitionDenominator q / (q x y).den : ℕ) : ℝ) =
      (transitionDenominator q : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  have hn' : ((q x y).num.toNat : ℝ) = ((q x y).num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  rw [transitionNumerator, Nat.cast_mul, hn', Rat.cast_def, ← he]
  field_simp [show ((q x y).den : ℝ) ≠ 0 by exact_mod_cast (Rat.den_pos (q x y)).ne']

private theorem product_rpow_rational_clear (q : X → Y → ℚ) (x : X)
    (hq : ∀ y, 0 ≤ q x y) (b : Y → ℚ) (hb : ∀ y, 0 ≤ b y) :
    (∏ y, (b y : ℝ) ^ (q x y : ℝ)) ^ transitionDenominator q =
      ((∏ y, b y ^ transitionNumerator q x y : ℚ) : ℝ) := by
  rw [← Finset.prod_pow, Rat.cast_prod]
  apply Finset.prod_congr rfl
  intro y _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast hb y),
    transitionNumerator_spec q x y (hq y), Real.rpow_natCast, Rat.cast_pow]

/-- The exact rational comparison used to bound a nonnegative geometric mean. -/
theorem rowGeom_ge_iff_rational (W : DMC X Y) (q : X → Y → ℚ)
    (hq : ∀ x y, (q x y : ℝ) = W.trans x y) (w : Supp W → ℝ) (x : X)
    (b : Y → ℚ) (hb : ∀ y, (b y : ℝ) = supportWeight W w x y)
    (hw : ∀ p, 0 < w p) (a : ℚ) (ha : 0 ≤ a) :
    (a : ℝ) ≤ rowGeom W w x ↔
      a ^ transitionDenominator q ≤ ∏ y, b y ^ transitionNumerator q x y := by
  have hb₀ (y : Y) : 0 ≤ b y := by exact_mod_cast (hb y ▸ (supportWeight_pos hw x y).le)
  have hq₀ (y : Y) : 0 ≤ q x y := by exact_mod_cast (hq x y ▸ W.nonneg x y)
  have hprod := product_rpow_rational_clear q x hq₀ b hb₀
  simp only [hq, hb] at hprod
  change rowGeom W w x ^ transitionDenominator q = _ at hprod
  rw [← Real.rpow_le_rpow_iff (by exact_mod_cast ha) (rowGeom_pos W hw x).le
      (show 0 < (transitionDenominator q : ℝ) by exact_mod_cast transitionDenominator_pos q),
    Real.rpow_natCast, Real.rpow_natCast, hprod, ← Rat.cast_pow, Rat.cast_le]

/-- Logarithmic comparisons with a rational value reduce to exact natural and integer powers. -/
theorem log2_rational_ge_iff (a t : ℚ) (ha : 0 < a) :
    (t : ℝ) ≤ log2 (a : ℝ) ↔ (2 : ℚ) ^ t.num ≤ a ^ t.den := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd : 0 < (t.den : ℝ) := by exact_mod_cast Rat.den_pos t
  have hnum : (t : ℝ) * t.den = t.num := by rw [Rat.cast_def, div_mul_cancel₀ _ hd.ne']
  have hlog : (2 : ℝ) ^ log2 (a : ℝ) = (a : ℝ) := by
    rw [log2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.exp_log ha']
  have hmono := Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)
  rw [← hmono.le_iff_le, hlog, ← Real.rpow_le_rpow_iff
    (Real.rpow_pos_of_pos (by norm_num) _).le ha'.le hd,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hnum, Real.rpow_intCast, Real.rpow_natCast]
  rw [← Rat.cast_ofNat (α := ℝ) 2, ← Rat.cast_zpow, ← Rat.cast_pow, Rat.cast_le]

/-- The exact rational comparison for the primal bound on an individual row. -/
theorem rowCost_le_iff_rational (W : DMC X Y) (q : X → Y → ℚ)
    (hq : ∀ x y, (q x y : ℝ) = W.trans x y) (w : Supp W → ℝ) (x : X)
    (b : Y → ℚ) (hb : ∀ y, (b y : ℝ) = supportWeight W w x y)
    (hw : ∀ p, 0 < w p) (t : ℚ) :
    rowCost W w x ≤ (t : ℝ) ↔
      (∏ y, (if 0 < q x y then q x y / b y else 1) ^ transitionNumerator q x y) ^ t.den ≤
        (2 : ℚ) ^ (t.num * (transitionDenominator q : ℤ)) := by
  let c (y : Y) : ℚ := if 0 < q x y then q x y / b y else 1
  have hb₀ (y : Y) : 0 < b y := by exact_mod_cast (hb y ▸ supportWeight_pos hw x y)
  have hq₀ (y : Y) : 0 ≤ q x y := by exact_mod_cast (hq x y ▸ W.nonneg x y)
  have hc (y : Y) : 0 ≤ c y := by
    unfold c
    split
    · exact div_nonneg (hq₀ y) (hb₀ y).le
    · norm_num
  have hc' (y : Y) : (c y : ℝ) =
      if 0 < W.trans x y then W.trans x y / supportWeight W w x y else 1 := by
    have h : 0 < q x y ↔ 0 < W.trans x y := by rw [← hq]; norm_cast
    unfold c
    by_cases hpos : 0 < q x y
    · simp [hpos, h.mp hpos, hq, hb]
    · simp [hpos, h.not.mp hpos]
  have hprod := product_rpow_rational_clear q x hq₀ c hc
  simp only [hq, hc', ← rpow_rowCost W hw x] at hprod
  have hD : 0 < (transitionDenominator q : ℝ) := by exact_mod_cast transitionDenominator_pos q
  have hd : 0 < (t.den : ℝ) := by exact_mod_cast Rat.den_pos t
  have hnum : (t : ℝ) * t.den = t.num := by rw [Rat.cast_def, div_mul_cancel₀ _ hd.ne']
  have he : ((t : ℝ) * transitionDenominator q) * t.den =
      ((t.num * (transitionDenominator q : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [mul_right_comm, hnum]
  have hmono := Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)
  calc
    _ ↔ (2 : ℝ) ^ (rowCost W w x * transitionDenominator q * t.den) ≤
        (2 : ℝ) ^ ((t : ℝ) * transitionDenominator q * t.den) := by
      rw [hmono.le_iff_le, mul_le_mul_iff_left₀ hd, mul_le_mul_iff_left₀ hD]
    _ ↔ _ := by
      rw [he, Real.rpow_intCast, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hprod,
        ← Rat.cast_ofNat (α := ℝ) 2, ← Rat.cast_zpow, ← Rat.cast_pow, Rat.cast_le]


end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
