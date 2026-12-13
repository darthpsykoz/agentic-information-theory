import Mathlib

/-!
# Gallager tilt is the binding endpoint of the weighted-cut contraction for `ρ ≤ 3`

For the age-weighted maximum-cut anytime code on `BSC(q)` with feedback, the per-use
contraction factor of the `ρ`-th moment of the rival potential is `max(A(s), B(ρ,s))` with

* `A(s) = p^(1-s) q^s + q^(1-s) p^s` (the true message is isolated), and
* `B(ρ,s) = (p^(1-s) + q^(1-s)) ((p^(s/ρ) + q^(s/ρ))/2)^ρ` (balanced cut).

At Gallager's tilt `s = ρ/(1+ρ)` one has `B = 2^(-E₀(ρ))`. Writing
`x = p^(1/(1+ρ))`, `y = q^(1/(1+ρ))`, the two endpoints become
`A = x y^ρ + y x^ρ` and `B = (x+y)^(1+ρ) / 2^ρ`.

The main theorem `isolated_le_balanced` shows `2^ρ (x y^ρ + y x^ρ) ≤ (x+y)^(1+ρ)` for all
`x, y > 0` and `0 < ρ ≤ 3`, i.e. `A ≤ B`, so the contraction equals `2^(-E₀(ρ))` exactly.
`bsc_isolated_le_balanced` restates it in the `p, q` form.
-/

namespace InfoTheory.PaperProofs.AnytimeCutGallagerTilt

open Real

/-- Case `0 < ρ ≤ 1`: concavity of `z ↦ z^ρ` with weights `x/S, y/S`. -/
theorem isolated_le_balanced_small (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (2 : ℝ) ^ ρ * (x * y ^ ρ + y * x ^ ρ) ≤ (x + y) ^ (1 + ρ) := by
  set S := x + y with hS
  have hSpos : 0 < S := by positivity
  have hconc := (Real.concaveOn_rpow hρ0.le hρ1).2 (Set.mem_Ici.2 hy.le) (Set.mem_Ici.2 hx.le)
    (div_nonneg hx.le hSpos.le) (div_nonneg hy.le hSpos.le)
    (by rw [← add_div, ← hS, div_self hSpos.ne'])
  simp only [smul_eq_mul] at hconc
  -- hconc : x/S * y^ρ + y/S * x^ρ ≤ (x/S*y + y/S*x)^ρ
  have hmid : x / S * y + y / S * x = 2 * x * y / S := by field_simp; ring
  rw [hmid] at hconc
  have h1 : x * y ^ ρ + y * x ^ ρ = S * (x / S * y ^ ρ + y / S * x ^ ρ) := by
    field_simp
  have h4 : 4 * x * y / S ≤ S := by
    rw [div_le_iff₀ hSpos]; nlinarith [sq_nonneg (x - y)]
  have hpow : (4 * x * y / S) ^ ρ ≤ S ^ ρ :=
    Real.rpow_le_rpow (by positivity) h4 hρ0.le
  have h2 : (2 : ℝ) ^ ρ * (2 * x * y / S) ^ ρ = (4 * x * y / S) ^ ρ := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; ring_nf
  calc (2 : ℝ) ^ ρ * (x * y ^ ρ + y * x ^ ρ)
      = S * ((2 : ℝ) ^ ρ * (x / S * y ^ ρ + y / S * x ^ ρ)) := by rw [h1]; ring
    _ ≤ S * ((2 : ℝ) ^ ρ * (2 * x * y / S) ^ ρ) := by
        apply mul_le_mul_of_nonneg_left _ hSpos.le
        exact mul_le_mul_of_nonneg_left hconc (by positivity)
    _ = S * (4 * x * y / S) ^ ρ := by rw [h2]
    _ ≤ S * S ^ ρ := mul_le_mul_of_nonneg_left hpow hSpos.le
    _ = S ^ (1 + ρ) := by rw [Real.rpow_add hSpos, Real.rpow_one]

/-- `2^(k+1) a b^k ≤ (a+b)^(k+1)` for `0 < a ≤ b` and `0 ≤ k ≤ 1`. -/
theorem amgm_aux (a b k : ℝ) (ha : 0 < a) (hab : a ≤ b) (hk1 : k ≤ 1) :
    (2 : ℝ) ^ (k + 1) * (a * b ^ k) ≤ (a + b) ^ (k + 1) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set m := (a + b) / 2 with hm
  have hmpos : 0 < m := by positivity
  have hmb : m ≤ b := by rw [hm]; linarith
  -- m^(k+1) = m^2 * m^(k-1) ≥ (a b) * b^(k-1) = a b^k
  have hsq : a * b ≤ m ^ (2 : ℝ) := by
    rw [Real.rpow_two, hm]; nlinarith [sq_nonneg (a - b)]
  have hneg : b ^ (k - 1) ≤ m ^ (k - 1) :=
    Real.rpow_le_rpow_of_nonpos hmpos hmb (by linarith)
  have hsplit : m ^ (k + 1) = m ^ (2 : ℝ) * m ^ (k - 1) := by
    rw [← Real.rpow_add hmpos]; ring_nf
  have hbk : b ^ k = b * b ^ (k - 1) := by
    rw [Real.rpow_sub_one hb.ne']; field_simp
  have key : a * b ^ k ≤ m ^ (k + 1) := by
    rw [hsplit, hbk]
    calc a * (b * b ^ (k - 1)) = (a * b) * b ^ (k - 1) := by ring
      _ ≤ m ^ (2 : ℝ) * m ^ (k - 1) :=
          mul_le_mul hsq hneg (by positivity) (by positivity)
  have hab2 : a + b = 2 * m := by rw [hm]; ring
  rw [hab2, Real.mul_rpow (by norm_num) hmpos.le]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- Case `1 ≤ ρ ≤ 3`: concavity of `z ↦ z^((ρ-1)/2)` at `x², y²`, then `amgm_aux`. -/
theorem isolated_le_balanced_large (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ3 : ρ ≤ 3)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (2 : ℝ) ^ ρ * (x * y ^ ρ + y * x ^ ρ) ≤ (x + y) ^ (1 + ρ) := by
  set k := (ρ - 1) / 2 with hk
  have hk0 : 0 ≤ k := by rw [hk]; linarith
  have hk1 : k ≤ 1 := by rw [hk]; linarith
  have hρk : ρ = 2 * k + 1 := by rw [hk]; ring
  have hconc := (Real.concaveOn_rpow hk0 hk1).2 (Set.mem_Ici.2 (sq_nonneg x))
    (Set.mem_Ici.2 (sq_nonneg y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  -- (x^2)^k = x^(2k)
  have hxk : (x ^ 2) ^ k = x ^ (2 * k) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
  have hyk : (y ^ 2) ^ k = y ^ (2 * k) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hy.le]
  rw [hxk, hyk] at hconc
  have hxρ : x ^ ρ = x * x ^ (2 * k) := by
    rw [hρk, Real.rpow_add hx, Real.rpow_one]; ring
  have hyρ : y ^ ρ = y * y ^ (2 * k) := by
    rw [hρk, Real.rpow_add hy, Real.rpow_one]; ring
  set a := 2 * x * y with ha
  set b := x ^ 2 + y ^ 2 with hb
  have hapos : 0 < a := by positivity
  have hab : a ≤ b := by rw [ha, hb]; nlinarith [sq_nonneg (x - y)]
  have hsum : x * y ^ ρ + y * x ^ ρ = a * (1 / 2 * x ^ (2 * k) + 1 / 2 * y ^ (2 * k)) := by
    rw [hxρ, hyρ, ha]; ring
  have hmid : 1 / 2 * x ^ 2 + 1 / 2 * y ^ 2 = b / 2 := by rw [hb]; ring
  rw [hmid] at hconc
  have hS : (x + y) ^ (1 + ρ) = (a + b) ^ (k + 1) := by
    have : (x + y) ^ (1 + ρ) = ((x + y) ^ (2 : ℝ)) ^ (k + 1) := by
      rw [← Real.rpow_mul (by positivity)]; congr 1; rw [hρk]; ring
    rw [this, Real.rpow_two]; congr 1; rw [ha, hb]; ring
  have h2 : (2 : ℝ) ^ ρ * (b / 2) ^ k = (2 : ℝ) ^ (k + 1) * b ^ k := by
    rw [Real.div_rpow (by positivity) (by norm_num), hρk]
    have h2pos : (0 : ℝ) < 2 ^ k := by positivity
    rw [show 2 * k + 1 = k + (k + 1) by ring, Real.rpow_add (by norm_num)]
    field_simp
  calc (2 : ℝ) ^ ρ * (x * y ^ ρ + y * x ^ ρ)
      = a * ((2 : ℝ) ^ ρ * (1 / 2 * x ^ (2 * k) + 1 / 2 * y ^ (2 * k))) := by
        rw [hsum]; ring
    _ ≤ a * ((2 : ℝ) ^ ρ * (b / 2) ^ k) := by
        apply mul_le_mul_of_nonneg_left _ hapos.le
        exact mul_le_mul_of_nonneg_left hconc (by positivity)
    _ = (2 : ℝ) ^ (k + 1) * (a * b ^ k) := by rw [h2]; ring
    _ ≤ (a + b) ^ (k + 1) := amgm_aux a b k hapos hab hk1
    _ = (x + y) ^ (1 + ρ) := hS.symm

/-- **Main inequality.** For `x, y > 0` and `0 < ρ ≤ 3`:
`2^ρ (x y^ρ + y x^ρ) ≤ (x+y)^(1+ρ)`. -/
theorem isolated_le_balanced (ρ : ℝ) (hρ0 : 0 < ρ) (hρ3 : ρ ≤ 3)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (2 : ℝ) ^ ρ * (x * y ^ ρ + y * x ^ ρ) ≤ (x + y) ^ (1 + ρ) := by
  rcases le_total ρ 1 with h | h
  · exact isolated_le_balanced_small ρ hρ0 h x y hx hy
  · exact isolated_le_balanced_large ρ h hρ3 x y hx hy

/-- BSC form: at `s = ρ/(1+ρ)`, `A(s) ≤ B(ρ,s)`, i.e.
`p^(1-s) q^s + q^(1-s) p^s ≤ (p^(1/(1+ρ)) + q^(1/(1+ρ)))^(1+ρ) / 2^ρ`. -/
theorem bsc_isolated_le_balanced (ρ p q : ℝ) (hρ0 : 0 < ρ) (hρ3 : ρ ≤ 3)
    (hp : 0 < p) (hq : 0 < q) :
    p ^ (1 / (1 + ρ)) * q ^ (ρ / (1 + ρ)) + q ^ (1 / (1 + ρ)) * p ^ (ρ / (1 + ρ)) ≤
      (p ^ (1 / (1 + ρ)) + q ^ (1 / (1 + ρ))) ^ (1 + ρ) / (2 : ℝ) ^ ρ := by
  have h := isolated_le_balanced ρ hρ0 hρ3 (p ^ (1 / (1 + ρ))) (q ^ (1 / (1 + ρ)))
    (by positivity) (by positivity)
  have hx : (p ^ (1 / (1 + ρ))) ^ ρ = p ^ (ρ / (1 + ρ)) := by
    rw [← Real.rpow_mul hp.le]; congr 1; ring
  have hy : (q ^ (1 / (1 + ρ))) ^ ρ = q ^ (ρ / (1 + ρ)) := by
    rw [← Real.rpow_mul hq.le]; congr 1; ring
  rw [hx, hy] at h
  rw [le_div_iff₀ (by positivity)]
  linarith [h]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.AnytimeCutGallagerTilt
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "AnytimeCutGallagerTilt axiom guard found no theorems."
  logInfo m!"AnytimeCutGallagerTilt axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.AnytimeCutGallagerTilt
