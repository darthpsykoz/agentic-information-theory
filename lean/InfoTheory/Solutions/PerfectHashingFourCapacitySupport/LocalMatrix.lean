import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Four-symbol matrix inequality

The local estimate in the weighted matrix converse for perfect four-hash codes.
-/

namespace InfoTheory.Solutions.PerfectHashingFourCapacitySupport

open scoped BigOperators Matrix

/-- The squared deviation of a four-symbol marginal from uniformity, in centered coordinates. -/
noncomputable def variance (e : Fin 4 → ℝ) : ℝ := ∑ i, e i ^ 2

/-- The entries of the centered four-symbol Gram matrix. -/
noncomputable def localKernel (e : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a d => if a = d then 3 - 8 * e a else -1 + 4 * (e a + e d)

private noncomputable def mass (u : Fin 4 → ℝ) : ℝ := ∑ i, u i

private noncomputable def dot (u v : Fin 4 → ℝ) : ℝ := ∑ i, u i * v i

private noncomputable def weighted (e u v : Fin 4 → ℝ) : ℝ :=
  ∑ i, (1 - 4 * e i) * u i * v i

private lemma dot_self (u : Fin 4 → ℝ) : dot u u = variance u := by
  simp only [dot, variance, pow_two]

private lemma variance_nonneg (e : Fin 4 → ℝ) : 0 ≤ variance e :=
  Finset.sum_nonneg fun i _ => sq_nonneg (e i)

private lemma last_eq {u : Fin 4 → ℝ} (hu : mass u = 0) :
    u 3 = -u 0 - u 1 - u 2 := by
  simp only [mass, Fin.sum_univ_four] at hu
  linarith only [hu]

/-- The entry formula agrees with the projection construction on centered marginals. -/
theorem localKernel_eq_projection (e : Fin 4 → ℝ) (he : ∑ i, e i = 0) :
    let P : Matrix (Fin 4) (Fin 4) ℝ := 1 - Matrix.of (fun _ _ => 1 / 4)
    localKernel e = (4 : ℝ) • (P * Matrix.diagonal (fun i => 1 - 4 * e i) * P) := by
  dsimp only
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, localKernel, Matrix.sub_apply, Matrix.of_apply,
    Matrix.one_apply, Fin.sum_univ_four]
  have indices : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases indices i with rfl | rfl | rfl | rfl <;>
    rcases indices j with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [ite_eq_left, ite_eq_right] <;> rw [last_eq he] <;> ring

private lemma variance_le {e : Fin 4 → ℝ} (he : mass e = 0)
    (hmin : ∀ i, -(7 / 100 : ℝ) ≤ e i) : variance e ≤ 147 / 2500 := by
  have hshift (i : Fin 4) : 0 ≤ e i + 7 / 100 := by linarith only [hmin i]
  have hs : ∑ i : Fin 4, (e i + 7 / 100) = (7 / 25 : ℝ) := by
    have hsum : ∑ i, e i = 0 := he
    norm_num [Finset.sum_add_distrib, hsum]
  calc
    variance e = (∑ i : Fin 4, (e i + 7 / 100) ^ 2) - 49 / 2500 := by
      simp only [variance, Fin.sum_univ_four]
      rw [last_eq he]
      ring
    _ ≤ (∑ i : Fin 4, (7 / 25 : ℝ) * (e i + 7 / 100)) - 49 / 2500 := by
      gcongr with i
      have hi : e i + 7 / 100 ≤ (7 / 25 : ℝ) := by
        rw [← hs]
        exact Finset.single_le_sum (fun j _ => hshift j) (Finset.mem_univ i)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hi (hshift i)
    _ = 147 / 2500 := by rw [← Finset.mul_sum, hs]; norm_num

/-- The spectral interval on zero-sum vectors, proved by a fourth-moment identity. -/
private lemma weighted_bounds {e u : Fin 4 → ℝ} (he : mass e = 0) (hu : mass u = 0)
    {m : ℝ} (hm : 0 ≤ m) (hm2 : m ^ 2 = 16 * variance e / 3) :
    (1 - m) * dot u u ≤ weighted e u u ∧ weighted e u u ≤ (1 + m) * dot u u := by
  let q := dot u u
  let a := u 0 + u 1
  let b := u 0 + u 2
  let c := u 0 + u 3
  let g := ∑ i, e i * u i ^ 2
  have hq : 0 ≤ q := by rw [show q = dot u u from rfl, dot_self]; exact variance_nonneg _
  have hfour :
      q ^ 2 / 3 - (∑ i : Fin 4, (u i ^ 2 - q / 4) ^ 2) =
      ((a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2) / 6 := by
    simp only [q, a, b, c, dot, Fin.sum_univ_four]
    rw [last_eq hu]
    ring
  have hcenter : (∑ i : Fin 4, e i * (u i ^ 2 - q / 4)) = g := by
    simp only [g, Fin.sum_univ_four]
    rw [last_eq he]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e (fun i => u i ^ 2 - q / 4)
  rw [hcenter] at hcs
  have hmoment : (∑ i : Fin 4, (u i ^ 2 - q / 4) ^ 2) ≤ q ^ 2 / 3 := by
    linarith only [hfour, sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2),
      sq_nonneg (c ^ 2 - a ^ 2)]
  have hs : g ^ 2 ≤ variance e * (q ^ 2 / 3) :=
    hcs.trans (mul_le_mul_of_nonneg_left hmoment (variance_nonneg _))
  have habs : |4 * g| ≤ m * q := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hm hq)).mp (by
    simp only [sq_abs, mul_pow, hm2]
    nlinarith only [hs])
  have hw : weighted e u u = q - 4 * g := by
    simp only [weighted, q, dot, g, Fin.sum_univ_four]
    ring
  rw [hw]
  change (1 - m) * q ≤ q - 4 * g ∧ q - 4 * g ≤ (1 + m) * q
  constructor
  · linarith only [(abs_le.mp habs).2]
  · linarith only [(abs_le.mp habs).1]

/-- Expansion of the centered quadratic form, valid also when the test vector sums to zero. -/
private lemma local_expansion (e z : Fin 4 → ℝ) (he : mass e = 0) (b c : ℝ) :
    z ⬝ᵥ ((Matrix.hadamard (localKernel e) (localKernel e) - b • localKernel e -
      Matrix.of (fun _ _ => 3 - c * variance e)) *ᵥ z) =
      (8 + c) * variance e * mass z ^ 2 +
        (4 * (2 - b)) * weighted e (fun i => z i - mass z / 4)
          (fun i => z i - mass z / 4) +
        32 * dot e (fun i => z i - mass z / 4) ^ 2 -
        2 * mass z * (12 * dot e (fun i => z i - mass z / 4) +
          4 * weighted e (fun i => z i - mass z / 4) e) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, localKernel,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, dot, weighted,
    mass, variance, Fin.sum_univ_four]
  simp (disch := decide) only [ite_eq_left, ite_eq_right]
  rw [last_eq he]
  ring


private lemma shift_dot (u e : Fin 4 → ℝ) (x : ℝ) :
    dot (fun i => u i - x * e i) (fun i => u i - x * e i) =
    dot u u - 2 * x * dot e u + x ^ 2 * dot e e := by
  simp only [dot, Fin.sum_univ_four]
  ring

private lemma shift_weighted (u e : Fin 4 → ℝ) (x : ℝ) :
    weighted e (fun i => u i - x * e i) (fun i => u i - x * e i) =
    weighted e u u - 2 * x * weighted e u e + x ^ 2 * weighted e e e := by
  simp only [weighted, Fin.sum_univ_four]
  ring

/-- Complete squares in the positive forms at the two endpoints of the spectral interval. -/
private lemma endpoint_completion (e u : Fin 4 → ℝ) {s t L : ℝ} (a S : ℝ)
    (hs : 0 < s) (hst : s < t) (hL : 0 < L)
    (hbounds : ∀ v : Fin 4 → ℝ, mass v = 0 →
      s * dot v v ≤ weighted e v v ∧ weighted e v v ≤ t * dot v v)
    (he : mass e = 0) (hu : mass u = 0)
    (ha : 16 * s * t ≤ a ^ 2) :
    0 ≤ L * weighted e u u - 2 * S * (a * dot e u + 4 * weighted e u e) +
      (a + 4 * s) ^ 2 / (L * s) * dot e e * S ^ 2 := by
  have ht := hs.trans hst
  let xs := (a + 4 * s) * S / (L * s)
  let xt := (a + 4 * t) * S / (L * t)
  let vs : Fin 4 → ℝ := fun i => u i - xs * e i
  let vt : Fin 4 → ℝ := fun i => u i - xt * e i
  have hmass (x : ℝ) : mass (fun i => u i - x * e i) = 0 := by
    unfold mass at he hu ⊢
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, he, hu, mul_zero, sub_zero]
  have hvs := sub_nonneg.mpr (hbounds vs (hmass xs)).2
  have hvt := sub_nonneg.mpr (hbounds vt (hmass xt)).1
  have he' := sub_nonneg.mpr (hbounds e he).1
  have hgap : 0 ≤ (a + 4 * s) ^ 2 / s - (a + 4 * t) ^ 2 / t := by
    calc
      0 ≤ (t - s) * (a ^ 2 - 16 * s * t) / (s * t) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hst.le) (sub_nonneg.mpr ha))
          (mul_nonneg hs.le ht.le)
      _ = _ := by field_simp; ring
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hst)
  rw [mul_comm _ (t - s)]
  calc
    0 ≤ L * s * (t * dot vs vs - weighted e vs vs) +
        L * t * (weighted e vt vt - s * dot vt vt) +
        ((a + 4 * s) ^ 2 / s - (a + 4 * t) ^ 2 / t) * (S ^ 2 / L) *
          (weighted e e e - s * dot e e) := by positivity
    _ = (t - s) * (L * weighted e u u - 2 * S * (a * dot e u + 4 * weighted e u e) +
        (a + 4 * s) ^ 2 / (L * s) * dot e e * S ^ 2) := by
      dsimp only [vs, vt]
      rw [shift_dot, shift_dot, shift_weighted, shift_weighted]
      dsimp only [xs, xt]
      field_simp
      ring

private lemma row_bounds {b c : ℝ}
    (hrow : (b = 1.14 ∧ c = 69.54) ∨ (b = 1.1 ∧ c = 66.25) ∨
      (b = 1 ∧ c = 59.2) ∨ (b = 0 ∧ c = 28)) :
    (3.44 : ℝ) ≤ 4 * (2 - b) ∧ (∀ m : ℝ,
      (16 - 4 * m) ^ 2 ≤ (8 + c) * (4 * (2 - b) * (1 - m) + 6 * m ^ 2)) := by
  rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals refine ⟨by norm_num, fun m => ?_⟩
  · nlinarith only [mul_nonneg (show 0 ≤ (449.24 : ℝ) by norm_num)
      (sq_nonneg (m - 138.7376 / (2 * 449.24)))]
  · nlinarith only [mul_nonneg (show 0 ≤ (429.5 : ℝ) by norm_num)
      (sq_nonneg (m - 139.3 / (2 * 429.5)))]
  · nlinarith only [mul_nonneg (show 0 ≤ (387.2 : ℝ) by norm_num) (sq_nonneg (m - 2 / 11))]
  · nlinarith only [mul_nonneg (show 0 ≤ (200 : ℝ) by norm_num) (sq_nonneg (m - 2 / 5))]

/-- The full local matrix inequality for the four parameter pairs in the converse. The vector
`e` is the symbol marginal minus `1/4`, so the floor `0.18` becomes `e i ≥ -0.07`. -/
theorem localKernel_hadamard_posSemidef (e : Fin 4 → ℝ) (he : ∑ i, e i = 0)
    (hmin : ∀ i, -(7 / 100 : ℝ) ≤ e i) (b c : ℝ)
    (hrow : (b = 1.14 ∧ c = 69.54) ∨ (b = 1.1 ∧ c = 66.25) ∨
      (b = 1 ∧ c = 59.2) ∨ (b = 0 ∧ c = 28)) :
    (Matrix.hadamard (localKernel e) (localKernel e) - b • localKernel e -
      Matrix.of (fun _ _ => 3 - c * variance e)).PosSemidef := by
  obtain ⟨hLmin, hpoly⟩ := row_bounds hrow
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [star_trivial]
    · simp [star_trivial, localKernel, Matrix.hadamard_apply, hij, Ne.symm hij, add_comm]
  intro z
  rw [star_trivial, local_expansion e z he]
  let V := variance e
  let L := 4 * (2 - b)
  let S := mass z
  let u : Fin 4 → ℝ := fun i => z i - S / 4
  change 0 ≤ (8 + c) * V * S ^ 2 + L * weighted e u u + 32 * dot e u ^ 2 -
    2 * S * (12 * dot e u + 4 * weighted e u e)
  have hV : 0 ≤ V := variance_nonneg _
  have hVmax : V ≤ 147 / 2500 := variance_le he hmin
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hLmin
  have hu : mass u = 0 := by
    simp only [mass, u, S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  by_cases hVzero : V = 0
  · have hezero (i : Fin 4) : e i = 0 := by
      have hle : e i ^ 2 ≤ V :=
        Finset.single_le_sum (fun j _ => sq_nonneg (e j)) (Finset.mem_univ i)
      rw [hVzero] at hle
      nlinarith only [hle]
    simp [hezero, dot, weighted, hVzero]
    exact mul_nonneg hL.le (Finset.sum_nonneg fun j _ => mul_self_nonneg (u j))
  let m := 4 * Real.sqrt (V / 3)
  let s := 1 - m
  let t := 1 + m
  have hm : 0 < m := mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hm2 : m ^ 2 = 16 * V / 3 := by
    dsimp only [m]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hmmax : m ≤ 0.56 := (sq_le_sq₀ hm.le (by norm_num)).mp (by
    rw [hm2]
    linarith only [hVmax])
  have hsmin : (0.44 : ℝ) ≤ s := by dsimp only [s]; linarith only [hmmax]
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) hsmin
  have hst : s < t := by dsimp only [s, t]; linarith only [hm]
  have hden : 0 < L * s + 32 * V := by positivity
  let h := 32 * V * (12 + 4 * s) / (L * s + 32 * V)
  have hh8 : h ≤ 8 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hsmin,
      mul_nonneg (sub_nonneg.mpr hVmax) (show 0 ≤ 4 + 4 * s by positivity),
      mul_nonneg (sub_nonneg.mpr (show (3.44 : ℝ) ≤ L from hLmin)) hs.le]
  have ha : 16 * s * t ≤ (12 - h) ^ 2 := by
    dsimp only [s, t]
    nlinarith only [mul_nonneg (show 0 ≤ 8 - h by linarith only [hh8])
      (show 0 ≤ 16 - h by linarith only [hh8]), sq_nonneg m]
  have hcomp := endpoint_completion e u (12 - h) S hs hst hL
    (fun v hv => weighted_bounds he hv hm.le hm2) he hu ha
  have hsq : 0 ≤ 32 * dot e u ^ 2 - 2 * S * h * dot e u + h ^ 2 / 32 * S ^ 2 := by
    nlinarith only [sq_nonneg (32 * dot e u - h * S)]
  have hid : h ^ 2 / 32 + (12 - h + 4 * s) ^ 2 / (L * s) * V =
      V * (12 + 4 * s) ^ 2 / (L * s + 32 * V) := by
    dsimp only [h]
    field_simp
    ring
  have hpenalty : V * (12 + 4 * s) ^ 2 / (L * s + 32 * V) ≤ (8 + c) * V := by
    apply (div_le_iff₀ hden).mpr
    have hp := hpoly m
    have hd : L * s + 6 * m ^ 2 = L * s + 32 * V := by rw [hm2]; ring
    change (16 - 4 * m) ^ 2 ≤ (8 + c) * (L * s + 6 * m ^ 2) at hp
    rw [hd, show 16 - 4 * m = 12 + 4 * s by dsimp only [s]; ring] at hp
    calc
      V * (12 + 4 * s) ^ 2 ≤ V * ((8 + c) * (L * s + 32 * V)) :=
        mul_le_mul_of_nonneg_left hp hV
      _ = _ := by ring
  rw [dot_self e] at hcomp
  change 0 ≤ L * weighted e u u - 2 * S * ((12 - h) * dot e u + 4 * weighted e u e) +
    (12 - h + 4 * s) ^ 2 / (L * s) * V * S ^ 2 at hcomp
  have htotal : 0 ≤ (h ^ 2 / 32 + (12 - h + 4 * s) ^ 2 / (L * s) * V) * S ^ 2 +
      L * weighted e u u + 32 * dot e u ^ 2 -
      2 * S * (12 * dot e u + 4 * weighted e u e) := by
    nlinarith only [hcomp, hsq]
  rw [hid] at htotal
  exact htotal.trans (by gcongr)

run_cmd
  for theoremName in #[``localKernel_eq_projection, ``localKernel_hadamard_posSemidef] do
    let axioms ← Lean.collectAxioms theoremName
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PerfectHashingFourCapacitySupport
