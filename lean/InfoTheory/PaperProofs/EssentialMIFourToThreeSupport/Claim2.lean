import InfoTheory.PaperProofs.EssentialMISecondOrder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Claim 2 for the four-to-three lower bound: the coordinate-sum bound

Support file for `InfoTheory.PaperProofs.EssentialMIFourToThree`
(the lower bound `25 / 42 ≤ a(4, 3)` for Abu-Mostafa's essential
average mutual information).  This file proves Claim 2 of the
2026-12-07 codex attempt specialized to four letters: the
squared-deviation sum dominates `(8 / 7)` times the
mass-weighted Bregman sum.  `klKernel` is the Bregman term
`B(x, a) = x * log (x / a) - x + a` from the fixed-reduction
support files.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFourToThree

open InfoTheory
open InfoTheory.PaperProofs.EssentialMIFixedReduction

/-! ## Coordinate bounds behind Claim 2 -/

/- Coordinate bounds behind Claim 2 of the 2026-12-07 codex attempt, in the scaled variable t = q / p.
   B(q,p) = p * (t * log t - t + 1), so p * B(q,p) = p^2 * (t * log t - t + 1)
   and (q - p)^2 = p^2 * (t - 1)^2. -/

/-- For `t ≥ 1`: `t * log t - t + 1 ≤ (t - 1)^2 / 2`, equivalently
    `t * log t ≤ (t^2 - 1) / 2`. The difference has derivative
    `t - 1 - log t ≥ 0` and vanishes at `t = 1`. -/
private theorem phi_le_half_sq_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    t * Real.log t - t + 1 ≤ (t - 1) ^ 2 / 2 := by
  set h : ℝ → ℝ := fun x => (x ^ 2 - 1) / 2 - x * Real.log x with hh
  have hderiv : ∀ x ∈ Set.Icc (1 : ℝ) t,
      HasDerivWithinAt h (x - 1 - Real.log x) (Set.Icc 1 t) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hx.1)
    have h1 : HasDerivAt h (x - (Real.log x + 1)) x := by
      have hpow : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) / 2) x x := by
        convert ((hasDerivAt_pow 2 x).sub_const 1).div_const 2 using 1
        ring
      have hprod : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log x + 1) x := by
        convert (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0) using 1
        · funext y
          simp
        · simp [hx0]
      exact hpow.sub hprod
    convert h1.hasDerivWithinAt using 1
    ring
  have hmono : MonotoneOn h (Set.Icc 1 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 t)
    · intro x hx
      exact (hderiv x hx).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2.le⟩).mono interior_subset
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : (0 : ℝ) < x := lt_trans one_pos hx.1
      have := Real.log_le_sub_one_of_pos hx0
      linarith
  have hle := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp [hh] at hle
  nlinarith [hle]

/-- For `0 ≤ t ≤ 1`: `t * log t - t + 1 ≤ (1 - t)^2`.
    Proof: `log t ≤ t - 1`, multiplied by `t ≥ 0`. -/
private theorem phi_le_sq_of_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.log t - t + 1 ≤ (1 - t) ^ 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  · have h : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0'
    have h2 : t * Real.log t ≤ t * (t - 1) :=
      mul_le_mul_of_nonneg_left h ht0
    nlinarith [h2]

/-! ## Claim 2: the coordinate-sum bound for four letters -/

/-- Coordinate bound behind Claim 2: `p * B(q, p)` is at most `(q - p)^2`,
and at most `(q - p)^2 / 2` when `q ≥ p`.  Here `B = klKernel`. -/
private lemma coord_bound {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    p * klKernel q p ≤ if q ≤ p then (q - p) ^ 2 else (q - p) ^ 2 / 2 := by
  have hB : klKernel q p = p * ((q / p) * Real.log (q / p) - q / p + 1) := by
    unfold klKernel
    field_simp
  have ht0 : 0 ≤ q / p := div_nonneg hq hp.le
  by_cases hqp : q ≤ p
  · simp only [hqp, ite_true]
    rw [hB]
    have ht1 : q / p ≤ 1 := (div_le_one hp).mpr hqp
    have h := phi_le_sq_of_le_one ht0 ht1
    have h2 : p * (p * ((q / p) * Real.log (q / p) - q / p + 1)) ≤
        p ^ 2 * (1 - q / p) ^ 2 :=
      by nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg p)]
    have h3 : p ^ 2 * (1 - q / p) ^ 2 = (q - p) ^ 2 := by
      field_simp
      ring
    linarith
  · simp only [hqp, ite_false]
    rw [hB]
    have ht1 : 1 ≤ q / p := (one_le_div hp).mpr (le_of_not_ge hqp)
    have h := phi_le_half_sq_of_one_le ht1
    have h2 : p * (p * ((q / p) * Real.log (q / p) - q / p + 1)) ≤
        p ^ 2 * ((q / p - 1) ^ 2 / 2) :=
      by nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg p)]
    have h3 : p ^ 2 * ((q / p - 1) ^ 2 / 2) = (q - p) ^ 2 / 2 := by
      field_simp
    linarith

/-- Quadratic averaging step: if each `g i` is bounded by `(d i)^2` on the
nonpositive coordinates and by `(d i)^2 / 2` on the positive ones, and the
`d i` sum to zero, then `∑ g ≤ (7/8) ∑ d^2`.  The point is `U ≤ 3V`, where
`U`/`V` are the squared masses on the nonpositive/positive coordinates:
at most three coordinates are positive, so Cauchy gives `S^2 ≤ 3V` for
`S` the positive deviation total, while `U ≤ S^2`. -/
private lemma quad_aux {d g : Fin 4 → ℝ} (hsum : ∑ i, d i = 0)
    (hg : ∀ i, g i ≤ if d i ≤ 0 then (d i) ^ 2 else (d i) ^ 2 / 2) :
    ∑ i, g i ≤ 7 / 8 * ∑ i, (d i) ^ 2 := by
  classical
  set P : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < d i) with hP
  set V := ∑ i ∈ P, (d i) ^ 2 with hV
  set U := ∑ i ∈ Pᶜ, (d i) ^ 2 with hU
  set S := ∑ i ∈ P, d i with hS
  have hmem : ∀ i, i ∈ P ↔ 0 < d i := by simp [hP]
  have hcompl : ∀ i ∈ Pᶜ, d i ≤ 0 := by
    intro i hi
    have hi' : i ∉ P := Finset.mem_compl.mp hi
    simp [hmem] at hi'
    exact hi'
  have hsplit : (∑ i, (d i) ^ 2) = V + U := by
    rw [← Finset.sum_add_sum_compl P (fun i => (d i) ^ 2)]
  have hgsplit : (∑ i, g i) ≤ U + V / 2 := by
    rw [← Finset.sum_add_sum_compl P g]
    have h1 : ∑ i ∈ P, g i ≤ V / 2 := by
      rw [hV, Finset.sum_div]
      apply Finset.sum_le_sum
      intro i hi
      have hdi : 0 < d i := (hmem i).mp hi
      have hgi := hg i
      simp only [not_le.mpr hdi, ite_false] at hgi
      exact hgi
    have h2 : ∑ i ∈ Pᶜ, g i ≤ U := by
      apply Finset.sum_le_sum
      intro i hi
      have hgi := hg i
      simp only [hcompl i hi, ite_true] at hgi
      exact hgi
    linarith
  have hSneg : ∑ i ∈ Pᶜ, (-d i) = S := by
    have h := Finset.sum_add_sum_compl P d
    rw [hsum] at h
    rw [Finset.sum_neg_distrib]
    linarith [h]
  have hUle : U ≤ S ^ 2 := by
    have hterm : ∀ i ∈ Pᶜ, (d i) ^ 2 ≤ (-d i) * S := by
      intro i hi
      have hdi : d i ≤ 0 := hcompl i hi
      have hle : -d i ≤ S := by
        rw [← hSneg]
        exact Finset.single_le_sum (fun j hj => neg_nonneg.mpr (hcompl j hj)) hi
      nlinarith [mul_le_mul_of_nonneg_left hle (neg_nonneg.mpr hdi)]
    calc U ≤ ∑ i ∈ Pᶜ, (-d i) * S := Finset.sum_le_sum hterm
      _ = S ^ 2 := by rw [← Finset.sum_mul, hSneg]; ring
  have hcard : P.card ≤ 3 := by
    by_contra h
    have hcard4 : P.card = 4 := by
      have hle := Finset.card_le_univ P
      simp at hle
      omega
    have hPuniv : P = Finset.univ := Finset.eq_univ_of_card P (by simp [hcard4])
    have hall : ∀ i, 0 < d i :=
      fun i => (hmem i).mp (by rw [hPuniv]; exact Finset.mem_univ i)
    have hpos : 0 < ∑ i, d i :=
      Finset.sum_pos (fun i _ => hall i) Finset.univ_nonempty
    linarith
  have hCauchy : S ^ 2 ≤ 3 * V := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) d
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have hVnonneg : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcardR : (P.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    nlinarith [h, mul_le_mul_of_nonneg_right hcardR hVnonneg]
  linarith

/-- Claim 2 for `n = 4`: for probability vectors `p` (positive) and `q`,
`∑ p_i B(q_i, p_i) ≤ (7/8) ∑ (q_i - p_i)^2`, i.e.
`∑ (q_i - p_i)^2 ≥ (8/7) ∑ p_i B(q_i, p_i)`. -/
theorem claim2_four {p q : Fin 4 → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 ≤ q i) (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1) :
    ∑ i, p i * klKernel (q i) (p i) ≤ 7 / 8 * ∑ i, (q i - p i) ^ 2 := by
  apply quad_aux (d := fun i => q i - p i) (g := fun i => p i * klKernel (q i) (p i))
  · rw [Finset.sum_sub_distrib, hqsum, hpsum, sub_self]
  · intro i
    have h := coord_bound (hp i) (hq i)
    by_cases hqp : q i ≤ p i
    · simp only [sub_nonpos.mpr hqp, ite_true]
      simp only [hqp, ite_true] at h
      exact h
    · simp only [show ¬ q i - p i ≤ 0 from by
        rw [sub_nonpos]; exact hqp, ite_false]
      simp only [hqp, ite_false] at h
      exact h


open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``claim2_four] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end InfoTheory.PaperProofs.EssentialMIFourToThree
