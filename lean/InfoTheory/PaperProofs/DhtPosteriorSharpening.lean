import Mathlib

/-!
# Posterior-sharpening alternatives: the null law minimizes the SHA binning divergence

Single-letter backbone of
`attempts/distributed-hypothesis-testing-exponent/2026-12-12-claude-opus-5-5-posterior-sharpening-critical-rate.md`
(Claim 1).

Setting (all quantities on finite `X × Y`, written as plain real arrays, natural logarithms;
the base only rescales every term):

* `P`, `A` positive arrays with equal row sums and equal column sums
  (`A_X = P_X`, `A_Y = P_Y`), `Q` a positive array;
* a class map `z : X → W` (the encoder-side class `Z = z(X)`);
* the alternative is a *posterior-sharpening tilt* of the null:
  `log P(x,y) - log Q(x,y) = a(x) + b(y) - λ · log P_{Z|Y}(z(x) | y)`.

Results.

* `three_point` — the exact identity
  `D(A‖Q) - D(P‖Q) = D(A‖P) + λ · (H_A(Z|Y) - H_P(Z|Y) + D(A_{ZY}‖P_{ZY}))`.
* `kl_le_of_condEnt_le` — if `λ ≥ 0` and `H_P(Z|Y) ≤ H_A(Z|Y)` then `D(P‖Q) ≤ D(A‖Q)`.
  This is the statement that the SHA binning term at `U = Z` is minimized by the null law,
  i.e. `m_Z = D(P‖Q)`.

The conditional entropy is written in the "per-letter" form
`H_F(Z|Y) = - ∑_{x,y} F(x,y) log (F_{ZY}(z(x),y) / F_Y(y))`, which equals the usual
`- ∑_{w,y} F_{ZY}(w,y) log (F_{ZY}(w,y) / F_Y(y))` by grouping `x` by its class
(`condEnt_eq_classForm`).
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.DhtPosteriorSharpening

set_option linter.unusedSectionVars false

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq W]

/-- Column sum `F_Y(y)`. -/
noncomputable def cy (F : X → Y → ℝ) (y : Y) : ℝ := ∑ x, F x y

/-- Class–output mass `F_{ZY}(w, y)`. -/
noncomputable def zy (z : X → W) (F : X → Y → ℝ) (w : W) (y : Y) : ℝ :=
  ∑ x ∈ univ.filter (fun x => z x = w), F x y

/-- Relative entropy (nats) of positive arrays. -/
noncomputable def KL (F G : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, F x y * (Real.log (F x y) - Real.log (G x y))

/-- Conditional entropy `H_F(Z|Y)` (nats), per-letter form. -/
noncomputable def condEnt (z : X → W) (F : X → Y → ℝ) : ℝ :=
  -∑ x, ∑ y, F x y * (Real.log (zy z F (z x) y) - Real.log (cy F y))

/-- `D(F_{ZY} ‖ G_{ZY})` (nats), per-letter form. -/
noncomputable def gapZY (z : X → W) (F G : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, F x y * (Real.log (zy z F (z x) y) - Real.log (zy z G (z x) y))

/-- Elementary Gibbs step: `a (log a - log p) ≥ a - p` for `a, p > 0`. -/
theorem mul_log_sub_ge {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    a - p ≤ a * (Real.log a - Real.log p) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hp ha)
  rw [Real.log_div hp.ne' ha.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (p / a - 1) = p - a := by field_simp
  rw [e] at h2
  linarith

theorem zy_pos (z : X → W) (F : X → Y → ℝ) (hF : ∀ x y, 0 < F x y) (x : X) (y : Y) :
    0 < zy z F (z x) y := by
  unfold zy
  apply Finset.sum_pos (fun i _ => hF i y)
  exact ⟨x, by simp⟩

/-- Grouping a per-letter sum by classes. -/
theorem sum_class (z : X → W) (F : X → Y → ℝ) (g : W → ℝ) (y : Y) :
    ∑ x, F x y * g (z x) = ∑ w, g w * zy z F w y := by
  unfold zy
  rw [← Finset.sum_fiberwise (s := univ) (g := z) (f := fun x => F x y * g (z x))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have : z x = w := (Finset.mem_filter.mp hx).2
  rw [this]; ring

/-- The per-letter conditional entropy equals the class form. -/
theorem condEnt_eq_classForm (z : X → W) (F : X → Y → ℝ) :
    condEnt z F =
      -∑ w, ∑ y, zy z F w y * (Real.log (zy z F w y) - Real.log (cy F y)) := by
  unfold condEnt
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := sum_class z F (fun w => Real.log (zy z F w y) - Real.log (cy F y)) y
  rw [this]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

theorem KL_nonneg (F G : X → Y → ℝ) (hF : ∀ x y, 0 < F x y) (hG : ∀ x y, 0 < G x y)
    (hs : ∑ x, ∑ y, G x y = ∑ x, ∑ y, F x y) : 0 ≤ KL F G := by
  unfold KL
  have h : ∑ x, ∑ y, (F x y - G x y) ≤ ∑ x, ∑ y, F x y * (Real.log (F x y) - Real.log (G x y)) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_log_sub_ge (hF x y) (hG x y)
  have h0 : ∑ x, ∑ y, (F x y - G x y) = 0 := by
    simp only [Finset.sum_sub_distrib]; rw [hs]; ring
  linarith

theorem gapZY_nonneg (z : X → W) (F G : X → Y → ℝ) (hF : ∀ x y, 0 < F x y)
    (hG : ∀ x y, 0 < G x y) (hcol : ∀ y, cy F y = cy G y) : 0 ≤ gapZY z F G := by
  unfold gapZY
  -- termwise: F (log zF - log zG) ≥ F - F * zG / zF
  have hterm : ∀ x y, F x y - F x y * (zy z G (z x) y / zy z F (z x) y) ≤
      F x y * (Real.log (zy z F (z x) y) - Real.log (zy z G (z x) y)) := by
    intro x y
    have hzF := zy_pos z F hF x y
    have hzG := zy_pos z G hG x y
    have h := mul_log_sub_ge hzF hzG
    have e1 : F x y * (Real.log (zy z F (z x) y) - Real.log (zy z G (z x) y)) =
        (F x y / zy z F (z x) y) *
          (zy z F (z x) y * (Real.log (zy z F (z x) y) - Real.log (zy z G (z x) y))) := by
      field_simp
    have e2 : F x y - F x y * (zy z G (z x) y / zy z F (z x) y) =
        (F x y / zy z F (z x) y) * (zy z F (z x) y - zy z G (z x) y) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h (div_pos (hF x y) hzF).le
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset X)) =>
    Finset.sum_le_sum fun y (_ : y ∈ (univ : Finset Y)) => hterm x y
  -- the left side sums to zero
  have h0 : ∑ x, ∑ y, (F x y - F x y * (zy z G (z x) y / zy z F (z x) y)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y _
    rw [Finset.sum_sub_distrib]
    have hc := sum_class z F (fun w => zy z G w y / zy z F w y) y
    rw [hc]
    have hw : ∀ w, zy z G w y / zy z F w y * zy z F w y = zy z G w y := by
      intro w
      by_cases hne : ∃ x, z x = w
      · obtain ⟨x, rfl⟩ := hne
        exact div_mul_cancel₀ _ (zy_pos z F hF x y).ne'
      · simp only [not_exists] at hne
        have hG0 : zy z G w y = 0 := by
          unfold zy
          rw [Finset.filter_false_of_mem (fun x _ => hne x), Finset.sum_empty]
        rw [hG0, zero_div, zero_mul]
    rw [Finset.sum_congr rfl fun w _ => hw w]
    have hG := sum_class z G (fun _ => (1 : ℝ)) y
    have hF' := sum_class z F (fun _ => (1 : ℝ)) y
    simp only [mul_one, one_mul] at hG hF'
    rw [← hG]
    have := hcol y
    unfold cy at this
    linarith
  linarith

/-- **Three-point identity** for posterior-sharpening alternatives. -/
theorem three_point (z : X → W) (P A Q : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (lam : ℝ)
    (hrow : ∀ x, ∑ y, A x y = ∑ y, P x y) (hcol : ∀ y, cy A y = cy P y)
    (hQ : ∀ x y, Real.log (P x y) - Real.log (Q x y) =
      a x + b y - lam * (Real.log (zy z P (z x) y) - Real.log (cy P y))) :
    KL A Q - KL P Q =
      KL A P + lam * (condEnt z A - condEnt z P + gapZY z A P) := by
  unfold KL condEnt gapZY
  -- reduce to the vanishing of `∑ (A - P) (a + b)`
  have key : ∀ x y,
      A x y * (Real.log (A x y) - Real.log (Q x y)) - P x y * (Real.log (P x y) - Real.log (Q x y))
        - A x y * (Real.log (A x y) - Real.log (P x y))
        - lam * (-(A x y * (Real.log (zy z A (z x) y) - Real.log (cy A y)))
            + P x y * (Real.log (zy z P (z x) y) - Real.log (cy P y))
            + A x y * (Real.log (zy z A (z x) y) - Real.log (zy z P (z x) y)))
        = (A x y - P x y) * a x + (A x y - P x y) * b y := by
    intro x y
    have hq : Real.log (Q x y) = Real.log (P x y) - (a x + b y -
        lam * (Real.log (zy z P (z x) y) - Real.log (cy P y))) := by linarith [hQ x y]
    rw [hq, hcol y]
    ring
  have hab : ∑ x, ∑ y, ((A x y - P x y) * a x + (A x y - P x y) * b y) = 0 := by
    simp only [Finset.sum_add_distrib]
    have h1 : ∑ x, ∑ y, (A x y - P x y) * a x = 0 := by
      apply Finset.sum_eq_zero; intro x _
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hrow x, sub_self, zero_mul]
    have h2 : ∑ x, ∑ y, (A x y - P x y) * b y = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro y _
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      have := hcol y; unfold cy at this
      rw [this, sub_self, zero_mul]
    rw [h1, h2, add_zero]
  have hsum : ∑ x, ∑ y, (A x y * (Real.log (A x y) - Real.log (Q x y)) -
        P x y * (Real.log (P x y) - Real.log (Q x y))
        - A x y * (Real.log (A x y) - Real.log (P x y))
        - lam * (-(A x y * (Real.log (zy z A (z x) y) - Real.log (cy A y)))
            + P x y * (Real.log (zy z P (z x) y) - Real.log (cy P y))
            + A x y * (Real.log (zy z A (z x) y) - Real.log (zy z P (z x) y)))) = 0 := by
    rw [← hab]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => key x y
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib] at hsum
  linarith

/-- **Main inequality.** For a posterior-sharpening alternative with `λ ≥ 0`, every `A` with the
null's marginals and at least the null's class equivocation `H(Z|Y)` is at least as far from `Q`
as the null itself: the SHA binning term at `U = Z` and rate `H_P(Z|Y)` equals `D(P‖Q)`. -/
theorem kl_le_of_condEnt_le (z : X → W) (P A Q : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (lam : ℝ)
    (hP : ∀ x y, 0 < P x y) (hA : ∀ x y, 0 < A x y) (hlam : 0 ≤ lam)
    (hrow : ∀ x, ∑ y, A x y = ∑ y, P x y) (hcol : ∀ y, cy A y = cy P y)
    (hQ : ∀ x y, Real.log (P x y) - Real.log (Q x y) =
      a x + b y - lam * (Real.log (zy z P (z x) y) - Real.log (cy P y)))
    (hH : condEnt z P ≤ condEnt z A) :
    KL P Q ≤ KL A Q := by
  have hid := three_point z P A Q a b lam hrow hcol hQ
  have hs : ∑ x, ∑ y, P x y = ∑ x, ∑ y, A x y := by
    rw [Finset.sum_congr rfl fun x _ => hrow x]
  have h1 := KL_nonneg A P hA hP hs
  have h2 := gapZY_nonneg z A P hA hP hcol
  have h3 : 0 ≤ lam * (condEnt z A - condEnt z P + gapZY z A P) :=
    mul_nonneg hlam (by linarith)
  linarith

end InfoTheory.PaperProofs.DhtPosteriorSharpening

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.DhtPosteriorSharpening.mul_log_sub_ge,
      ``InfoTheory.PaperProofs.DhtPosteriorSharpening.zy_pos,
      ``InfoTheory.PaperProofs.DhtPosteriorSharpening.sum_class,
      ``InfoTheory.PaperProofs.DhtPosteriorSharpening.condEnt_eq_classForm,
      ``InfoTheory.PaperProofs.DhtPosteriorSharpening.KL_nonneg,
      ``InfoTheory.PaperProofs.DhtPosteriorSharpening.gapZY_nonneg,
      ``InfoTheory.PaperProofs.DhtPosteriorSharpening.three_point,
      ``InfoTheory.PaperProofs.DhtPosteriorSharpening.kl_le_of_condEnt_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
