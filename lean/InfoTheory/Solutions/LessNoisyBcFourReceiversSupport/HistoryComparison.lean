import Mathlib.Analysis.Convex.Function
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# One-coordinate history comparison for a binary erasure and a binary symmetric channel

A binary history input has probability `t` of its first value. The conditional
probabilities of the current binary symbol are `x` and `y`. The binary erasure
channel reveals the history input with probability `m`. The binary symmetric channel
with reliability `d` reveals it with probability `d` and emits a fair coin otherwise.
-/

open Set

namespace InfoTheory.Solutions.LessNoisyBcFourReceiversSupport

/-- The prior probability of the current symbol. -/
def posteriorMean (t x y : ℝ) : ℝ := t * x + (1 - t) * y

/-- Jensen gap when the history input is fully revealed. -/
def revealGap (f : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  f (posteriorMean t x y) - (t * f x + (1 - t) * f y)

/-- Jensen gap after an erasure channel with survival probability `m`.
The erased branch leaves the prior unchanged. -/
def erasureGap (f : ℝ → ℝ) (m t x y : ℝ) : ℝ := m * revealGap f t x y

private noncomputable def posteriorValue (a b v p : ℝ) : ℝ := (a * v + b * p) / (a + b)

/-- Jensen gap of the two Bayes posteriors after a binary symmetric channel.
For `0 ≤ d < 1`, both output masses are positive even at deterministic priors. -/
noncomputable def symmetricGap (f : ℝ → ℝ) (d t x y : ℝ) : ℝ :=
  let p := posteriorMean t x y
  let n := (1 - d) / 2
  let a := d * t
  let b := d * (1 - t)
  f p - ((a + n) * f (posteriorValue a n x p) + (b + n) * f (posteriorValue b n y p))

private theorem posteriorMean_mem {t x y : ℝ} (ht : t ∈ Icc 0 1)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    posteriorMean t x y ∈ Icc 0 1 :=
  (convex_Icc (0 : ℝ) 1) hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)

private theorem revealGap_nonneg {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    {t x y : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    0 ≤ revealGap f t x y :=
  sub_nonneg.mpr (hf.2 hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring))

private theorem weighted_posterior_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    {a b v p : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hv : v ∈ Icc 0 1) (hp : p ∈ Icc 0 1) :
    a * f v + b * f p ≤ (a + b) * f (posteriorValue a b v p) := by
  have hab := add_pos_of_nonneg_of_pos ha hb
  have h := hf.2 hv hp (div_nonneg ha hab.le) (div_nonneg hb.le hab.le)
    (by rw [← add_div, div_self hab.ne'])
  simp only [smul_eq_mul] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] at h
  simpa only [mul_comm (f (posteriorValue a b v p)) (a + b)] using
    (div_le_iff₀ hab).mp (show (a * f v + b * f p) / (a + b) ≤
      f (posteriorValue a b v p) from h)

/-- Filling erasures with an independent fair coin contracts every concave
posterior gap by at most the survival probability of the erasure channel. -/
theorem symmetricGap_le_revealGap {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    {d t x y : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d < 1) (ht : t ∈ Icc 0 1)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    symmetricGap f d t x y ≤ d * revealGap f t x y := by
  have hn : 0 < (1 - d) / 2 := by linarith
  have hp := posteriorMean_mem ht hx hy
  have h₁ := weighted_posterior_le hf (mul_nonneg hd₀ ht.1) hn hx hp
  have h₂ := weighted_posterior_le hf (mul_nonneg hd₀ (sub_nonneg.mpr ht.2)) hn hy hp
  unfold symmetricGap revealGap
  dsimp only
  ring_nf at h₁ h₂ ⊢
  linarith only [h₁, h₂]

private theorem revealGap_reserve {H g : ℝ → ℝ} {c t x y : ℝ}
    (hreserve : ConcaveOn ℝ (Icc 0 1) (fun p => c * H p - g p))
    (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    revealGap g t x y ≤ c * revealGap H t x y := by
  have h := revealGap_nonneg hreserve ht hx hy
  unfold revealGap at *
  ring_nf at h ⊢
  linarith only [h]

/-- The entropy component pays for the weaker contraction of the concave
remainder. The sharp entropy contraction for this joint law is supplied as
`hsharp` and the envelope's curvature reserve as `hreserve`. -/
theorem erasureGap_sub_symmetricGap_ge {H g : ℝ → ℝ} {m d c weight t x y : ℝ}
    (hH : ConcaveOn ℝ (Icc 0 1) H) (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hreserve : ConcaveOn ℝ (Icc 0 1) (fun p => c * H p - g p))
    (hm : d ^ 2 ≤ m) (hd₀ : 0 ≤ d) (hd₁ : d < 1) (hweight : 1 ≤ weight)
    (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hsharp : symmetricGap H d t x y ≤ d ^ 2 * revealGap H t x y) :
    (m * (m - d ^ 2) - max (d - m) 0 * c) * revealGap H t x y ≤
      erasureGap (fun p => weight * m * H p + g p) m t x y -
        symmetricGap (fun p => weight * m * H p + g p) d t x y := by
  have hm₀ := (sq_nonneg d).trans hm
  have hweight₀ : 0 ≤ weight := by linarith
  have hH₀ := revealGap_nonneg hH ht hx hy
  have hg₀ := revealGap_nonneg hg ht hx hy
  have hEntropy := mul_le_mul_of_nonneg_left hsharp (mul_nonneg hweight₀ hm₀)
  have hRemainder := symmetricGap_le_revealGap hg hd₀ hd₁ ht hx hy
  have hShannonMargin : m * ((m - d ^ 2) * revealGap H t x y) ≤
      weight * (m * ((m - d ^ 2) * revealGap H t x y)) := by
    exact le_mul_of_one_le_left (mul_nonneg hm₀ (mul_nonneg (sub_nonneg.mpr hm) hH₀)) hweight
  have hReserveBound := mul_le_mul_of_nonneg_left (revealGap_reserve hreserve ht hx hy)
    (le_max_right (d - m) 0)
  have hPenalty := mul_le_mul_of_nonneg_right (le_max_left (d - m) 0) hg₀
  unfold erasureGap symmetricGap revealGap at *
  dsimp only at *
  ring_nf at hEntropy hRemainder hShannonMargin hReserveBound hPenalty ⊢
  linarith only [hEntropy, hRemainder, hShannonMargin, hReserveBound, hPenalty]

/-- For chain E the curvature reserve and the sharp entropy contraction imply
a margin of at least one fifteen-hundredth of the entropy gap. -/
theorem chainE_gap_margin {H g : ℝ → ℝ} {weight t x y : ℝ}
    (hH : ConcaveOn ℝ (Icc 0 1) H) (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hreserve : ConcaveOn ℝ (Icc 0 1) (fun p => (7 / 180 : ℝ) * H p - g p))
    (hweight : 1 ≤ weight) (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hsharp : symmetricGap H (4 / 5) t x y ≤ (4 / 5 : ℝ) ^ 2 * revealGap H t x y) :
    revealGap H t x y / 1500 ≤
      erasureGap (fun p => weight * (13 / 20 : ℝ) * H p + g p) (13 / 20) t x y -
        symmetricGap (fun p => weight * (13 / 20 : ℝ) * H p + g p) (4 / 5) t x y := by
  have h := erasureGap_sub_symmetricGap_ge hH hg hreserve
    (m := 13 / 20) (d := 4 / 5) (by norm_num) (by norm_num) (by norm_num) hweight ht hx hy hsharp
  norm_num [max_def] at h
  simpa only [div_eq_mul_inv, one_mul, mul_comm (revealGap H t x y)] using h

run_cmd do
  for result in #[``symmetricGap_le_revealGap, ``erasureGap_sub_symmetricGap_ge,
      ``chainE_gap_margin] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.LessNoisyBcFourReceiversSupport
