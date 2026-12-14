import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Certificates
import InfoTheory.Solutions.UndetectedErrorExponentDmcSupport.ProductVariance

/-! The score oscillation and the second-moment estimate of Lemma 2. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

open InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
open InfoTheory.Solutions.UndetectedErrorExponentDmcSupport

variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

def wordScore (s : X → Y → ℝ) (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ i, s (x i) (y i)

def wordAdvantage (s : X → Y → ℝ) (x z : Fin n → X) (y : Fin n → Y) : ℝ :=
  wordScore s z y - wordScore s x y

/-- The maximal row-pair oscillation of the log score (the manuscript's (B)). -/
noncomputable def scoreOscillation [Nonempty X] [Nonempty Y] (s : X → Y → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun xz : X × X =>
    Finset.univ.sup' Finset.univ_nonempty (scoreDiff s xz.1 xz.2) -
      Finset.univ.inf' Finset.univ_nonempty (scoreDiff s xz.1 xz.2)

private theorem scoreDiff_oscillation [Nonempty X] [Nonempty Y]
    (s : X → Y → ℝ) (x z : X) (y v : Y) :
    scoreDiff s x z y - scoreDiff s x z v ≤ scoreOscillation s := by
  classical
  apply le_trans (sub_le_sub (Finset.le_sup' (f := scoreDiff s x z) (Finset.mem_univ y))
    (Finset.inf'_le (f := scoreDiff s x z) (Finset.mem_univ v)))
  exact Finset.le_sup' (f := fun xz : X × X =>
    Finset.univ.sup' Finset.univ_nonempty (scoreDiff s xz.1 xz.2) -
      Finset.univ.inf' Finset.univ_nonempty (scoreDiff s xz.1 xz.2)) (Finset.mem_univ (x,z))

private theorem wordAdvantage_oscillation [Nonempty X] [Nonempty Y]
    (s : X → Y → ℝ) (x z : Fin n → X) (i : Fin n) (y v : Fin n → Y)
    (h : ∀ j, j ≠ i → y j = v j) :
    wordAdvantage s x z y - wordAdvantage s x z v ≤ scoreOscillation s := by
  have he (w : Fin n → Y) : wordAdvantage s x z w = ∑ j, scoreDiff s (x j) (z j) (w j) := by
    simp [wordAdvantage, wordScore, scoreDiff, Finset.sum_sub_distrib]
  rw [he, he, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · apply scoreDiff_oscillation
  · intro j _ hj
    simp [h j hj]
  · simp

/-- (G_x(y)) is the largest score advantage over (x) within the same code. -/
noncomputable def largestAdvantage (s : X → Y → ℝ) (C : Finset (Fin n → X))
    {x : Fin n → X} (hx : x ∈ C) (y : Fin n → Y) : ℝ :=
  C.sup' ⟨x, hx⟩ (fun z => wordAdvantage s x z y)

/-- The pessimistic-tie error event of an accepted codeword. -/
def scoreErrorEvent (s : X → Y → ℝ) (C : Finset (Fin n → X)) (x : Fin n → X)
    (y : Fin n → Y) : Prop :=
  ∃ z ∈ C, z ≠ x ∧ 0 ≤ wordAdvantage s x z y

theorem wordAdvantage_le_largest (s : X → Y → ℝ) (C : Finset (Fin n → X))
    {x z : Fin n → X} (hx : x ∈ C) (hz : z ∈ C) (y : Fin n → Y) :
    wordAdvantage s x z y ≤ largestAdvantage s C hx y :=
  Finset.le_sup' (fun w => wordAdvantage s x w y) hz

private theorem largestAdvantage_nonneg (s : X → Y → ℝ) (C : Finset (Fin n → X))
    {x : Fin n → X} (hx : x ∈ C) (y : Fin n → Y) : 0 ≤ largestAdvantage s C hx y := by
  simpa [wordAdvantage] using wordAdvantage_le_largest s C hx hx y

private theorem largestAdvantage_pos_imp_error (s : X → Y → ℝ)
    (C : Finset (Fin n → X)) {x : Fin n → X} (hx : x ∈ C) (y : Fin n → Y)
    (h : 0 < largestAdvantage s C hx y) : scoreErrorEvent s C x y := by
  obtain ⟨z, hz, heq⟩ := Finset.exists_mem_eq_sup' (s := C) (H := ⟨x, hx⟩)
    (fun z => wordAdvantage s x z y)
  have hp : 0 < wordAdvantage s x z y := heq ▸ h
  refine ⟨z, hz, ?_, hp.le⟩
  rintro rfl
  simpa [wordAdvantage] using hp

private theorem largestAdvantage_oscillation [Nonempty X] [Nonempty Y]
    (s : X → Y → ℝ) (C : Finset (Fin n → X)) {x : Fin n → X} (hx : x ∈ C)
    (i : Fin n) (y v : Fin n → Y) (h : ∀ j, j ≠ i → y j = v j) :
    |largestAdvantage s C hx y - largestAdvantage s C hx v| ≤ scoreOscillation s := by
  have oneSide (a b : Fin n → Y) (hab : ∀ j, j ≠ i → a j = b j) :
      largestAdvantage s C hx a - largestAdvantage s C hx b ≤ scoreOscillation s := by
    apply sub_le_iff_le_add.mpr
    apply Finset.sup'_le
    intro z hz
    exact (sub_le_iff_le_add.mp (wordAdvantage_oscillation s x z i a b hab)).trans
      (add_le_add_right (wordAdvantage_le_largest s C hx hz b) _)
  rw [abs_le]
  exact ⟨by linarith [oneSide v y (fun j hj => (h j hj).symm)], oneSide y v h⟩

private theorem pmean_le_of_rare_positive (q : Fin n → Y → ℝ) (hq : IsLaw q)
    (g : (Fin n → Y) → ℝ) (hg : ∀ y, 0 ≤ g y) {B p : ℝ} (hB : 0 ≤ B)
    (hp : p < 1) (hprob : pprob q (fun y => 0 < g y) ≤ p)
    (hvar : pmean q (fun y => (g y - pmean q g) ^ 2) ≤ (n : ℝ) * B ^ 2) :
    pmean q g ≤ B * Real.sqrt ((n : ℝ) * p / (1 - p)) := by
  classical
  let π := pprob q (fun y => 0 < g y)
  let m := pmean q g
  have hp₀ : 0 ≤ p := (pprob_nonneg hq _).trans hprob
  have hcs : m ^ 2 ≤ pmean q (fun y => g y ^ 2) * π := by
    simp only [m, π, pprob, pmean]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun y _ => mul_nonneg (pmass_nonneg hq y) (sq_nonneg _))
      (fun y _ => mul_nonneg (pmass_nonneg hq y) (by split <;> norm_num)) ?_
    intro y _
    by_cases hy : 0 < g y
    · rw [if_pos hy]
      ring_nf <;> exact le_rfl
    · have hz : g y = 0 := le_antisymm (le_of_not_gt hy) (hg y)
      simp [hz]
  have hv : pmean q (fun y => g y ^ 2) - m ^ 2 ≤ (n : ℝ) * B ^ 2 := by
    unfold pmean at hvar ⊢
    change (∑ y, pmass q y * (g y - m) ^ 2) ≤ _ at hvar
    have he (y : Fin n → Y) :
        pmass q y * (g y - m) ^ 2 =
          pmass q y * g y ^ 2 - (pmass q y * g y) * (2 * m) + pmass q y * m ^ 2 := by
      ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      pmass_sum hq, one_mul] at hvar
    change (∑ y, pmass q y * g y ^ 2) - m * (2 * m) + m ^ 2 ≤ _ at hvar
    nlinarith
  have hg₂ : 0 ≤ pmean q (fun y => g y ^ 2) := pmean_nonneg hq (fun y => sq_nonneg _)
  have hm : m ^ 2 ≤ (B * Real.sqrt ((n : ℝ) * p / (1 - p))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h := hcs.trans (mul_le_mul_of_nonneg_left hprob hg₂)
    have hb := mul_le_mul_of_nonneg_right hv hp₀
    have hmul : m ^ 2 * (1 - p) ≤ (n : ℝ) * B ^ 2 * p := by nlinarith only [h, hb]
    simp only [← mul_div_assoc]
    rw [le_div_iff₀ (sub_pos.mpr hp)]
    nlinarith only [hmul]
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hm

/-- Lemma 2. The channel is the product law after redrawing, and the last
hypothesis is its error-event bound from Lemma 1. -/
theorem secondMomentAdvantage [Nonempty X] [Nonempty Y]
    (s : X → Y → ℝ) (C : Finset (Fin n → X)) (U : DMC X Y)
    {x : Fin n → X} (hx : x ∈ C) {p : ℝ} (hp : p < 1)
    (herror : pprob (outLaw U x) (scoreErrorEvent s C x) ≤ p) :
    pmean (outLaw U x) (largestAdvantage s C hx) ≤
      scoreOscillation s * Real.sqrt ((n : ℝ) * p / (1 - p)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hB : 0 ≤ scoreOscillation s := by simpa using scoreDiff_oscillation s x₀ x₀ y₀ y₀
  refine pmean_le_of_rare_positive _ (outLaw_isLaw U x) _ (largestAdvantage_nonneg s C hx)
    hB hp ((pprob_mono (outLaw_isLaw U x) (largestAdvantage_pos_imp_error s C hx)).trans herror) ?_
  exact pmean_variance_le_of_coordinate_oscillation (outLaw_isLaw U x) _
    (largestAdvantage_oscillation s C hx)

end InfoTheory.PaperProofs.MismatchMultiletterLM
