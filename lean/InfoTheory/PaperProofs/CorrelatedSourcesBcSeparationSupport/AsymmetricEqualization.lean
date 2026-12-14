import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! Feasible-point equalization for the two asymmetric separation programs. -/

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

/-- The three entropies used as coefficients of the separation programs. -/
structure LPEntropies where
  h₁ : ℝ
  h₂ : ℝ
  h₁₂ : ℝ

namespace LPEntropies

def a (h : LPEntropies) : ℝ := h.h₁₂ - h.h₂

def b (h : LPEntropies) : ℝ := h.h₁₂ - h.h₁

def i (h : LPEntropies) : ℝ := h.h₁ + h.h₂ - h.h₁₂

def InOpenCone (h : LPEntropies) : Prop := 0 < h.a ∧ 0 < h.b ∧ 0 < h.i

theorem h₁_pos {h : LPEntropies} (hh : h.InOpenCone) : 0 < h.h₁ := by
  rcases hh with ⟨ha, _, hi⟩
  dsimp [a, i] at ha hi
  linarith

theorem h₂_pos {h : LPEntropies} (hh : h.InOpenCone) : 0 < h.h₂ := by
  rcases hh with ⟨_, hb, hi⟩
  dsimp [b, i] at hb hi
  linarith

theorem h₁₂_pos {h : LPEntropies} (hh : h.InOpenCone) : 0 < h.h₁₂ := by
  have ha := hh.1
  dsimp [a] at ha
  linarith [h.h₂_pos hh]

end LPEntropies

def lpObjective (ν : Fin 4 → ℝ) : ℝ := ν 0 + ν 1 + ν 2 + ν 3

def lpSimplex (μ : Fin 4 → ℝ) : Prop := (∀ j, 0 ≤ μ j) ∧ lpObjective μ = 1

def lpDemand0 (h : LPEntropies) (ν : Fin 4 → ℝ) : ℝ :=
  ν 1 * h.h₁ + ν 2 * h.h₂ + ν 3 * h.h₁₂

def lpDemand1 (h : LPEntropies) (ν : Fin 4 → ℝ) : ℝ := ν 0 * h.h₁ + ν 2 * h.a

def lpDemand2 (h : LPEntropies) (ν : Fin 4 → ℝ) : ℝ := ν 0 * h.h₂ + ν 1 * h.b

def lpReceiver1 (h : LPEntropies) (μ : Fin 4 → ℝ) : ℝ := h.h₁ - μ 0 * h.h₁ - μ 2 * h.a

def lpReceiver2 (h : LPEntropies) (μ : Fin 4 → ℝ) : ℝ := h.h₂ - μ 0 * h.h₂ - μ 1 * h.b

def lpJoint (h : LPEntropies) (μ : Fin 4 → ℝ) : ℝ :=
  μ 0 * h.h₁₂ + μ 1 * h.b + μ 2 * h.a

/-- On the simplex, the receiver expressions equal the printed phase sums. -/
theorem lpReceivers_eq_phase {h : LPEntropies} {μ : Fin 4 → ℝ} (hμ : lpSimplex μ) :
    lpReceiver1 h μ = μ 1 * h.h₁ + μ 2 * h.i + μ 3 * h.h₁ ∧
    lpReceiver2 h μ = μ 1 * h.i + μ 2 * h.h₂ + μ 3 * h.h₂ := by
  have hs := hμ.2
  unfold lpObjective at hs
  constructor
  · unfold lpReceiver1 LPEntropies.a LPEntropies.i
    linear_combination -h.h₁ * hs
  · unfold lpReceiver2 LPEntropies.b LPEntropies.i
    linear_combination -h.h₂ * hs

/-- The twelve-variable asymmetric separation program, with both common-message
constraints written using the equivalent receiver expressions on the simplex. -/
structure KappaFeasible (h : LPEntropies) (ν μ : Fin 4 → ℝ) (s₁ s₂ p₁ p₂ : ℝ) : Prop where
  weight_nonneg : ∀ j, 0 ≤ ν j
  fractions : lpSimplex μ
  split1_nonneg : 0 ≤ s₁
  split2_nonneg : 0 ≤ s₂
  private1_nonneg : 0 ≤ p₁
  private2_nonneg : 0 ≤ p₂
  common1 : lpDemand0 h ν + s₁ + s₂ ≤ lpReceiver1 h μ
  common2 : lpDemand0 h ν + s₁ + s₂ ≤ lpReceiver2 h μ
  private1 : lpDemand1 h ν ≤ s₁ + p₁ + μ 2 * h.a
  private2 : lpDemand2 h ν ≤ s₂ + p₂ + μ 1 * h.b
  hash1 : p₁ ≤ μ 0 * h.h₁
  hash2 : p₂ ≤ μ 0 * h.h₂
  hashSum : p₁ + p₂ ≤ μ 0 * h.h₁₂

/-- The four Han-program constraints, together with the weight and simplex domains. -/
def HanFeasible (h : LPEntropies) (ν μ : Fin 4 → ℝ) : Prop :=
  (∀ j, 0 ≤ ν j) ∧ lpSimplex μ ∧
  lpDemand0 h ν ≤ min (lpReceiver1 h μ) (lpReceiver2 h μ) ∧
  lpDemand0 h ν + lpDemand1 h ν ≤ h.h₁ ∧
  lpDemand0 h ν + lpDemand2 h ν ≤ h.h₂ ∧
  lpDemand0 h ν + lpDemand1 h ν + lpDemand2 h ν ≤
    min (lpReceiver1 h μ) (lpReceiver2 h μ) + lpJoint h μ

private theorem kappa_to_han {h ν μ s₁ s₂ p₁ p₂} (hf : KappaFeasible h ν μ s₁ s₂ p₁ p₂) :
    HanFeasible h ν μ := by
  have hs₁ := hf.split1_nonneg
  have hs₂ := hf.split2_nonneg
  have hc₁ := hf.common1
  have hc₂ := hf.common2
  have hp₁ := hf.private1
  have hp₂ := hf.private2
  have h₁ := hf.hash1
  have h₂ := hf.hash2
  have h₁₂ := hf.hashSum
  refine ⟨hf.weight_nonneg, hf.fractions, le_min (by linarith) (by linarith), ?_, ?_, ?_⟩
  · unfold lpReceiver1 at hc₁
    linarith
  · unfold lpReceiver2 at hc₂
    linarith
  · unfold lpJoint
    rcases le_total (lpReceiver1 h μ) (lpReceiver2 h μ) with hc | hc
    · rw [min_eq_left hc]
      linarith
    · rw [min_eq_right hc]
      linarith

private theorem simplex_le_one {μ : Fin 4 → ℝ} (hμ : lpSimplex μ) (j : Fin 4) :
    μ j ≤ 1 := by
  obtain ⟨hn, hs⟩ := hμ
  unfold lpObjective at hs
  fin_cases j
  · change μ 0 ≤ 1
    linarith only [hs, hn 1, hn 2, hn 3]
  · change μ 1 ≤ 1
    linarith only [hs, hn 0, hn 2, hn 3]
  · change μ 2 ≤ 1
    linarith only [hs, hn 0, hn 1, hn 3]
  · change μ 3 ≤ 1
    linarith only [hs, hn 0, hn 1, hn 2]

private theorem lpReceiver1_le {h μ} (hh : h.InOpenCone) (hμ : lpSimplex μ) :
    lpReceiver1 h μ ≤ h.h₁ := by
  unfold lpReceiver1
  linarith only [mul_nonneg (hμ.1 0) (h.h₁_pos hh).le, mul_nonneg (hμ.1 2) hh.1.le]

private theorem lpReceiver2_le {h μ} (hh : h.InOpenCone) (hμ : lpSimplex μ) :
    lpReceiver2 h μ ≤ h.h₂ := by
  unfold lpReceiver2
  linarith only [mul_nonneg (hμ.1 0) (h.h₂_pos hh).le, mul_nonneg (hμ.1 1) hh.2.1.le]

private theorem lpReceiver1_add_joint_le {h μ} (hh : h.InOpenCone) (hμ : lpSimplex μ) :
    lpReceiver1 h μ + lpJoint h μ ≤ h.h₁₂ := by
  obtain ⟨hn, hs⟩ := hμ
  unfold lpObjective at hs
  have hmass : μ 0 + μ 1 ≤ 1 := by linarith [hn 2, hn 3]
  have hm := mul_le_mul_of_nonneg_right hmass hh.2.1.le
  unfold lpReceiver1 lpJoint LPEntropies.b at *
  nlinarith only [hm]

private theorem lpReceiver2_add_joint_le {h μ} (hh : h.InOpenCone) (hμ : lpSimplex μ) :
    lpReceiver2 h μ + lpJoint h μ ≤ h.h₁₂ := by
  obtain ⟨hn, hs⟩ := hμ
  unfold lpObjective at hs
  have hmass : μ 0 + μ 2 ≤ 1 := by linarith [hn 1, hn 3]
  have hm := mul_le_mul_of_nonneg_right hmass hh.1.le
  unfold lpReceiver2 lpJoint LPEntropies.a at *
  nlinarith only [hm]

/-- Moving toward a simplex vertex produces equal receiver rates while retaining
the same source weights and all Han-program constraints. -/
private theorem han_equalize {h ν μ} (hh : h.InOpenCone) (hf : HanFeasible h ν μ) :
    ∃ μ', HanFeasible h ν μ' ∧ lpReceiver1 h μ' = lpReceiver2 h μ' := by
  obtain ⟨hn, hμ, hc, h₁, h₂, ht⟩ := hf
  by_cases he : lpReceiver1 h μ = lpReceiver2 h μ
  · exact ⟨μ, ⟨hn, hμ, hc, h₁, h₂, ht⟩, he⟩
  let r₁ := lpReceiver1 h μ
  let r₂ := lpReceiver2 h μ
  let e := lpJoint h μ
  have hsum := hμ.2
  unfold lpObjective at hsum
  rcases lt_or_gt_of_ne he with hlt | hgt
  · let g := r₂ - r₁
    have hg : 0 < g := sub_pos.mpr hlt
    let t := g / (g + h.a)
    have ht₀ : 0 ≤ t := div_nonneg hg.le (add_pos hg hh.1).le
    have ht₁ : t ≤ 1 := (div_le_one (add_pos hg hh.1)).mpr (by linarith [hh.1])
    have hcross : t * (g + h.a) = g := div_mul_cancel₀ _ (add_pos hg hh.1).ne'
    let μ' : Fin 4 → ℝ := ![(1-t)*μ 0, (1-t)*μ 1+t, (1-t)*μ 2, (1-t)*μ 3]
    have hμ' : lpSimplex μ' := by
      constructor
      · intro j
        fin_cases j
        · change 0 ≤ (1-t)*μ 0
          exact mul_nonneg (sub_nonneg.mpr ht₁) (hμ.1 0)
        · change 0 ≤ (1-t)*μ 1+t
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hμ.1 1)) ht₀
        · change 0 ≤ (1-t)*μ 2
          exact mul_nonneg (sub_nonneg.mpr ht₁) (hμ.1 2)
        · change 0 ≤ (1-t)*μ 3
          exact mul_nonneg (sub_nonneg.mpr ht₁) (hμ.1 3)
      · change (1-t)*μ 0 + ((1-t)*μ 1+t) + (1-t)*μ 2 + (1-t)*μ 3 = 1
        linear_combination (1-t) * hsum
    have hr₁ : lpReceiver1 h μ' = (1-t)*r₁ + t*h.h₁ := by
      dsimp [lpReceiver1, μ', r₁]
      ring
    have hr₂ : lpReceiver2 h μ' = (1-t)*r₂ + t*(h.h₂-h.b) := by
      dsimp [lpReceiver2, μ', r₂]
      ring
    have he' : lpJoint h μ' = (1-t)*e + t*h.b := by
      dsimp [lpJoint, μ', e]
      ring
    have heq : lpReceiver1 h μ' = lpReceiver2 h μ' := by
      rw [hr₁, hr₂]
      dsimp [g, LPEntropies.a] at hcross
      unfold LPEntropies.b
      linear_combination hcross
    have hr : r₁ ≤ lpReceiver1 h μ' := by
      rw [hr₁]
      nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr (lpReceiver1_le hh hμ))]
    have hs : r₁ + e ≤ lpReceiver1 h μ' + lpJoint h μ' := by
      rw [hr₁, he']
      have hb : h.h₁ + h.b = h.h₁₂ := by simp [LPEntropies.b]
      have hbound : r₁ + e ≤ h.h₁ + h.b :=
        hb ▸ lpReceiver1_add_joint_le hh hμ
      nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr hbound)]
    refine ⟨μ', ⟨hn, hμ', ?_, h₁, h₂, ?_⟩, heq⟩
    · rw [← heq, min_self]
      exact ((le_min_iff.mp hc).1).trans hr
    · rw [← heq, min_self]
      exact (ht.trans (add_le_add_left (min_le_left _ _) _)).trans hs
  · let g := r₁ - r₂
    have hg : 0 < g := sub_pos.mpr hgt
    let t := g / (g + h.b)
    have ht₀ : 0 ≤ t := div_nonneg hg.le (add_pos hg hh.2.1).le
    have ht₁ : t ≤ 1 := (div_le_one (add_pos hg hh.2.1)).mpr (by linarith [hh.2.1])
    have hcross : t * (g + h.b) = g := div_mul_cancel₀ _ (add_pos hg hh.2.1).ne'
    let μ' : Fin 4 → ℝ := ![(1-t)*μ 0, (1-t)*μ 1, (1-t)*μ 2+t, (1-t)*μ 3]
    have hμ' : lpSimplex μ' := by
      constructor
      · intro j
        fin_cases j
        · change 0 ≤ (1-t)*μ 0
          exact mul_nonneg (sub_nonneg.mpr ht₁) (hμ.1 0)
        · change 0 ≤ (1-t)*μ 1
          exact mul_nonneg (sub_nonneg.mpr ht₁) (hμ.1 1)
        · change 0 ≤ (1-t)*μ 2+t
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hμ.1 2)) ht₀
        · change 0 ≤ (1-t)*μ 3
          exact mul_nonneg (sub_nonneg.mpr ht₁) (hμ.1 3)
      · change (1-t)*μ 0 + (1-t)*μ 1 + ((1-t)*μ 2+t) + (1-t)*μ 3 = 1
        linear_combination (1-t) * hsum
    have hr₁ : lpReceiver1 h μ' = (1-t)*r₁ + t*(h.h₁-h.a) := by
      dsimp [lpReceiver1, μ', r₁]
      ring
    have hr₂ : lpReceiver2 h μ' = (1-t)*r₂ + t*h.h₂ := by
      dsimp [lpReceiver2, μ', r₂]
      ring
    have he' : lpJoint h μ' = (1-t)*e + t*h.a := by
      dsimp [lpJoint, μ', e]
      ring
    have heq : lpReceiver1 h μ' = lpReceiver2 h μ' := by
      rw [hr₁, hr₂]
      dsimp [g, LPEntropies.b] at hcross
      unfold LPEntropies.a
      linear_combination -hcross
    have hr : r₂ ≤ lpReceiver2 h μ' := by
      rw [hr₂]
      nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr (lpReceiver2_le hh hμ))]
    have hs : r₂ + e ≤ lpReceiver2 h μ' + lpJoint h μ' := by
      rw [hr₂, he']
      have ha : h.h₂ + h.a = h.h₁₂ := by simp [LPEntropies.a]
      have hbound : r₂ + e ≤ h.h₂ + h.a :=
        ha ▸ lpReceiver2_add_joint_le hh hμ
      nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr hbound)]
    refine ⟨μ', ⟨hn, hμ', ?_, h₁, h₂, ?_⟩, heq⟩
    · rw [heq, min_self]
      exact ((le_min_iff.mp hc).2).trans hr
    · rw [heq, min_self]
      exact (ht.trans (add_le_add_left (min_le_right _ _) _)).trans hs

/-- Greedy allocation in the hashing pentagon leaves a combined residual demand
within the common-message budget. -/
private theorem lp_hash_alloc {x₁ x₂ A B C σ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAC : A ≤ C) (hCAB : C ≤ A+B)
    (hσ : 0 ≤ σ) (h₁ : x₁ ≤ A+σ) (h₂ : x₂ ≤ B+σ) (h₁₂ : x₁+x₂ ≤ C+σ) :
    ∃ p₁ p₂ : ℝ, 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ p₁ ≤ x₁ ∧ p₂ ≤ x₂ ∧
      p₁ ≤ A ∧ p₂ ≤ B ∧ p₁+p₂ ≤ C ∧ (x₁-p₁)+(x₂-p₂) ≤ σ := by
  let p₁ := min x₁ A
  let p₂ := min (min x₂ B) (C-p₁)
  have hpA : p₁ ≤ A := min_le_right ..
  refine ⟨p₁, p₂, le_min hx₁ hA, le_min (le_min hx₂ hB) (by linarith),
    min_le_left .., (min_le_left ..).trans (min_le_left ..), hpA,
    (min_le_left ..).trans (min_le_right ..), ?_, ?_⟩
  · have hpC : p₂ ≤ C-p₁ := min_le_right ..
    linarith
  · dsimp [p₂]
    rcases le_total (min x₂ B) (C-p₁) with hcap | hcap
    · rw [min_eq_left hcap]
      rcases le_total x₁ A with hA' | hA' <;> rcases le_total x₂ B with hB' | hB'
      · simp only [p₁, min_eq_left hA', min_eq_left hB']; linarith
      · simp only [p₁, min_eq_left hA', min_eq_right hB']; linarith
      · simp only [p₁, min_eq_right hA', min_eq_left hB']; linarith
      · simp only [p₁, min_eq_right hA', min_eq_right hB'] at hcap ⊢
        linarith
    · rw [min_eq_right hcap]
      linarith

private theorem han_to_kappa_equal_receivers {h ν μ} (hh : h.InOpenCone)
    (hf : HanFeasible h ν μ) (he : lpReceiver1 h μ = lpReceiver2 h μ) :
    ∃ s₁ s₂ p₁ p₂, KappaFeasible h ν μ s₁ s₂ p₁ p₂ := by
  obtain ⟨hn, hμ, hc, h₁, h₂, ht⟩ := hf
  rw [← he, min_self] at hc ht
  let σ := lpReceiver1 h μ - lpDemand0 h ν
  let z₁ := lpDemand1 h ν - μ 2 * h.a
  let z₂ := lpDemand2 h ν - μ 1 * h.b
  let x₁ := max z₁ 0
  let x₂ := max z₂ 0
  let A := μ 0 * h.h₁
  let B := μ 0 * h.h₂
  let C := μ 0 * h.h₁₂
  have hσ : 0 ≤ σ := sub_nonneg.mpr hc
  have hA : 0 ≤ A := mul_nonneg (hμ.1 0) (h.h₁_pos hh).le
  have hB : 0 ≤ B := mul_nonneg (hμ.1 0) (h.h₂_pos hh).le
  have hAC : A ≤ C := mul_le_mul_of_nonneg_left (sub_nonneg.mp hh.2.1.le) (hμ.1 0)
  have hBC : B ≤ C := mul_le_mul_of_nonneg_left (sub_nonneg.mp hh.1.le) (hμ.1 0)
  have hCAB : C ≤ A + B := by
    have hm := mul_le_mul_of_nonneg_left (sub_nonneg.mp hh.2.2.le) (hμ.1 0)
    simpa [A, B, C, mul_add] using hm
  have hz₁ : z₁ ≤ A + σ := by
    dsimp [z₁, A, σ, lpReceiver1]
    linarith
  have hz₂ : z₂ ≤ B + σ := by
    dsimp [z₂, B, σ]
    rw [he]
    unfold lpReceiver2
    linarith
  have hz₁₂ : z₁ + z₂ ≤ C + σ := by
    dsimp [z₁, z₂, C, σ]
    unfold lpJoint at ht
    linarith
  have hx₁ : x₁ ≤ A + σ := max_le hz₁ (add_nonneg hA hσ)
  have hx₂ : x₂ ≤ B + σ := max_le hz₂ (add_nonneg hB hσ)
  have hx₁₂ : x₁ + x₂ ≤ C + σ := by
    dsimp [x₁, x₂]
    rcases le_total z₁ 0 with h₁' | h₁' <;> rcases le_total z₂ 0 with h₂' | h₂'
    · rw [max_eq_right h₁', max_eq_right h₂']; linarith
    · rw [max_eq_right h₁', max_eq_left h₂']; linarith
    · rw [max_eq_left h₁', max_eq_right h₂']; linarith
    · rwa [max_eq_left h₁', max_eq_left h₂']
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁x, hp₂x, hpA, hpB, hpC, hsplit⟩ :=
    lp_hash_alloc (le_max_right ..) (le_max_right ..) hA hB hAC hCAB hσ hx₁ hx₂ hx₁₂
  refine ⟨x₁-p₁, x₂-p₂, p₁, p₂, hn, hμ, sub_nonneg.mpr hp₁x, sub_nonneg.mpr hp₂x,
    hp₁, hp₂, ?_, ?_, ?_, ?_, hpA, hpB, hpC⟩
  · dsimp [σ] at hsplit
    linarith
  · rw [← he]
    dsimp [σ] at hsplit
    linarith
  · have hz : z₁ ≤ x₁ := le_max_left ..
    dsimp [z₁] at hz
    linarith
  · have hz : z₂ ≤ x₂ := le_max_left ..
    dsimp [z₂] at hz
    linarith

/-- The two programs have the same feasible source weights on the open entropy cone. -/
theorem asymmetricLp_feasible_source_iff {h : LPEntropies} (hh : h.InOpenCone) (ν : Fin 4 → ℝ) :
    (∃ μ s₁ s₂ p₁ p₂, KappaFeasible h ν μ s₁ s₂ p₁ p₂) ↔ ∃ μ, HanFeasible h ν μ := by
  constructor
  · rintro ⟨μ, s₁, s₂, p₁, p₂, hf⟩
    exact ⟨μ, kappa_to_han hf⟩
  · rintro ⟨μ, hf⟩
    obtain ⟨μ', hf', he⟩ := han_equalize hh hf
    exact ⟨μ', han_to_kappa_equal_receivers hh hf' he⟩


/-- Feasible objective values for the twelve-variable program. -/
def kappaObjectives (h : LPEntropies) : Set ℝ :=
  {v | ∃ ν μ s₁ s₂ p₁ p₂, KappaFeasible h ν μ s₁ s₂ p₁ p₂ ∧ v = lpObjective ν}

/-- Feasible objective values for the Han program. -/
def hanObjectives (h : LPEntropies) : Set ℝ :=
  {v | ∃ ν μ, HanFeasible h ν μ ∧ v = lpObjective ν}

noncomputable def kappaLP (h : LPEntropies) : ℝ := sSup (kappaObjectives h)

noncomputable def hanLP (h : LPEntropies) : ℝ := sSup (hanObjectives h)

private theorem objectives_eq {h : LPEntropies} (hh : h.InOpenCone) :
    kappaObjectives h = hanObjectives h := by
  ext v
  constructor
  · rintro ⟨ν, μ, s₁, s₂, p₁, p₂, hf, rfl⟩
    exact ⟨ν, μ, kappa_to_han hf, rfl⟩
  · rintro ⟨ν, μ, hf, rfl⟩
    obtain ⟨μ', s₁, s₂, p₁, p₂, hf'⟩ := (asymmetricLp_feasible_source_iff hh ν).mpr ⟨μ, hf⟩
    exact ⟨ν, μ', s₁, s₂, p₁, p₂, hf', rfl⟩

/-- The two programs have the same value for every triple in the open entropy cone. -/
theorem asymmetricLp_equalization {h : LPEntropies} (hh : h.InOpenCone) :
    kappaLP h = hanLP h := by
  unfold kappaLP hanLP
  rw [objectives_eq hh]

private theorem han_source_le_one {h ν μ} (hh : h.InOpenCone) (hf : HanFeasible h ν μ)
    (j : Fin 4) : ν j ≤ 1 := by
  obtain ⟨hn, _, hc, h₁, h₂, _⟩ := hf
  have h11 := h.h₁_pos hh
  have h22 := h.h₂_pos hh
  have h12 := h.h₁₂_pos hh
  have h₀₁ : 0 ≤ ν 1 * h.h₁ := mul_nonneg (hn 1) h11.le
  have h₀₂ : 0 ≤ ν 2 * h.h₂ := mul_nonneg (hn 2) h22.le
  have h₀₃ : 0 ≤ ν 3 * h.h₁₂ := mul_nonneg (hn 3) h12.le
  have hd₁ := mul_nonneg (hn 2) hh.1.le
  have hd₂ := mul_nonneg (hn 1) hh.2.1.le
  have hd₀ := mul_nonneg (hn 0) h11.le
  have hd₀' := mul_nonneg (hn 0) h22.le
  simp only [lpDemand0, lpDemand1, lpDemand2] at h₁ h₂
  fin_cases j
  · change ν 0 ≤ 1
    exact (mul_le_mul_iff_of_pos_right h11).mp (by linarith)
  · change ν 1 ≤ 1
    exact (mul_le_mul_iff_of_pos_right h11).mp (by linarith)
  · change ν 2 ≤ 1
    exact (mul_le_mul_iff_of_pos_right h22).mp (by linarith)
  · change ν 3 ≤ 1
    have hb := hh.2.1
    unfold LPEntropies.b at hb
    exact (mul_le_mul_iff_of_pos_right h12).mp (by linarith)

/-- The finite-dimensional Han feasible set has a maximum, which lifts to
an attained maximum of the twelve-variable program. -/
theorem asymmetricLp_attained {h : LPEntropies} (hh : h.InOpenCone) :
    IsGreatest (kappaObjectives h) (kappaLP h) ∧ IsGreatest (hanObjectives h) (hanLP h) := by
  let S : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := {x | HanFeasible h x.1 x.2}
  have hclosed : IsClosed S := by
    dsimp only [S, HanFeasible, lpSimplex]
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Set.ofPred_and]
    repeat' apply IsClosed.inter
    all_goals first | apply isClosed_le | apply isClosed_eq
    all_goals
      try simp only [lpObjective, lpDemand0, lpDemand1, lpDemand2, lpReceiver1, lpReceiver2, lpJoint]
      fun_prop
  have hcompact : IsCompact S := by
    refine (isCompact_Icc (a := ((0 : Fin 4 → ℝ), (0 : Fin 4 → ℝ))) (b := (1, 1))).of_isClosed_subset hclosed ?_
    intro x hx
    have hf : HanFeasible h x.1 x.2 := hx
    exact ⟨⟨hf.1, hf.2.1.1⟩, ⟨han_source_le_one hh hf, simplex_le_one hf.2.1⟩⟩
  have himage : (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => lpObjective x.1) '' S =
      hanObjectives h := by
    ext v
    constructor
    · rintro ⟨⟨ν, μ⟩, hf, rfl⟩
      exact ⟨ν, μ, hf, rfl⟩
    · rintro ⟨ν, μ, hf, rfl⟩
      exact ⟨(ν, μ), hf, rfl⟩
  have hcompact' : IsCompact (hanObjectives h) := by
    rw [← himage]
    exact hcompact.image (by unfold lpObjective; fun_prop)
  have hne : (hanObjectives h).Nonempty := by
    refine ⟨0, 0, ![1, 0, 0, 0], ?_, by simp [lpObjective]⟩
    have h₁ := h.h₁_pos hh
    have h₂ := h.h₂_pos hh
    have h₁₂ := h.h₁₂_pos hh
    simp [HanFeasible, lpSimplex, lpObjective, lpDemand0, lpDemand1, lpDemand2,
      lpReceiver1, lpReceiver2, lpJoint, Fin.forall_fin_succ, h₁.le, h₂.le, h₁₂.le]
  obtain ⟨v, hv⟩ := hcompact'.exists_isGreatest hne
  have hg : IsGreatest (hanObjectives h) (hanLP h) := by
    rw [hanLP, hv.csSup_eq]
    exact hv
  exact ⟨by rw [objectives_eq hh, asymmetricLp_equalization hh]; exact hg, hg⟩

private theorem diagonal_han_upper {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < 2)
    {ν μ : Fin 4 → ℝ} (hf : HanFeasible ⟨1, 1, t⟩ ν μ) :
    lpObjective ν ≤ max (t / 2) ((t ^ 2 - 4 * t + 7) / 4) := by
  let h : LPEntropies := ⟨1, 1, t⟩
  let d0 := lpDemand0 h ν
  let d1 := lpDemand1 h ν
  let d2 := lpDemand2 h ν
  let r1 := lpReceiver1 h μ
  let r2 := lpReceiver2 h μ
  let E := lpJoint h μ
  let B := max (t / 2) ((t ^ 2 - 4 * t + 7) / 4)
  obtain ⟨hn, hμ, hc, _, _, ht⟩ := hf
  change d0 ≤ min r1 r2 at hc
  change d0 + d1 + d2 ≤ min r1 r2 + E at ht
  have havg : min r1 r2 ≤ (r1 + r2)/2 :=
    by linarith [min_le_left r1 r2, min_le_right r1 r2]
  have hweighted : (3-t)*d0 + d1+d2 ≤ (3-t)/2*(r1+r2)+E := by
    have h1 := mul_le_mul_of_nonneg_left (hc.trans havg) (show 0 ≤ 2-t by linarith)
    have h2 := ht.trans (add_le_add_left havg E)
    nlinarith only [h1, h2]
  have hleft : 2*lpObjective ν ≤ (3-t)*d0+d1+d2 := by
    have hcoef : 0 ≤ t*(3-t)-2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁.le) (sub_nonneg.mpr ht₂.le)]
    have he : (3-t)*d0+d1+d2 - 2*lpObjective ν = (t*(3-t)-2)*ν 3 := by
      dsimp [d0, d1, d2, lpDemand0, lpDemand1, lpDemand2, LPEntropies.a, LPEntropies.b,
        h, lpObjective]
      ring
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg hcoef (hn 3))
  have hsum := hμ.2
  unfold lpObjective at hsum
  have hr : r1+r2 = (3-t)*(μ 1+μ 2) + 2*μ 3 := by
    dsimp [r1, r2, lpReceiver1, lpReceiver2, LPEntropies.a, LPEntropies.b, h]
    linear_combination -2 * hsum
  have hright : (3-t)/2*(r1+r2)+E ≤ 2*B := by
    have htB : t ≤ 2*B := by
      linarith only [le_max_left (t/2) ((t^2-4*t+7)/4)]
    have hpB : (t^2-4*t+7)/2 ≤ 2*B := by
      linarith only [le_max_right (t/2) ((t^2-4*t+7)/4)]
    have htB' : 3-t ≤ 2*B := by nlinarith only [hpB, sq_nonneg (t-1)]
    rw [hr]
    dsimp [E, lpJoint, h, LPEntropies.a, LPEntropies.b]
    calc
      _ = t*μ 0 + ((t^2-4*t+7)/2)*(μ 1+μ 2) + (3-t)*μ 3 := by ring
      _ ≤ 2*B*μ 0 + 2*B*(μ 1+μ 2) + 2*B*μ 3 := by
        gcongr
        · exact hμ.1 0
        · exact add_nonneg (hμ.1 1) (hμ.1 2)
        · exact hμ.1 3
      _ = 2*B := by linear_combination (2*B) * hsum
  have hout := hleft.trans (hweighted.trans hright)
  linarith

private theorem diagonal_han_lower {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < 2) :
    max (t / 2) ((t ^ 2 - 4 * t + 7) / 4) ∈ hanObjectives ⟨1, 1, t⟩ := by
  have hpriv : t/2 ∈ hanObjectives ⟨1, 1, t⟩ := by
    refine ⟨![t/2, 0, 0, 0], ![1, 0, 0, 0], ?_, by simp [lpObjective]⟩
    simp [HanFeasible, lpSimplex, lpObjective, lpDemand0, lpDemand1, lpDemand2,
      lpReceiver1, lpReceiver2, lpJoint, Fin.forall_fin_succ]
    constructor <;> linarith
  have hjoint : (t^2-4*t+7)/4 ∈ hanObjectives ⟨1, 1, t⟩ := by
    refine ⟨![(t-1)^2/4, (3-t)/4, (3-t)/4, 0], ![0, 1/2, 1/2, 0], ?_, ?_⟩
    · norm_num [HanFeasible, lpSimplex, lpObjective, lpDemand0, lpDemand1, lpDemand2,
        lpReceiver1, lpReceiver2, lpJoint, LPEntropies.a, LPEntropies.b, Fin.forall_fin_succ]
      and_intros <;> nlinarith [sq_nonneg (t-1)]
    · change (t^2-4*t+7)/4 = (t-1)^2/4+(3-t)/4+(3-t)/4+0
      ring
  rcases le_total (t/2) ((t^2-4*t+7)/4) with hc | hc
  · rwa [max_eq_right hc]
  · rwa [max_eq_left hc]

private def LPEntropies.scale (h : LPEntropies) (c : ℝ) : LPEntropies :=
  ⟨c*h.h₁, c*h.h₂, c*h.h₁₂⟩

private theorem han_scale_iff {h : LPEntropies} {c : ℝ} (hc : 0 < c) {ν μ} :
    HanFeasible (h.scale c) ν μ ↔ HanFeasible h ν μ := by
  have ha : (h.scale c).a = c*h.a := by dsimp [LPEntropies.scale, LPEntropies.a]; ring
  have hb : (h.scale c).b = c*h.b := by dsimp [LPEntropies.scale, LPEntropies.b]; ring
  have hd0 : lpDemand0 (h.scale c) ν = c*lpDemand0 h ν := by
    dsimp [lpDemand0, LPEntropies.scale]; ring
  have hd1 : lpDemand1 (h.scale c) ν = c*lpDemand1 h ν := by
    unfold lpDemand1
    rw [ha]
    dsimp [LPEntropies.scale]
    ring
  have hd2 : lpDemand2 (h.scale c) ν = c*lpDemand2 h ν := by
    unfold lpDemand2
    rw [hb]
    dsimp [LPEntropies.scale]
    ring
  have hr1 : lpReceiver1 (h.scale c) μ = c*lpReceiver1 h μ := by
    unfold lpReceiver1
    rw [ha]
    dsimp [LPEntropies.scale]
    ring
  have hr2 : lpReceiver2 (h.scale c) μ = c*lpReceiver2 h μ := by
    unfold lpReceiver2
    rw [hb]
    dsimp [LPEntropies.scale]
    ring
  have hjoint : lpJoint (h.scale c) μ = c*lpJoint h μ := by
    unfold lpJoint
    rw [ha, hb]
    dsimp [LPEntropies.scale]
    ring
  simp only [HanFeasible, hd0, hd1, hd2, hr1, hr2, hjoint]
  have h1 : (h.scale c).h₁ = c*h.h₁ := rfl
  have h2 : (h.scale c).h₂ = c*h.h₂ := rfl
  simp only [h1, h2, ← mul_min_of_nonneg _ _ hc.le, ← mul_add, mul_le_mul_iff_of_pos_left hc]

/-- The value on the equal-marginal diagonal of the open entropy cone. -/
theorem asymmetricLp_diagonal {h : LPEntropies} (hh : h.InOpenCone) (he : h.h₁ = h.h₂) :
    let t := h.h₁₂ / h.h₁
    kappaLP h = max (t/2) ((t^2-4*t+7)/4) ∧
    hanLP h = max (t/2) ((t^2-4*t+7)/4) := by
  let t := h.h₁₂ / h.h₁
  have hc := h.h₁_pos hh
  have h₁₂ : h.h₁ * t = h.h₁₂ := by dsimp [t]; field_simp
  have ht₁ : 1 < t := (lt_div_iff₀ hc).mpr (by
    rw [one_mul]
    exact sub_pos.mp hh.2.1)
  have ht₂ : t < 2 := (div_lt_iff₀ hc).mpr (by
    have hi := hh.2.2
    unfold LPEntropies.i at hi
    linarith)
  have hrepr : (LPEntropies.mk 1 1 t).scale h.h₁ = h := by
    rcases h with ⟨h1, h2, h12⟩
    change LPEntropies.mk (h1*1) (h1*1) (h1*t) = ⟨h1,h2,h12⟩
    rw [mul_one, h₁₂]
    exact congrArg (fun x => LPEntropies.mk h1 x h12) he
  have hob : hanObjectives h = hanObjectives ⟨1, 1, t⟩ := by
    calc
      _ = hanObjectives ((LPEntropies.mk 1 1 t).scale h.h₁) := congrArg _ hrepr.symm
      _ = _ := by
        ext v
        simp only [hanObjectives, Set.mem_ofPred_eq, han_scale_iff hc]
  have hg : IsGreatest (hanObjectives h) (max (t/2) ((t^2-4*t+7)/4)) := by
    rw [hob]
    refine ⟨diagonal_han_lower ht₁ ht₂, ?_⟩
    rintro v ⟨ν, μ, hp, rfl⟩
    exact diagonal_han_upper ht₁ ht₂ hp
  exact ⟨(asymmetricLp_equalization hh).trans hg.csSup_eq, hg.csSup_eq⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
