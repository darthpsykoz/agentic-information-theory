import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.RectangleLaws

/-! The exact inclusion law and explicit cost of the upper-intersection sampler. -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators

abbrev Subsets (d : ℕ) := Finset (Fin d)

def Layer {d : ℕ} (k : ℕ) (S T : Subsets d) : Prop := (S ∩ T).card = k

noncomputable def upperLayerCost (d a b : ℕ) : ℝ :=
  rectangleCost (Layer (d := d) b) (Layer a)

private def coordRectangle {d : ℕ} (i : Fin d) : Rectangle (Subsets d) (Subsets d) :=
  let side := Finset.univ.filter fun S : Subsets d => i ∈ S
  (side, side)

/-- The law of the rectangle that requires one uniform coordinate in both inputs. -/
noncomputable def coordinateLaw (d : ℕ) (hd : 0 < d) :
    ProbDist (Rectangle (Subsets d) (Subsets d)) :=
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  ProbDist.uniform.map coordRectangle

/-- Independent coordinate sampling gives the exact power of the intersection fraction. -/
theorem coordinateSampler_acceptance {d : ℕ} (hd : 0 < d) (s : ℕ) (S T : Subsets d) :
    acceptance (repeatLaw (coordinateLaw d hd) s) S T = (((S ∩ T).card : ℝ) / d) ^ s := by
  rw [acceptance_repeatLaw]
  congr 1
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold acceptance coordinateLaw
  rw [eventProb_map]
  have he : eventProb (ProbDist.uniform : ProbDist (Fin d)) (fun i => Contains (coordRectangle i) S T) =
      eventProb ProbDist.uniform (fun i => i ∈ S ∩ T) := by
    apply eventProb_congr
    intro i
    simp [coordRectangle, Contains]
  rw [he, eventProb_uniform]
  have hset : Finset.univ.filter (fun i => i ∈ S ∩ T) = S ∩ T := by ext i; simp
  rw [hset, Fintype.card_fin]

private theorem exponential_gap {u : ℝ} (hu1 : u ≤ 1)
    {s : ℕ} (hs : 1 ≤ (s : ℝ) * u) :
    (1 - u) ^ s ≤ 1 / 2 := by
  have h := Real.add_one_le_exp (-u)
  have hp : (1 - u) ^ s ≤ (Real.exp (-u)) ^ s :=
    pow_le_pow_left₀ (sub_nonneg.mpr hu1) (by linarith) _
  rw [← Real.exp_nat_mul] at hp
  calc
    _ ≤ Real.exp ((s : ℝ) * -u) := hp
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Real.add_one_le_exp (1 : ℝ)]

/-- The entire explicit upper bound on (C_b) in Theorem 1. -/
theorem upper_layer_explicit {d a b : ℕ} (hab : a < b) (hbd : b ≤ d) :
    let g : ℝ := (b : ℝ) - (a : ℝ)
    let h : ℝ := (d : ℝ) - (a : ℝ)
    let s : ℕ := ⌈(b : ℝ) / g⌉₊
    upperLayerCost d a b ≤ 1 + (s : ℝ) * log2 ((d : ℝ) / b) ∧
      1 + (s : ℝ) * log2 ((d : ℝ) / b) ≤ 1 + 2 * ((d : ℝ) - b) / (g * Real.log 2) ∧
      1 + 2 * ((d : ℝ) - b) / (g * Real.log 2) < 1 + 2 * h / (g * Real.log 2) := by
  dsimp only
  let g : ℝ := (b : ℝ) - (a : ℝ)
  let s : ℕ := ⌈(b : ℝ) / g⌉₊
  have hd : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hba : (a : ℝ) < b := by exact_mod_cast hab
  have hdb : (b : ℝ) ≤ d := by exact_mod_cast hbd
  have hg : 0 < g := sub_pos.mpr hba
  have hga : g ≤ (b : ℝ) := by dsimp [g]; linarith [Nat.cast_nonneg (α := ℝ) a]
  have hbg : 1 ≤ (b : ℝ) / g := (le_div_iff₀ hg).mpr (by simpa using hga)
  have hsg : (b : ℝ) / g ≤ (s : ℝ) := Nat.le_ceil _
  let α := ((b : ℝ) / d) ^ s
  have hα : 0 < α := pow_pos (div_pos hbR hdR) _
  have hα1 : α ≤ 1 := by
    have hr := (div_le_one hdR).mpr hdb
    simpa [α] using pow_le_pow_left₀ (div_nonneg hbR.le hdR.le) hr s
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 1 ≤ (d : ℝ) / b := (le_div_iff₀ hbR).mpr (by simpa using hdb)
  have hlogratio : 0 ≤ log2 ((d : ℝ) / b) :=
    div_nonneg (Real.log_nonneg hratio) hlog2.le
  refine ⟨?_, ?_, ?_⟩
  · have hsampler : IsSampler (Layer b) (Layer a) (repeatLaw (coordinateLaw d hd) s) α := by
      refine ⟨hα, hα1, ?_, ?_⟩
      · intro S T hST
        rw [coordinateSampler_acceptance, show (S ∩ T).card = b from hST]
      · intro S T hST
        rw [coordinateSampler_acceptance, show (S ∩ T).card = a from hST]
        have he : (a : ℝ) / d = ((b : ℝ) / d) * (1 - g / b) := by
          unfold g
          field_simp
          ring
        have huu : 1 ≤ (s : ℝ) * (g / b) := by
          rw [← mul_div_assoc]
          apply (le_div_iff₀ hbR).mpr
          rw [one_mul]
          simpa [mul_div_assoc] using (div_le_iff₀ hg).mp hsg
        have hg' := exponential_gap ((div_le_one hbR).mpr hga) huu
        rw [he, mul_pow]
        simpa [α, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hg' hα.le
    have hcost : thresholdCost α = 1 + (s : ℝ) * log2 ((d : ℝ) / b) := by
      have hsimp : (1 : ℝ) / ((b : ℝ) / d) = (d : ℝ) / b := by field_simp
      unfold thresholdCost α log2
      rw [← one_div_pow, hsimp, Real.log_pow]
      ring
    exact hcost ▸ rectangleCost_le hsampler
  · have hslt : (s : ℝ) < 2 * ((b : ℝ) / g) := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ (b : ℝ) / g by positivity)
      linarith
    have hlogs : log2 ((d : ℝ) / b) ≤ (((d : ℝ) - b) / b) / Real.log 2 := by
      unfold log2
      apply div_le_div_of_nonneg_right _ hlog2.le
      have hlog := Real.log_le_sub_one_of_pos (div_pos hdR hbR)
      rw [sub_div, div_self hbR.ne']
      exact hlog
    calc
      _ ≤ 1 + (2 * ((b : ℝ) / g)) * log2 ((d : ℝ) / b) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hslt.le hlogratio)
      _ ≤ 1 + (2 * ((b : ℝ) / g)) * ((((d : ℝ) - b) / b) / Real.log 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogs (show 0 ≤ 2 * ((b : ℝ) / g) by positivity))
      _ = _ := by field_simp [hg.ne', hbR.ne', hlog2.ne']; unfold g; ring
  · have hm : 2 * ((d : ℝ) - b) < 2 * ((d : ℝ) - a) := by linarith
    have hh := div_lt_div_of_pos_right hm (mul_pos hg hlog2)
    exact add_lt_add_of_le_of_lt le_rfl hh

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers
