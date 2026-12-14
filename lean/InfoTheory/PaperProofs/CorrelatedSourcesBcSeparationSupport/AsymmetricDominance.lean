import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp

/-! Convex-hull dominance of the asymmetric edge-count profile. -/

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

/-- The asymmetric edge-count profile, in the coordinates
`h₁ = a + i`, `h₂ = b + i`, `h₁₂ = a + b + i`. -/
noncomputable def asymmetricEdgeProfile (a b i x y : ℝ) : ℝ :=
  min (x+b) (min (y+a) (max x (max y (x+y-i))))

private theorem asymmetric_edge_face {a b i x y s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : 0 < i) (hx : x < s*(a+i))
    (hs : s*(1+i/a+i/b) = x/a+y/b-1) :
    b + (x/(a+i))*i ≤ y := by
  have hai : 0 < a+i := add_pos ha hi
  have hd : 0 < 1+i/a+i/b := by positivity
  have ht := (div_lt_iff₀ hai).mpr hx
  have hp := mul_lt_mul_of_pos_right ht hd
  have he : (x/(a+i))*(1+i/a+i/b) = x/a + ((x/(a+i))*i)/b := by
    field_simp [ha.ne', hb.ne', hai.ne']
  rw [hs, he] at hp
  have hz : 1 + ((x/(a+i))*i)/b < y/b := by linarith
  have hh := (lt_div_iff₀ hb).mp hz
  linarith [show (1 + ((x/(a+i))*i)/b)*b = b + (x/(a+i))*i by
    field_simp [hb.ne']]

/-- Lemma 3. Nonnegative barycentric weights on `F, A*, B*, O` give a point
whose two marginal coordinates are below `x,y` and whose edge coordinate
is above the asymmetric profile. -/
theorem asymmetricConvexHullDominance {a b i x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : 0 < i) (hx : x ∈ Set.Icc 0 (a+i)) (hy : y ∈ Set.Icc 0 (b+i)) :
    ∃ f A B O : ℝ,
      0 ≤ f ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ O ∧ f+A+B+O = 1 ∧
      f*(a+i)+A*a ≤ x ∧ f*(b+i)+B*b ≤ y ∧
      asymmetricEdgeProfile a b i x y ≤ f*(a+b+i)+A*a+B*b := by
  have hai : 0 < a+i := add_pos ha hi
  have hbi : 0 < b+i := add_pos hb hi
  by_cases htriangle : x/a+y/b ≤ 1
  · refine ⟨0, x/a, y/b, 1-x/a-y/b, le_rfl, div_nonneg hx.1 ha.le,
      div_nonneg hy.1 hb.le, by linarith, by ring, ?_, ?_, ?_⟩
    · simp [ha.ne']
    · simp [hb.ne']
    · simp only [zero_mul, zero_add, div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne']
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        (max_le (by linarith [hy.1]) (max_le (by linarith [hx.1]) (by linarith))))
  · let s := (x/a+y/b-1)/(1+i/a+i/b)
    have hd : 0 < 1+i/a+i/b := by positivity
    have hs : s*(1+i/a+i/b) = x/a+y/b-1 := div_mul_cancel₀ _ hd.ne'
    have hs₀ : 0 ≤ s := div_nonneg (by linarith) hd.le
    have hs₁ : s ≤ 1 := by
      apply (div_le_one hd).mpr
      have h₁ := div_le_div_of_nonneg_right hx.2 ha.le
      have h₂ := div_le_div_of_nonneg_right hy.2 hb.le
      rw [add_div, div_self ha.ne'] at h₁
      rw [add_div, div_self hb.ne'] at h₂
      linarith
    by_cases hA : 0 ≤ x-s*(a+i)
    · by_cases hB : 0 ≤ y-s*(b+i)
      · let A := (x-s*(a+i))/a
        let B := (y-s*(b+i))/b
        have hAa : A*a = x-s*(a+i) := div_mul_cancel₀ _ ha.ne'
        have hBb : B*b = y-s*(b+i) := div_mul_cancel₀ _ hb.ne'
        have hsum : s+A+B = 1 := by
          have he : s+A+B = x/a+y/b-s*(1+i/a+i/b) := by
            dsimp [A, B]
            field_simp [ha.ne', hb.ne']
            ring
          rw [he, hs]
          ring
        have hsi : s*i ≤ i := mul_le_of_le_one_left hi.le hs₁
        have hsx : s*i ≤ x := le_trans
          (mul_le_mul_of_nonneg_left (show i ≤ a+i by linarith) hs₀) (by linarith)
        have hsy : s*i ≤ y := le_trans
          (mul_le_mul_of_nonneg_left (show i ≤ b+i by linarith) hs₀) (by linarith)
        refine ⟨s, A, B, 0, hs₀, div_nonneg hA ha.le, div_nonneg hB hb.le, le_rfl,
          by linarith, by linarith, by linarith, ?_⟩
        rw [hAa, hBb, show s*(a+b+i)+(x-s*(a+i))+(y-s*(b+i)) = x+y-s*i by ring]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans
          (max_le (by linarith) (max_le (by linarith) (by linarith))))
      · let u := y/(b+i)
        have hf : a+u*i ≤ x := asymmetric_edge_face (s := s) hb ha hi
          (by linarith [lt_of_not_ge hB]) (by linarith [hs])
        have hu₀ : 0 ≤ u := div_nonneg hy.1 hbi.le
        have hu₁ : u ≤ 1 := (div_le_one hbi).mpr hy.2
        have hux : u*(b+i) = y := div_mul_cancel₀ _ hbi.ne'
        refine ⟨u, 1-u, 0, 0, hu₀, by linarith, le_rfl, le_rfl, by ring,
          by nlinarith, by simp [hux], ?_⟩
        apply ((min_le_right _ _).trans (min_le_left _ _)).trans
        nlinarith
    · let u := x/(a+i)
      have hf : b+u*i ≤ y := asymmetric_edge_face (s := s) ha hb hi
        (by linarith [lt_of_not_ge hA]) hs
      have hu₀ : 0 ≤ u := div_nonneg hx.1 hai.le
      have hu₁ : u ≤ 1 := (div_le_one hai).mpr hx.2
      have hux : u*(a+i) = x := div_mul_cancel₀ _ hai.ne'
      refine ⟨u, 0, 1-u, 0, hu₀, le_rfl, by linarith, le_rfl, by ring,
        by simp [hux], by nlinarith, ?_⟩
      apply (min_le_left _ _).trans
      nlinarith

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
