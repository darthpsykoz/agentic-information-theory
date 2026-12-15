import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PhaseExcess
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTraversal
import Mathlib.Algebra.BigOperators.Intervals

/-! Reversing a block preserves the density, cutoff width, and excess profile. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The mirrored half-open window contains exactly the same zeros. -/
theorem windowZeroCount_reverse (gaps : List ℕ) {a N : ℕ} (h : a+N ≤ gaps.length) :
    windowZeroCount (fun i => (gaps.reverse.getD i 0 : ℝ)) a N =
      windowZeroCount (fun i => (gaps.getD i 0 : ℝ)) (gaps.length-(a+N)) N := by
  rw [windowZeroCount_list,windowZeroCount_list,List.drop_reverse,List.take_reverse,
    List.sum_reverse_nat,List.length_take,min_eq_left (Nat.sub_le _ _),List.take_drop]
  have hsize : gaps.length-(a+N)+N = gaps.length-a := by omega
  rw [Nat.sub_sub,hsize]

private theorem windowZeroCount_restrict (g : ℕ → ℝ) (a x N : ℕ) :
    windowZeroCount (fun i => g (a+i)) x N = windowZeroCount g (a+x) N := by
  simp only [windowZeroCount,Nat.add_assoc]

/-- Sliding deficits of a reversed interval agree with their forward
counterparts at every window width and threshold. -/
theorem slidingDeficit_reverse (gaps : List ℕ) {a N : ℕ} (h : a+N ≤ gaps.length)
    (c : ℝ) (v : ℕ) :
    slidingDeficit (fun i => (gaps.reverse.getD (a+i) 0 : ℝ)) N c v =
      slidingDeficit (fun i => (gaps.getD (gaps.length-(a+N)+i) 0 : ℝ)) N c v := by
  by_cases hv : v ≤ N
  · unfold slidingDeficit
    let f (x : ℕ) := max (c-windowZeroCount
      (fun i => (gaps.getD (gaps.length-(a+N)+i) 0 : ℝ)) x v/v) 0
    calc
      _ = ∑ x ∈ Finset.range (N+1-v), f ((N+1-v)-1-x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := Finset.mem_range.mp hx
        rw [windowZeroCount_restrict (fun i => (gaps.reverse.getD i 0 : ℝ)) a x v,
          windowZeroCount_reverse gaps (by omega)]
        dsimp only [f]
        rw [windowZeroCount_restrict (fun i => (gaps.getD i 0 : ℝ)) (gaps.length-(a+N)) _ v]
        have he : gaps.length-(a+x+v) = gaps.length-(a+N)+((N+1-v)-1-x) := by omega
        rw [he]
      _ = _ := Finset.sum_range_reflect f _
  · simp [slidingDeficit,show N+1-v=0 by omega]

/-- The full-block deficit is unchanged by reading the gap list backwards. -/
theorem slidingDeficit_full_reverse (gaps : List ℕ) (c : ℝ) (v : ℕ) :
    slidingDeficit (fun i => (gaps.reverse.getD i 0 : ℝ)) gaps.length c v =
      slidingDeficit (fun i => (gaps.getD i 0 : ℝ)) gaps.length c v := by
  simpa only [zero_add,Nat.sub_self] using
    (slidingDeficit_reverse gaps (a:=0) (N:=gaps.length) (by simp) c v)

/-- The right leader uses the same selected width and normalized excess as
the forward word. -/
theorem pairProfile_reverse (gaps : List ℕ) (v : ℕ) (β : ℝ) :
    pairSelectedWidth (fun i => (gaps.reverse.getD i 0 : ℝ)) gaps.length =
        pairSelectedWidth (fun i => (gaps.getD i 0 : ℝ)) gaps.length ∧
    pairNormalizedExcess (fun i => (gaps.reverse.getD i 0 : ℝ)) gaps.length v β =
        pairNormalizedExcess (fun i => (gaps.getD i 0 : ℝ)) gaps.length v β := by
  constructor
  · unfold pairSelectedWidth
    congr 1
    ext h
    simp only [Finset.mem_filter,slidingDeficit_full_reverse]
  · unfold pairNormalizedExcess pairBlockDensity
    rw [slidingDeficit_full_reverse,windowZeroCount_reverse gaps (by simp)]
    simp only [zero_add,Nat.sub_self]

/-- Reflecting a regular block preserves both exact local estimates. -/
theorem pairLocalRegularity_reverse (gaps : List ℕ) (Γ : Set ℝ) (l : ℕ)
    (hZ : ∀ a N, a+N≤gaps.length →
      |windowZeroCount (fun i => (gaps.getD i 0 : ℝ)) a N -
        pairBlockDensity (fun i => (gaps.getD i 0 : ℝ)) gaps.length * N|
          ≤ 7*(gaps.length : ℝ)/l)
    (hF : ∀ a N, a+N≤gaps.length → ∀ c ∈ Γ, ∀ v, 0<v → v≤gaps.length →
      |slidingDeficit (fun i => (gaps.getD (a+i) 0 : ℝ)) N c v -
        (N : ℝ)/gaps.length*slidingDeficit (fun i => (gaps.getD i 0 : ℝ)) gaps.length c v|
          ≤ (5*c+8)*(gaps.length : ℝ)/l+3*c*v) :
    (∀ a N, a+N≤gaps.length →
      |windowZeroCount (fun i => (gaps.reverse.getD i 0 : ℝ)) a N -
        pairBlockDensity (fun i => (gaps.reverse.getD i 0 : ℝ)) gaps.length * N|
          ≤ 7*(gaps.length : ℝ)/l) ∧
    (∀ a N, a+N≤gaps.length → ∀ c ∈ Γ, ∀ v, 0<v → v≤gaps.length →
      |slidingDeficit (fun i => (gaps.reverse.getD (a+i) 0 : ℝ)) N c v -
        (N : ℝ)/gaps.length*slidingDeficit (fun i => (gaps.reverse.getD i 0 : ℝ)) gaps.length c v|
          ≤ (5*c+8)*(gaps.length : ℝ)/l+3*c*v) := by
  constructor
  · intro a N h
    rw [windowZeroCount_reverse gaps h]
    have hd : pairBlockDensity (fun i => (gaps.reverse.getD i 0 : ℝ)) gaps.length =
        pairBlockDensity (fun i => (gaps.getD i 0 : ℝ)) gaps.length := by
      unfold pairBlockDensity
      rw [windowZeroCount_reverse gaps (by simp)]
      simp only [zero_add,Nat.sub_self]
    rw [hd]
    exact hZ _ _ (by omega)
  · intro a N h c hc v hv hvB
    rw [slidingDeficit_reverse gaps h,slidingDeficit_full_reverse]
    exact hF _ _ (by omega) c hc v hv hvB

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
