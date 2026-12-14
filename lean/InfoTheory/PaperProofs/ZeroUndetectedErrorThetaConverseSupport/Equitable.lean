import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.GraphNoise
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.StrongConverse
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Forney evaluation on independent sets of regular graphs. -/

open scoped BigOperators Classical
open InfoTheory.Problems.ZeroUndetectedErrorCapacity

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {V : Type*} [Fintype V] [Nonempty V]

/-- The number of inputs in the code that can produce an output. -/
noncomputable def supportedCodeCount {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (S : Finset X) (y : Y) : ℕ :=
  (S.filter fun x => 0 < W.trans x y).card

/-- The one-letter Forney expression for the input law uniform on the code. -/
noncomputable def uniformForney {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (S : Finset X) : ℝ :=
  log2 S.card - (∑ x ∈ S, ∑ y, W.trans x y * log2 (supportedCodeCount W S y)) / S.card

/-- Bunte, Lapidoth and Samorodnitsky, IEEE TIT 60(7), 2014,
equation (8), restricted to input laws uniform on a nonempty support. -/
def ForneyOneLetterLowerBound : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (W : DMC X Y) (S : Finset X),
    S.Nonempty → uniformForney W S ≤ zeroUndetectedErrorCapacity W

/-- Bunte, Lapidoth and Samorodnitsky, IEEE TIT 60(7), 2014,
equation (10), restricted to input laws uniform on a nonempty support. -/
def ForneyMultiletterLowerBound : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (W : DMC X Y) (n : ℕ),
    0 < n → ∀ S : Finset (Fin n → X), S.Nonempty →
      uniformForney (W.power n) S / n ≤ zeroUndetectedErrorCapacity W

/-- The number of neighbors of a vertex in the independent set. -/
noncomputable def outsideNeighborCount (G : SimpleGraph V) (I : Finset V) (y : V) : ℕ :=
  (I.filter (G.Adj y)).card

private theorem outsideNeighborCount_sum (G : SimpleGraph V) (I : Finset V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    (∑ y ∈ Finset.univ \ I, (outsideNeighborCount G I y : ℝ)) = d * I.card := by
  have hswap (y : V) :
      (outsideNeighborCount G I y : ℝ) = ∑ x ∈ I, if G.Adj x y then 1 else 0 := by
    simp only [outsideNeighborCount, ← Finset.sum_filter]
    rw [show I.filter (fun x => G.Adj x y) = I.filter (G.Adj y) by
      ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => ⟨G.adj_symm, G.adj_symm⟩]
    simp
  simp_rw [hswap]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ I, (d : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ \ I).filter (G.Adj x) = Finset.univ.filter (G.Adj x) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun hy => hind x hx y hy h, h⟩⟩
      rw [hfilter]
      simp [hreg]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- The exact one-letter evaluation for an independent set, in Theorem 4(a). -/
theorem graphNoise_uniformForney (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (I : Finset V) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    uniformForney (graphNoise G d hreg hd ε hε hε₁) I =
      log2 I.card - (ε / ((d : ℝ) * I.card)) *
        ∑ y ∈ Finset.univ \ I, (outsideNeighborCount G I y : ℝ) *
          log2 (outsideNeighborCount G I y) := by
  let W := graphNoise G d hreg hd ε hε hε₁
  have hcnt (y : V) : supportedCodeCount W I y =
      if y ∈ I then 1 else outsideNeighborCount G I y := by
    have hf : I.filter (fun x => 0 < W.trans x y) = I.filter (fun x => x = y ∨ G.Adj y x) := by
      ext x
      simp only [Finset.mem_filter, W, positive_graphNoise_iff]
      exact and_congr_right fun _ => or_congr_right ⟨G.adj_symm, G.adj_symm⟩
    rw [supportedCodeCount, hf]
    split_ifs with hy
    · have he : I.filter (fun x => x = y ∨ G.Adj y x) = {y} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2.resolve_right (hind y hy x h.1), fun h => ⟨h ▸ hy, Or.inl h⟩⟩
      simp [he]
    · unfold outsideNeighborCount
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact and_congr_right fun hx => or_iff_right (fun h => hy (h ▸ hx))
  have hout (y : V) (hy : y ∉ I) :
      (∑ x ∈ I, W.trans x y) = (ε / d) * outsideNeighborCount G I y := by
    have ht (x : V) (hx : x ∈ I) :
        W.trans x y = if G.Adj y x then ε / d else 0 := by
      have hxy : x ≠ y := fun h => hy (h ▸ hx)
      change (if x = y then 1 - ε else if G.Adj x y then ε / d else 0) = _
      rw [if_neg hxy, show G.Adj x y = G.Adj y x from propext ⟨G.adj_symm, G.adj_symm⟩]
    rw [Finset.sum_congr rfl ht, ← Finset.sum_filter]
    simp [outsideNeighborCount, nsmul_eq_mul, mul_comm]
  unfold uniformForney
  change log2 I.card -
    (∑ x ∈ I, ∑ y, W.trans x y * log2 (supportedCodeCount W I y)) / I.card = _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hform (y : V) : (∑ x ∈ I, W.trans x y) *
      log2 (if y ∈ I then (1 : ℕ) else outsideNeighborCount G I y) =
      if y ∈ I then 0 else (ε / d) *
        (outsideNeighborCount G I y * log2 (outsideNeighborCount G I y)) := by
    by_cases hy : y ∈ I
    · simp [hy, log2]
    · simp only [if_neg hy, hout y hy]
      ring
  have hs : (∑ y, (∑ x ∈ I, W.trans x y) * log2 (supportedCodeCount W I y)) =
      ∑ y, if y ∈ I then 0 else (ε / d) *
        (outsideNeighborCount G I y * log2 (outsideNeighborCount G I y)) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [hcnt]
    simpa only [Nat.cast_ite] using hform y
  rw [hs, Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
  have hset : (Finset.univ.filter (fun y => y ∉ I)) = Finset.univ \ I := by ext; simp
  rw [hset]
  ring


/-- Strict Jensen bounds the neighbor-count term, with equality exactly when
the outside counts all equal their prescribed average. -/
private theorem outsideNeighborCount_jensen (G : SimpleGraph V) (I : Finset V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hout : (Finset.univ \ I).Nonempty) :
    let B := Finset.univ \ I
    let m := (d : ℝ) * I.card / B.card
    (d : ℝ) * I.card * log2 m ≤
      (∑ y ∈ B, (outsideNeighborCount G I y : ℝ) * log2 (outsideNeighborCount G I y)) ∧
    ((d : ℝ) * I.card * log2 m =
      (∑ y ∈ B, (outsideNeighborCount G I y : ℝ) * log2 (outsideNeighborCount G I y)) ↔
      ∀ y ∈ B, (outsideNeighborCount G I y : ℝ) = m) := by
  let B := Finset.univ \ I
  let m := (d : ℝ) * I.card / B.card
  let k (x : V) : ℝ := outsideNeighborCount G I x
  let w (_ : V) : ℝ := (B.card : ℝ)⁻¹
  let f (t : ℝ) : ℝ := t * Real.log t
  have hB : (0 : ℝ) < B.card := Nat.cast_pos.mpr hout.card_pos
  have hsum : ∑ x ∈ B, k x = (d : ℝ) * I.card := outsideNeighborCount_sum G I d hreg hind
  have hw₀ : ∀ x ∈ B, 0 < w x := fun _ _ => inv_pos.mpr hB
  have hw₁ : ∑ x ∈ B, w x = 1 := by simp [w, nsmul_eq_mul, hB.ne']
  have hk₀ : ∀ x ∈ B, k x ∈ Set.Ici (0 : ℝ) := fun x _ => Set.mem_Ici.mpr (Nat.cast_nonneg (outsideNeighborCount G I x))
  have hmean : (∑ x ∈ B, w x • k x) = m := by
    simp only [w, smul_eq_mul, ← Finset.mul_sum, hsum, m, div_eq_mul_inv, mul_comm]
  have hright : (∑ x ∈ B, w x • f (k x)) =
      (B.card : ℝ)⁻¹ * (∑ x ∈ B, f (k x)) := by
    simp only [w, smul_eq_mul, Finset.mul_sum]
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) f := Real.strictConvexOn_mul_log
  have hj := hconv.convexOn.map_sum_le (fun x hx => (hw₀ x hx).le) hw₁ hk₀
  have heq := hconv.map_sum_eq_iff_of_pos hw₀ hw₁ hk₀
  rw [hmean, hright] at hj heq
  have hleft : (B.card : ℝ) * f m = (d : ℝ) * I.card * Real.log m := by
    dsimp [f, m]
    field_simp [hB.ne']
  have hnorm :
      (d : ℝ) * I.card * log2 m =
        ((B.card : ℝ) * f m) / Real.log 2 := by
    rw [hleft, log2, mul_div_assoc]
  have hnorm' :
      (∑ x ∈ B, (outsideNeighborCount G I x : ℝ) * log2 (outsideNeighborCount G I x)) =
        (∑ x ∈ B, f (k x)) / Real.log 2 := by
    simp only [f, log2, Finset.sum_div, mul_div_assoc, k]
  change _ ≤ _ ∧ (_ = _ ↔ ∀ x ∈ B, k x = m)
  rw [hnorm, hnorm', div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  constructor
  · simpa [hB.ne', ← mul_assoc] using mul_le_mul_of_nonneg_left hj hB.le
  · rw [div_left_inj₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    have he : (B.card : ℝ) * f m = ∑ x ∈ B, f (k x) ↔
        f m = (B.card : ℝ)⁻¹ * ∑ x ∈ B, f (k x) := by
      rw [← div_eq_inv_mul, eq_div_iff hB.ne', mul_comm (f m)]
    rw [he, heq]
    constructor
    · intro hc y hy
      have hm : (∑ x ∈ B, w x • k x) = k y := by
        calc
          _ = ∑ x ∈ B, w x • k y :=
            Finset.sum_congr rfl fun x hx => by rw [hc hx hy]
          _ = _ := by rw [← Finset.sum_smul, hw₁, one_smul]
      exact hm.symm.trans hmean
    · intro hc i hi j hj
      exact (hc i hi).trans (hc j hj).symm

/-- The one-letter regular graph evaluation, Jensen bound, and exact equality
criterion from Theorem 4(a). -/
theorem graphNoise_equitableForney (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (I : Finset V) (hne : I.Nonempty)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    let W := graphNoise G d hreg hd ε hε hε₁
    let N := (Fintype.card V : ℝ)
    let L := (1 - ε) * log2 I.card + ε * log2 ((N - I.card) / d)
    (uniformForney W I ≤ L) ∧
    (uniformForney W I = L ↔ ∀ y ∉ I,
      (outsideNeighborCount G I y : ℝ) = (d : ℝ) * I.card / (N - I.card)) := by
  let B := Finset.univ \ I
  have hI : (0 : ℝ) < I.card := Nat.cast_pos.mpr hne.card_pos
  obtain ⟨x, hx⟩ := hne
  have hcardneighbors : 0 < (Finset.univ.filter (G.Adj x)).card := by simpa [hreg]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hcardneighbors
  have hout : B.Nonempty :=
    ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hind x hx y h (Finset.mem_filter.mp hy).2⟩⟩
  have hB : (0 : ℝ) < B.card := Nat.cast_pos.mpr hout.card_pos
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcard : (B.card : ℝ) = (Fintype.card V : ℝ) - I.card := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ I)]
  obtain ⟨hj, he⟩ := outsideNeighborCount_jensen G I d hreg hind hout
  have hcoef : 0 < ε / ((d : ℝ) * I.card) := by positivity
  have hline : (1 - ε) * log2 I.card +
      ε * log2 (((Fintype.card V : ℝ) - I.card) / d) =
      log2 I.card - ε / ((d : ℝ) * I.card) *
        ((d : ℝ) * I.card * log2 ((d : ℝ) * I.card / B.card)) := by
    rw [← hcard]
    unfold log2
    rw [Real.log_div hB.ne' hd'.ne', Real.log_div (mul_pos hd' hI).ne' hB.ne',
      Real.log_mul hd'.ne' hI.ne']
    field_simp [hd'.ne', hI.ne', (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    ring
  dsimp only
  rw [graphNoise_uniformForney G d hreg hd ε hε hε₁ I hind, hline]
  constructor
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left hj hcoef.le) _
  · rw [sub_right_inj, mul_right_inj' hcoef.ne', eq_comm, he]
    simp [B, hcard]


/-- All assertions of Theorem 4(a), using the published one-letter inequality
only for the comparison to operational capacity. -/
theorem graphNoise_forneyOneLetter {V : Type} [Fintype V] [Nonempty V]
    (hForney : ForneyOneLetterLowerBound) (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (I : Finset V) (hne : I.Nonempty)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    let W := graphNoise G d hreg hd ε hε hε₁
    let N := (Fintype.card V : ℝ)
    let L := (1 - ε) * log2 I.card + ε * log2 ((N - I.card) / d)
    uniformForney W I ≤ zeroUndetectedErrorCapacity W ∧
    uniformForney W I =
      log2 I.card - (ε / ((d : ℝ) * I.card)) *
        ∑ y ∈ Finset.univ \ I, (outsideNeighborCount G I y : ℝ) *
          log2 (outsideNeighborCount G I y) ∧
    uniformForney W I ≤ L ∧
    (uniformForney W I = L ↔ ∀ y ∉ I,
      (outsideNeighborCount G I y : ℝ) = (d : ℝ) * I.card / (N - I.card)) :=
  ⟨hForney _ I hne, graphNoise_uniformForney G d hreg hd ε hε hε₁ I hind,
    graphNoise_equitableForney G d hreg hd ε hε hε₁ I hne hind⟩

/-- The exact capacity and theta equality in the first assertion of Theorem 4(b).
Ordinary-capacity and zero-error separation are independent assertions. -/
theorem graphNoise_equitableCapacity {V : Type} [Fintype V] [Nonempty V]
    (hForney : ForneyOneLetterLowerBound) (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hsmall : ε ≤ 1 - lovaszTheta G / (Fintype.card V : ℝ))
    (I : Finset V) (hne : I.Nonempty)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hcard : (I.card : ℝ) = lovaszTheta G)
    (hequitable : ∀ y ∉ I, (outsideNeighborCount G I y : ℝ) =
      (d : ℝ) * I.card / ((Fintype.card V : ℝ) - I.card)) :
    let W := graphNoise G d hreg hd ε hε hε₁
    let L := (1 - ε) * log2 I.card + ε * log2 (((Fintype.card V : ℝ) - I.card) / d)
    zeroUndetectedErrorCapacity W = L ∧ thetaCirc W = L := by
  dsimp only
  have hn := (graphNoise_equitableForney G d hreg hd ε hε hε₁ I hne hind).2.mpr hequitable
  have hl := hForney (graphNoise G d hreg hd ε hε hε₁) I hne
  rw [hn] at hl
  have hu := graphNoise_thetaCirc_le_linear G d hreg hd ε hε hε₁ hsmall
  rw [← hcard] at hu
  have hc := zeroUndetectedErrorCapacity_le_thetaCirc (graphNoise G d hreg hd ε hε hε₁)
  exact ⟨(hc.trans hu).antisymm hl, hu.antisymm (hl.trans hc)⟩

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
