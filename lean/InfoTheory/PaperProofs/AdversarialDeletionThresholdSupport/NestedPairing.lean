import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.SlidingDeficit
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.ENat.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Prod

/-! Greedy nested token-demand pairing in the sliding-deficit argument. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Width of a cell at a given level of the progression. -/
def pairingWidth (a level : ℕ) : ℕ := a * 2^level

/-- The integer zero count of the window starting at `left`. -/
def gapCount (g : ℤ → ℕ) (left : ℤ) (width : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, g (left + (i : ℤ))

/-- A demand has a position and a zero-based index at that position. -/
abbrev GapDemand := ℤ × ℕ

private def allDemands (p width : ℕ) (left : ℤ) : List GapDemand :=
  (List.range width).flatMap fun (i : ℕ) => (List.range p).map fun j => (left + (i : ℤ), j)

private theorem allDemands_length (p w : ℕ) (left : ℤ) :
    (allDemands p w left).length = p*w := by
  simp [allDemands, Nat.mul_comm]

private def pairAvailable (ds : List GapDemand) (tokens : ℕ) : List GapDemand × ℕ :=
  (ds.drop tokens, tokens - ds.length)

/-- Residual demands and tokens after finishing the levels through `level`
in a cell. Each pair of children is first processed independently. Concatenating
their residual lists preserves the manuscript's order by position and demand index.
The token order cannot affect the set of paired demands or the unused token count. -/
def nestedResidual (g : ℤ → ℕ) (p q a : ℕ) : ℕ → ℤ → List GapDemand × ℕ
  | 0, left => pairAvailable (allDemands p a left) (q * gapCount g left a)
  | level+1, left =>
    let l := nestedResidual g p q a level left
    let r := nestedResidual g p q a level (left + (pairingWidth a level : ℤ))
    pairAvailable (l.1 ++ r.1) (l.2 + r.2)

private theorem gapCount_add (g : ℤ → ℕ) (left : ℤ) (u v : ℕ) :
    gapCount g left (u+v) = gapCount g left u + gapCount g (left + (u : ℤ)) v := by
  unfold gapCount
  rw [Finset.sum_range_add]
  simp [Nat.cast_add, add_assoc]

private theorem pairingWidth_succ (a level : ℕ) :
    pairingWidth a (level+1) = pairingWidth a level + pairingWidth a level := by
  unfold pairingWidth
  rw [pow_succ, ← mul_assoc, mul_two]

/-- In a completed cell, the demand and token counts are the positive parts
of their respective deficits. This holds for every integral left endpoint, so
in particular it holds for every shift and cell in the paper. -/
theorem nestedResidual_counts (g : ℤ → ℕ) (p q a level : ℕ) (left : ℤ) :
    let w := pairingWidth a level
    let z := gapCount g left w
    let remaining := nestedResidual g p q a level left
    remaining.1.length = p*w - q*z ∧ remaining.2 = q*z - p*w := by
  induction level generalizing left with
  | zero =>
    simp [nestedResidual, pairAvailable, pairingWidth, allDemands_length]
  | succ level ih =>
    dsimp only
    rw [pairingWidth_succ, gapCount_add]
    have hL := ih left
    have hR := ih (left + (pairingWidth a level : ℤ))
    dsimp only at hL hR
    simp only [nestedResidual, pairAvailable, List.length_drop, List.length_append,
      hL.1, hL.2, hR.1, hR.2, Nat.mul_add]
    omega

/-- The per-cell identity in Lemma 1 for one demand per position and one token
per zero. A residual demand is a demand with label later than the given level. -/
theorem nestedTokenDemandCount (g : ℤ → ℕ) (a level : ℕ) (τ k : ℤ) :
    let w := pairingWidth a level
    let left := τ + k * (w : ℤ)
    (nestedResidual g 1 1 a level left).1.length = w - gapCount g left w := by
  dsimp only
  simpa only [one_mul] using
    (nestedResidual_counts g 1 1 a level (τ + k * (pairingWidth a level : ℤ))).1

/-- The per-cell identity in Lemma 7 for a positive rational threshold `p/q`.
The natural subtraction in the recursion agrees with the real positive part. -/
theorem thresholdTokenDemandCount (g : ℤ → ℕ) (p q a level : ℕ) (hq : 0 < q) (τ k : ℤ) :
    let w := pairingWidth a level
    let left := τ + k * (w : ℤ)
    (↑(nestedResidual g p q a level left).1.length : ℝ) =
      (q : ℝ) * max ((p : ℝ) / q * w - gapCount g left w) 0 := by
  dsimp only
  let w := pairingWidth a level
  let left := τ + k * (w : ℤ)
  let z := gapCount g left w
  change (↑(nestedResidual g p q a level left).1.length : ℝ) =
    (q : ℝ) * max ((p : ℝ) / q * w - z) 0
  rw [(nestedResidual_counts g p q a level left).1]
  change (↑(p*w - q*z) : ℝ) = (q : ℝ) * max ((p : ℝ)/q*w - z) 0
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hscale : (q : ℝ) * ((p : ℝ)/q*w - z) = (p : ℝ)*w - (q : ℝ)*z := by
    field_simp
  by_cases h : q*z ≤ p*w
  · have h' : (q : ℝ)*z ≤ (p : ℝ)*w := by exact_mod_cast h
    have hnonneg : 0 ≤ (p : ℝ)/q*w - z := by
      exact nonneg_of_mul_nonneg_right (hscale.symm ▸ sub_nonneg.mpr h') hqp
    rw [max_eq_left hnonneg, hscale]
    simp only [Nat.cast_sub h, Nat.cast_mul]
  · have hle : p*w ≤ q*z := by omega
    have h' : (p : ℝ)*w ≤ (q : ℝ)*z := by exact_mod_cast hle
    have hnonpos : (p : ℝ)/q*w - z ≤ 0 := by
      exact nonpos_of_mul_nonpos_right (hscale.symm ▸ sub_nonpos.mpr h') hqp
    simp [max_eq_right hnonpos, Nat.sub_eq_zero_of_le hle]

private theorem allDemands_add (p u v : ℕ) (left : ℤ) :
    allDemands p (u+v) left = allDemands p u left ++ allDemands p v (left + (u : ℤ)) := by
  unfold allDemands
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  simp [Nat.cast_add, add_assoc]

private theorem nestedResidual_sublist (g : ℤ → ℕ) (p q a level : ℕ) (left : ℤ) :
    (nestedResidual g p q a level left).1.Sublist (allDemands p (pairingWidth a level) left) := by
  induction level generalizing left with
  | zero =>
    simpa [pairingWidth, nestedResidual, pairAvailable] using
      List.drop_sublist (q * gapCount g left a) (allDemands p a left)
  | succ level ih =>
    rw [pairingWidth_succ, allDemands_add]
    exact (List.drop_sublist _ _).trans
      ((ih left).append (ih (left + (pairingWidth a level : ℤ))))

private theorem allDemands_nodup (p width : ℕ) (left : ℤ) :
    (allDemands p width left).Nodup := by
  unfold allDemands
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    exact List.nodup_range.map (fun _ _ hh => congrArg Prod.snd hh)
  · refine List.nodup_range.imp ?_
    intro i j hij d hd₁ hd₂
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hd₁
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hd₂
    have he := congrArg Prod.fst hv
    dsimp at he
    exact hij (by omega)

private def intervalDemands (left : ℤ) (len p : ℕ) : Finset GapDemand :=
  (Finset.Ico left (left + (len : ℤ))).product (Finset.range p)

private theorem mem_intervalDemands (d : GapDemand) (left : ℤ) (len p : ℕ) :
    d ∈ intervalDemands left len p ↔ left ≤ d.1 ∧ d.1 < left + (len : ℤ) ∧ d.2 < p := by
  simp [intervalDemands, and_assoc]

private theorem card_intervalDemands (left : ℤ) (len p : ℕ) :
    (intervalDemands left len p).card = len * p := by
  simp [intervalDemands, Int.card_Ico]

private def cellResidual (g : ℤ → ℕ) (p q a level : ℕ) (left : ℤ) : Finset GapDemand :=
  (nestedResidual g p q a level left).1.toFinset

private theorem cellResidual_subset (g : ℤ → ℕ) (p q a level : ℕ) (left : ℤ) :
    cellResidual g p q a level left ⊆ intervalDemands left (pairingWidth a level) p := by
  intro d hd
  have hd' : d ∈ (nestedResidual g p q a level left).1 := List.mem_toFinset.mp hd
  have hg := (nestedResidual_sublist g p q a level left).subset hd'
  unfold allDemands at hg
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hg
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hi hu
  rw [mem_intervalDemands]
  exact ⟨by omega, by omega, hu⟩

private theorem cellResidual_card (g : ℤ → ℕ) (p q a level : ℕ) (left : ℤ) :
    let w := pairingWidth a level
    (cellResidual g p q a level left).card = p*w - q*gapCount g left w := by
  dsimp only
  unfold cellResidual
  rw [List.toFinset_card_of_nodup
    ((allDemands_nodup p (pairingWidth a level) left).sublist
      (nestedResidual_sublist g p q a level left))]
  exact (nestedResidual_counts g p q a level left).1

private def cellStart (τ : ℤ) (width : ℕ) (i : ℤ) : ℤ :=
  i - (i - τ) % (width : ℤ)

private theorem cellStart_bounds (τ i : ℤ) {w : ℕ} (hw : 0 < w) :
    cellStart τ w i ≤ i ∧ i < cellStart τ w i + (w : ℤ) := by
  have hw' : 0 < (w : ℤ) := by omega
  have h₁ := Int.emod_nonneg (i - τ) hw'.ne'
  have h₂ := Int.emod_lt_of_pos (i - τ) hw'
  unfold cellStart
  omega

private theorem cellStart_as_translation (τ i : ℤ) (w : ℕ) :
    cellStart τ w i = τ + (i - τ) / (w : ℤ) * (w : ℤ) := by
  have h := Int.ediv_mul_add_emod (i - τ) (w : ℤ)
  unfold cellStart
  omega

private theorem cellStart_congruent (τ i : ℤ) (w : ℕ) :
    cellStart τ w i % (w : ℤ) = τ % (w : ℤ) := by
  simp [cellStart_as_translation]

private theorem cellStart_eq_of_mem (τ i x : ℤ) (w : ℕ)
    (hc : x % (w : ℤ) = τ % (w : ℤ))
    (h₁ : x ≤ i) (h₂ : i < x + (w : ℤ)) : cellStart τ w i = x := by
  unfold cellStart
  have hm : (i - τ) % (w : ℤ) = (i - x) % (w : ℤ) := by
    rw [Int.sub_emod i τ, Int.sub_emod i x, hc]
  rw [hm, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private def fullWindowStarts (τ left : ℤ) (len w : ℕ) : Finset ℕ :=
  (Finset.range (len + 1 - w)).filter fun x =>
    (left + (x : ℤ)) % (w : ℤ) = τ % (w : ℤ)

private def fullResidual (g : ℤ → ℕ) (p q a level : ℕ) (τ left : ℤ) (len : ℕ) :
    Finset GapDemand :=
  (fullWindowStarts τ left len (pairingWidth a level)).biUnion fun x =>
    cellResidual g p q a level (left + (x : ℤ))

/-- The demands in the observation interval that remain after all levels
up to the chosen level have been processed at translation `τ`. -/
def observedResidual (g : ℤ → ℕ) (p q a level : ℕ) (τ left : ℤ) (len : ℕ) : Finset GapDemand :=
  (intervalDemands left len p).filter fun d =>
    d ∈ cellResidual g p q a level (cellStart τ (pairingWidth a level) d.1)

private theorem fullResidual_subset (g : ℤ → ℕ) (p q a level : ℕ) (τ left : ℤ) (len : ℕ) :
    fullResidual g p q a level τ left len ⊆ observedResidual g p q a level τ left len := by
  intro d hd
  obtain ⟨x, hx, hmem⟩ := Finset.mem_biUnion.mp hd
  have ⟨hxlen, hxphase⟩ := Finset.mem_filter.mp hx
  have hxv := Finset.mem_range.mp hxlen
  have hdI := (mem_intervalDemands d _ _ p).mp
    (cellResidual_subset g p q a level (left + (x : ℤ)) hmem)
  have hs := cellStart_eq_of_mem τ d.1 (left + (x : ℤ))
    (pairingWidth a level) hxphase hdI.1 hdI.2.1
  exact Finset.mem_filter.mpr ⟨(mem_intervalDemands d left len p).mpr
    ⟨by omega, by omega, hdI.2.2⟩, hs.symm ▸ hmem⟩

private theorem observedResidual_sdiff_subset (g : ℤ → ℕ) (p q a level : ℕ)
    (τ left : ℤ) (len : ℕ) (hw : 0 < pairingWidth a level) :
    observedResidual g p q a level τ left len \ fullResidual g p q a level τ left len ⊆
      intervalDemands left (pairingWidth a level) p ∪
        intervalDemands (left + (len : ℤ) - (pairingWidth a level : ℤ))
          (pairingWidth a level) p := by
  let w := pairingWidth a level
  intro d hd
  have ⟨hdO, hdF⟩ := Finset.mem_sdiff.mp hd
  have ⟨hdInt, hdCell⟩ := Finset.mem_filter.mp hdO
  have hdI := (mem_intervalDemands d left len p).mp hdInt
  let x := cellStart τ w d.1
  have hx : x ≤ d.1 ∧ d.1 < x + (w : ℤ) := cellStart_bounds τ d.1 hw
  have hm : x % (w : ℤ) = τ % (w : ℤ) := cellStart_congruent τ d.1 w
  by_cases hx₀ : left ≤ x
  · by_cases hx₁ : x + (w : ℤ) ≤ left + (len : ℤ)
    · exfalso
      let i := (x-left).toNat
      have he : x = left + (i : ℤ) := by dsimp [i]; omega
      have hi : i ∈ fullWindowStarts τ left len w := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (by omega), he ▸ hm⟩
      apply hdF
      exact Finset.mem_biUnion.mpr ⟨i, hi, he ▸ hdCell⟩
    · exact Finset.mem_union_right _ ((mem_intervalDemands d _ w p).mpr
        ⟨by omega, by omega, hdI.2.2⟩)
  · exact Finset.mem_union_left _ ((mem_intervalDemands d left w p).mpr
      ⟨hdI.1, by omega, hdI.2.2⟩)

private theorem fullResidual_card (g : ℤ → ℕ) (p q a level : ℕ) (τ left : ℤ) (len : ℕ) :
    let w := pairingWidth a level
    (fullResidual g p q a level τ left len).card =
      ∑ x ∈ fullWindowStarts τ left len w, (p*w - q*gapCount g (left + (x : ℤ)) w) := by
  dsimp only
  unfold fullResidual
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x _ => cellResidual_card g p q a level (left + (x : ℤ))
  · intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro d hd₁ hd₂
    let w := pairingWidth a level
    let u := left + (x : ℤ)
    let v := left + (y : ℤ)
    have hu := (mem_intervalDemands d u w p).mp (cellResidual_subset g p q a level u hd₁)
    have hv := (mem_intervalDemands d v w p).mp (cellResidual_subset g p q a level v hd₂)
    have hm₁ : u % (w : ℤ) = τ % (w : ℤ) := (Finset.mem_filter.mp hx).2
    have hm₂ : v % (w : ℤ) = τ % (w : ℤ) := (Finset.mem_filter.mp hy).2
    have he := (cellStart_eq_of_mem τ d.1 u w hm₁ hu.1 hu.2.1).symm.trans
      (cellStart_eq_of_mem τ d.1 v w hm₂ hv.1 hv.2.1)
    exact hxy (by dsimp [u,v] at he; omega)

private theorem observedResidual_card_bounds (g : ℤ → ℕ) (p q a level : ℕ)
    (τ left : ℤ) (len : ℕ) (hw : 0 < pairingWidth a level) :
    let c := (fullResidual g p q a level τ left len).card
    c ≤ (observedResidual g p q a level τ left len).card ∧
      (observedResidual g p q a level τ left len).card ≤ c + 2*p*pairingWidth a level := by
  let F := fullResidual g p q a level τ left len
  let O := observedResidual g p q a level τ left len
  let w := pairingWidth a level
  have hsub : F ⊆ O := fullResidual_subset g p q a level τ left len
  refine ⟨Finset.card_le_card hsub, ?_⟩
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  have he := (Finset.card_le_card
    (observedResidual_sdiff_subset g p q a level τ left len hw)).trans (Finset.card_union_le _ _)
  simp only [card_intervalDemands] at he
  change (O \ F).card ≤ w*p+w*p at he
  change O.card ≤ F.card + 2*p*w
  rw [show 2*p*w = w*p+w*p by ring]
  omega

private theorem shifts_card {w : ℕ} (hw : 0 < w) (m : ℕ) (v : ℤ) :
    ((Finset.Ico (0 : ℤ) ((w*m : ℕ) : ℤ)).filter
      fun τ => τ % (w : ℤ) = v % (w : ℤ)).card = m := by
  have hw' : 0 < (w : ℤ) := by omega
  have h := Int.Ico_filter_modEq_card 0 ((w*m : ℕ) : ℤ) hw' v
  change (↑((Finset.Ico (0 : ℤ) ((w*m : ℕ) : ℤ)).filter
      (fun τ => τ % (w : ℤ) = v % (w : ℤ))).card : ℤ) = _ at h
  have hh : (((w*m : ℕ) : ℚ) - (v : ℚ)) / (w : ℚ) =
      (m : ℚ) + -(v : ℚ)/(w : ℚ) := by
    push_cast
    field_simp
    ring
  simp only [Int.cast_natCast, Int.cast_zero, zero_sub] at h
  rw [hh, Int.ceil_natCast_add, add_sub_cancel_right, max_eq_left (by positivity)] at h
  exact_mod_cast h

private theorem fullResidual_sum (g : ℤ → ℕ) (p q a level : ℕ) (left : ℤ) (len m : ℕ)
    (hw : 0 < pairingWidth a level) :
    let w := pairingWidth a level
    (∑ τ ∈ Finset.Ico (0 : ℤ) ((w*m : ℕ) : ℤ),
      (fullResidual g p q a level τ left len).card) =
      m * ∑ x ∈ Finset.range (len + 1 - w), (p*w - q*gapCount g (left + (x : ℤ)) w) := by
  dsimp only
  let w := pairingWidth a level
  simp_rw [fullResidual_card, fullWindowStarts, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hcount (x : ℕ) :
      (∑ τ ∈ Finset.Ico (0 : ℤ) ((w*m : ℕ) : ℤ),
        if (left + (x : ℤ)) % (w : ℤ) = τ % (w : ℤ) then
          p*w - q*gapCount g (left + (x : ℤ)) w else 0) =
        m * (p*w - q*gapCount g (left + (x : ℤ)) w) := by
    rw [← Finset.sum_filter, Finset.sum_const]
    have he : ((Finset.Ico (0 : ℤ) ((w*m : ℕ) : ℤ)).filter
        (fun τ => (left + (x : ℤ)) % (w : ℤ) = τ % (w : ℤ))) =
      (Finset.Ico (0 : ℤ) ((w*m : ℕ) : ℤ)).filter
        (fun τ => τ % (w : ℤ) = (left + (x : ℤ)) % (w : ℤ)) :=
      Finset.filter_congr fun _ _ => eq_comm
    rw [he, shifts_card hw]
    rfl
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => hcount x

private theorem gapCount_cast (g : ℤ → ℕ) (left : ℤ) (x w : ℕ) :
    (gapCount g (left + (x : ℤ)) w : ℝ) =
      windowZeroCount (fun i => (g (left + (i : ℤ)) : ℝ)) x w := by
  simp [gapCount, windowZeroCount, Nat.cast_add, add_assoc]

private theorem fullDeficit_sum_real (g : ℤ → ℕ) (p q a level : ℕ) (left : ℤ) (len : ℕ)
    (hq : 0 < q) (hw : 0 < pairingWidth a level) :
    let w := pairingWidth a level
    (↑(∑ x ∈ Finset.range (len + 1 - w), (p*w - q*gapCount g (left + (x : ℤ)) w)) : ℝ) =
      (q : ℝ)*w*slidingDeficit (fun i => (g (left + (i : ℤ)) : ℝ)) len ((p : ℝ)/q) w := by
  dsimp only
  let w := pairingWidth a level
  let G (i : ℕ) : ℝ := g (left + (i : ℤ))
  have hpoint (x : ℕ) :
      (↑(p*w - q*gapCount g (left + (x : ℤ)) w) : ℝ) =
      (q : ℝ) * max ((p : ℝ)/q*w - windowZeroCount G x w) 0 := by
    rw [← (nestedResidual_counts g p q a level (left + (x : ℤ))).1, ← gapCount_cast]
    simpa [w] using thresholdTokenDemandCount g p q a level hq (left + (x : ℤ)) 0
  change (↑(∑ x ∈ Finset.range (len + 1 - w), (p*w - q*gapCount g (left + (x : ℤ)) w)) : ℝ) =
    (q : ℝ)*w*slidingDeficit G len ((p : ℝ)/q) w
  rw [slidingDeficit_eq_total G len _ hw, Nat.cast_sum]
  calc
    _ = ∑ x ∈ Finset.range (len + 1 - w),
        (q : ℝ) * max ((p : ℝ)/q*w - windowZeroCount G x w) 0 :=
      Finset.sum_congr rfl fun x _ => hpoint x
    _ = _ := by
      rw [← Finset.mul_sum]
      let S := ∑ x ∈ Finset.range (len + 1 - w),
        max ((p : ℝ)/q*w - windowZeroCount G x w) 0
      change (q : ℝ)*S = (q : ℝ)*w*(S/w)
      rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]

/-- The exact probability that the demand is unpaired after the chosen level.
The translation, position, and demand index are uniform and independent. -/
noncomputable def lateDemandProbability (g : ℤ → ℕ) (p q a level : ℕ)
    (maxWidth : ℕ) (left : ℤ) (len : ℕ) : ℝ :=
  (↑(∑ τ ∈ Finset.Ico (0 : ℤ) (maxWidth : ℤ),
    (observedResidual g p q a level τ left len).card) : ℝ) / ((maxWidth : ℝ)*len*p)

/-- The uniform-shift sandwich of Lemma 7. The observation interval is
`[left,left+len)`, with no restriction on the padding outside that interval. -/
theorem thresholdTokenDemandSandwich (g : ℤ → ℕ) (p q a level last : ℕ)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hl : level ≤ last)
    (left : ℤ) (len : ℕ) (hlen : 0 < len) :
    let w := pairingWidth a level
    let c : ℝ := (p : ℝ)/q
    let F := slidingDeficit (fun i => (g (left + (i : ℤ)) : ℝ)) len c w
    let mass := c * len * lateDemandProbability g p q a level (pairingWidth a last) left len
    F ≤ mass ∧ mass ≤ F + 2*c*w := by
  let w := pairingWidth a level
  let W := pairingWidth a last
  let m := 2^(last-level)
  let c : ℝ := (p : ℝ)/q
  let F := slidingDeficit (fun i => (g (left + (i : ℤ)) : ℝ)) len c w
  let T (τ : ℤ) := (fullResidual g p q a level τ left len).card
  let S (τ : ℤ) := (observedResidual g p q a level τ left len).card
  let R := Finset.Ico (0 : ℤ) (W : ℤ)
  let Tsum := ∑ τ ∈ R, T τ
  let Ssum := ∑ τ ∈ R, S τ
  have hw : 0 < w := by unfold w pairingWidth; positivity
  have hW : 0 < W := by unfold W pairingWidth; positivity
  have he : W = w*m := by
    dsimp [W, w, m, pairingWidth]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hl]
  have hT : (Tsum : ℝ) = (q : ℝ)*W*F := by
    dsimp only [Tsum, R, T]
    rw [he, fullResidual_sum g p q a level left len m hw, Nat.cast_mul,
      fullDeficit_sum_real g p q a level left len hq hw, Nat.cast_mul]
    ring
  have hS₁ : Tsum ≤ Ssum := Finset.sum_le_sum fun τ _ =>
    (observedResidual_card_bounds g p q a level τ left len hw).1
  have hS₂ : Ssum ≤ Tsum + W*(2*p*w) := calc
    Ssum ≤ ∑ τ ∈ R, (T τ + 2*p*w) := Finset.sum_le_sum fun τ _ =>
      (observedResidual_card_bounds g p q a level τ left len hw).2
    _ = _ := by
      dsimp only [Tsum]
      rw [Finset.sum_add_distrib, Finset.sum_const]
      simp [R, Int.card_Ico]
  have hw' : (0 : ℝ) < W := by exact_mod_cast hW
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlen' : (0 : ℝ) < len := by exact_mod_cast hlen
  have hmass : c * len * lateDemandProbability g p q a level W left len =
      (Ssum : ℝ) / ((q : ℝ) * W) := by
    change (p : ℝ)/q * len * ((Ssum : ℝ) / (W*len*p)) = _
    field_simp
  change F ≤ c*len*lateDemandProbability g p q a level W left len ∧
    c*len*lateDemandProbability g p q a level W left len ≤ F + 2*c*w
  rw [hmass]
  constructor
  · apply (le_div_iff₀ (mul_pos hq' hw')).mpr
    have hs : (Tsum : ℝ) ≤ Ssum := by exact_mod_cast hS₁
    rw [hT] at hs
    simpa [mul_assoc, mul_comm, mul_left_comm] using hs
  · apply (div_le_iff₀ (mul_pos hq' hw')).mpr
    have hs : (Ssum : ℝ) ≤ (Tsum : ℝ) + (W : ℝ)*(2*p*w) := by exact_mod_cast hS₂
    rw [hT] at hs
    refine hs.trans_eq ?_
    dsimp [c]
    field_simp

/-- The uniform-shift sandwich of Lemma 1 for one demand per position. -/
theorem nestedTokenDemandSandwich (g : ℤ → ℕ) (a level last : ℕ)
    (ha : 0 < a) (hl : level ≤ last) (left : ℤ) (len : ℕ) (hlen : 0 < len) :
    let w := pairingWidth a level
    let F := slidingDeficit (fun i => (g (left + (i : ℤ)) : ℝ)) len 1 w
    let mass := len * lateDemandProbability g 1 1 a level (pairingWidth a last) left len
    F ≤ mass ∧ mass ≤ F + 2*w := by
  simpa using thresholdTokenDemandSandwich g 1 1 a level last
    (by decide) (by decide) ha hl left len hlen

/-- Whether the demand is still present immediately after its level cell has
been processed. -/
def demandUnpairedAt (g : ℤ → ℕ) (p q a : ℕ) (τ : ℤ) (d : GapDemand) (level : ℕ) : Prop :=
  d ∈ (nestedResidual g p q a level (cellStart τ (pairingWidth a level) d.1)).1

private theorem demandUnpairedAt_of_succ (g : ℤ → ℕ) (p q a level : ℕ)
    (τ : ℤ) (d : GapDemand) :
    demandUnpairedAt g p q a τ d (level+1) → demandUnpairedAt g p q a τ d level := by
  let w := pairingWidth a level
  let W := pairingWidth a (level+1)
  let x := cellStart τ W d.1
  let y := x+(w : ℤ)
  have hW : (W : ℤ) = 2*(w : ℤ) := by
    rw [show W = w+w from pairingWidth_succ a level, Nat.cast_add, two_mul]
  have hx : x % (w : ℤ) = τ % (w : ℤ) := by
    have he := cellStart_as_translation τ d.1 W
    change x = τ + (d.1 - τ) / (W : ℤ) * (W : ℤ) at he
    rw [he, hW, ← mul_assoc, Int.add_mul_emod_self_right]
  have hy : y % (w : ℤ) = τ % (w : ℤ) := by
    simpa [y, Int.add_emod] using hx
  intro h
  change d ∈ (nestedResidual g p q a (level+1) x).1 at h
  have hh : d ∈ (nestedResidual g p q a level x).1 ++ (nestedResidual g p q a level y).1 := by
    exact List.mem_of_mem_drop h
  have hstep (u : ℤ) (hu : u % (w : ℤ) = τ % (w : ℤ))
      (hmem : d ∈ (nestedResidual g p q a level u).1) :
      demandUnpairedAt g p q a τ d level := by
    have hd : d ∈ cellResidual g p q a level u := List.mem_toFinset.mpr hmem
    have hd' := (mem_intervalDemands d u w p).mp
      (cellResidual_subset g p q a level u hd)
    have he := cellStart_eq_of_mem τ d.1 u w hu hd'.1 hd'.2.1
    unfold demandUnpairedAt
    change d ∈ (nestedResidual g p q a level (cellStart τ w d.1)).1
    rw [he]
    exact hmem
  exact (List.mem_append.mp hh).elim (hstep x hx) (hstep y hy)

private theorem demandUnpairedAt_of_le (g : ℤ → ℕ) (p q a : ℕ)
    (τ : ℤ) (d : GapDemand) {level k : ℕ} (h : level ≤ k) :
    demandUnpairedAt g p q a τ d k → demandUnpairedAt g p q a τ d level := by
  induction h with
  | refl => exact id
  | @step k _ ih =>
    exact fun hk => ih (demandUnpairedAt_of_succ g p q a k τ d hk)

/-- The least level that pairs this demand, with `⊤` for a demand that is
unmet after the last level. -/
noncomputable def demandLabel (g : ℤ → ℕ) (p q a : ℕ) (τ : ℤ) (d : GapDemand)
    (last : ℕ) : ℕ∞ := by
  classical
  exact if h : ∃ l ≤ last, ¬ demandUnpairedAt g p q a τ d l then
    (Nat.find h : ℕ) else ⊤

/-- The residual state is exactly the event that the first-pairing label is
later than the observation level. -/
theorem demandUnpairedAt_iff_label (g : ℤ → ℕ) (p q a : ℕ) (τ : ℤ) (d : GapDemand)
    {level last : ℕ} (hl : level ≤ last) :
    demandUnpairedAt g p q a τ d level ↔ (level : ℕ∞) < demandLabel g p q a τ d last := by
  classical
  unfold demandLabel
  split_ifs with h
  · rw [ENat.natCast_lt_natCast]
    constructor
    · intro hu
      by_contra! hle
      exact (Nat.find_spec h).2 (demandUnpairedAt_of_le g p q a τ d hle hu)
    · intro hlt
      by_contra hu
      exact not_le_of_gt hlt (Nat.find_min' h ⟨hl, hu⟩)
  · refine ⟨fun _ => ENat.natCast_lt_top level, fun _ => ?_⟩
    by_contra hu
    exact h ⟨level, hl, hu⟩

/-- The probability numerator counts precisely the draws whose pairing label
is later than the chosen level. -/
theorem mem_observedResidual_iff_label (g : ℤ → ℕ) (p q a : ℕ)
    (τ left : ℤ) (d : GapDemand) (len : ℕ) {level last : ℕ} (hl : level ≤ last) :
    d ∈ observedResidual g p q a level τ left len ↔
      left ≤ d.1 ∧ d.1 < left + (len : ℤ) ∧ d.2 < p ∧
        (level : ℕ∞) < demandLabel g p q a τ d last := by
  rw [observedResidual, Finset.mem_filter, mem_intervalDemands]
  have hd : d ∈ cellResidual g p q a level (cellStart τ (pairingWidth a level) d.1) ↔
      demandUnpairedAt g p q a τ d level := List.mem_toFinset
  rw [hd, demandUnpairedAt_iff_label g p q a τ d hl]
  tauto

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
