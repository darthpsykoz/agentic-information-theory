import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PhaseExcess
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairExtraction
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairSignature
import Mathlib.Algebra.Order.Chebyshev

/-! Direct matching of the phase cells on two actual unit-gap words. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private theorem pairLcs_unit_append (first first' second second' : List ℕ) :
    pairLcsLength (unitGapWord false first) (unitGapWord false second) +
        pairLcsLength (unitGapWord false first') (unitGapWord false second') ≤
      pairLcsLength (unitGapWord false (first++first')) (unitGapWord false (second++second')) := by
  simpa [unitGapWord, Fin.sum_univ_two] using
    (piecewise_pairLcsLength_le (k:=2) [] ![unitGapWord false first,unitGapWord false first']
      ![unitGapWord false second,unitGapWord false second'])

private theorem pairLcs_unit_ones (first second : List ℕ) (hlen : first.length=second.length) :
    first.length ≤ pairLcsLength (unitGapWord false first) (unitGapWord false second) := by
  have hfirst : List.replicate first.length true <+ unitGapWord false first := by
    simp [List.replicate_sublist_iff]
  have hsecond : List.replicate first.length true <+ unitGapWord false second := by
    simp [List.replicate_sublist_iff,hlen]
  simpa only [List.length_replicate] using le_pairLcsLength hfirst hsecond

/-- Excess above the width in an actual contiguous gap slice. -/
def pairNatCellExcess (g : List ℕ) (x v : ℕ) : ℕ :=
  (((g.drop x).take v).sum - v)

private theorem pairNatCellExcess_drop (g : List ℕ) (a x v : ℕ) :
    pairNatCellExcess (g.drop a) x v = pairNatCellExcess g (a+x) v := by
  simp [pairNatCellExcess,List.drop_drop]

private theorem pairLcs_unit_consecutive_cells (v q : ℕ) (first second : List ℕ)
    (hlen : first.length = second.length) (hq : q*v ≤ first.length) :
    first.length +
      (∑ i ∈ Finset.range q, min (pairNatCellExcess first (i*v) v) (pairNatCellExcess second (i*v) v)) ≤
      pairLcsLength (unitGapWord false first) (unitGapWord false second) := by
  induction q generalizing first second with
  | zero => simpa using pairLcs_unit_ones first second hlen
  | succ q ih =>
    have hp : v ≤ first.length := by rw [Nat.succ_mul] at hq; omega
    have hs : v ≤ second.length := hlen ▸ hp
    obtain ⟨out,hout₁,hout₂,hout⟩ := pairDirectCell_subsequence (first.take v) (second.take v)
      (by simp [List.length_take,hlen])
    have hout' := le_pairLcsLength hout₁ hout₂
    rw [hout, List.length_take, min_eq_left hp, List.length_take, min_eq_left hs] at hout'
    have ht := ih (first.drop v) (second.drop v)
      (by simp [List.length_drop,hlen]) (by rw [List.length_drop]; rw [Nat.succ_mul] at hq; omega)
    have hsum := pairLcs_unit_append (first.take v) (first.drop v) (second.take v) (second.drop v)
    rw [List.take_append_drop,List.take_append_drop] at hsum
    have hzero : (first.take v).sum - v = pairNatCellExcess first 0 v := by simp [pairNatCellExcess]
    have hzero' : (second.take v).sum - v = pairNatCellExcess second 0 v := by simp [pairNatCellExcess]
    rw [hzero,hzero'] at hout'
    rw [List.length_drop] at ht
    simp only [pairNatCellExcess_drop] at ht
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mul,Nat.succ_mul,Nat.add_comm v] at *
    omega

/-- The complete cells of a phase in increasing order of cell index. -/
theorem phaseWindowStarts_eq_map {B v φ : ℕ} (hv : 0 < v) (hφ : φ < v) :
    phaseWindowStarts B v φ =
      (Finset.range ((B-φ)/v)).map
        ⟨(fun i => φ+i*v), fun _ _ h => (Nat.mul_left_inj hv.ne').mp (Nat.add_left_cancel h)⟩ := by
  ext x
  rw [mem_phaseWindowStarts hv hφ, Finset.mem_map]
  constructor
  · rintro ⟨i,rfl,hi⟩
    refine ⟨i,Finset.mem_range.mpr ?_,rfl⟩
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hv).mpr
    rw [Nat.succ_mul]
    omega
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i,rfl,?_⟩
    have h := (Nat.le_div_iff_mul_le hv).mp (Finset.mem_range.mp hi)
    rw [Nat.succ_mul] at h
    have hφB : φ ≤ B := by
      by_contra! hbad
      rw [Nat.sub_eq_zero_of_le hbad.le] at h
      omega
    have hsub := Nat.sub_add_cancel hφB
    change φ+i*v+v ≤ B
    omega

/-- The real excess agrees with the excess of the actual gap slice. -/
theorem real_window_gain_of_nat (g : List ℕ) (x v : ℕ) :
    pairCellExcess (fun i => (g.getD i 0 : ℝ)) x v = (pairNatCellExcess g x v : ℝ) := by
  rw [pairCellExcess,windowZeroCount_list,pairNatCellExcess]
  let z := ((g.drop x).take v).sum
  change max ((z : ℝ)-v) 0 = ((z-v : ℕ) : ℝ)
  by_cases hv : v≤z
  · rw [Nat.cast_sub hv, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hv))]
  · have hz : z≤v := Nat.le_of_lt (Nat.lt_of_not_ge hv)
    rw [Nat.sub_eq_zero_of_le hz, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast hz))]

/-- Matching the complete phase cells and all other one positions gives an
actual common subsequence bound for the two whole blocks. -/
theorem pairDirect_phase_bound (first second : List ℕ) (hlen : first.length = second.length)
    {v φ : ℕ} (hv : 0 < v) (hφ : φ < v) :
    first.length + ∑ x ∈ phaseWindowStarts first.length v φ,
        min (pairNatCellExcess first x v) (pairNatCellExcess second x v) ≤
      pairLcsLength (unitGapWord false first) (unitGapWord false second) := by
  have hpre := pairLcs_unit_ones (first.take φ) (second.take φ) (by simp [List.length_take,hlen])
  have htail := pairLcs_unit_consecutive_cells v ((first.length-φ)/v) (first.drop φ) (second.drop φ)
    (by simp [List.length_drop,hlen]) (by rw [List.length_drop]; exact Nat.div_mul_le_self _ _)
  have hsum := pairLcs_unit_append (first.take φ) (first.drop φ) (second.take φ) (second.drop φ)
  rw [List.take_append_drop,List.take_append_drop] at hsum
  rw [List.length_take] at hpre
  rw [List.length_drop] at htail
  simp only [pairNatCellExcess_drop] at htail
  rw [phaseWindowStarts_eq_map hv hφ,Finset.sum_map]
  change first.length+∑ i ∈ Finset.range ((first.length-φ)/v),
    min (pairNatCellExcess first (φ+i*v) v) (pairNatCellExcess second (φ+i*v) v) ≤ _
  omega

/-- The gain of a cell after capping its excess at `k v`. -/
noncomputable def pairCappedCellExcess (k : ℝ) (v : ℕ) (g : List ℕ) (x : ℕ) : ℝ :=
  min (pairCellExcess (fun i => (g.getD i 0 : ℝ)) x v) (k*(v : ℝ))

private theorem pairCapped_bounds {k : ℝ} (hk : 0 ≤ k) (v : ℕ) (g : List ℕ) (x : ℕ) :
    0 ≤ pairCappedCellExcess k v g x ∧ pairCappedCellExcess k v g x ≤ k*(v : ℝ) :=
  ⟨le_min (le_max_right _ _) (by positivity),min_le_right _ _⟩

private theorem pairCapped_phase_diff (g : List ℕ) {v : ℕ} (hv : 0 < v)
    (k : ℝ) :
    pairPhaseExcess (fun i => (g.getD i 0 : ℝ)) 0 g.length v 0 -
      pairPhaseExcess (fun i => (g.getD i 0 : ℝ)) 0 g.length v k =
      (∑ x ∈ Finset.range (g.length+1-v), pairCappedCellExcess k v g x)/(v : ℝ) := by
  unfold pairPhaseExcess pairCappedCellExcess
  rw [sum_phaseWindowStarts hv, sum_phaseWindowStarts hv, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [zero_add,zero_mul,sub_zero]
  let e := pairCellExcess (fun i => (g.getD i 0 : ℝ)) x v
  change max e 0-max (e-k*v) 0 = min e (k*v)
  rw [max_eq_left (show 0 ≤ e from le_max_right _ _)]
  rcases le_total e (k*(v : ℝ)) with h | h
  · simp [max_eq_right (sub_nonpos.mpr h),min_eq_left h]
  · rw [max_eq_left (sub_nonneg.mpr h),min_eq_right h]
    ring

private theorem cell_product_le_min {d s t : ℝ} (hd : 0 < d)
    (hs : 0 ≤ s) (hsd : s ≤ d) (ht : 0 ≤ t) (htd : t ≤ d) : s*t/d ≤ min s t := by
  apply (div_le_iff₀ hd).mpr
  rcases le_total s t with h | h
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonneg_left htd hs
  · rw [min_eq_right h,mul_comm s t]
    exact mul_le_mul_of_nonneg_left hsd ht

/-- The pointwise lower bound obtained by averaging actual phase matches. -/
theorem pairDirect_phase_product_bound (first second : List ℕ)
    (hlen : first.length=second.length) {v : ℕ} (hv : 0 < v) {k : ℝ} (hk : 0 < k) :
    let B := first.length
    (B : ℝ) + (∑ x ∈ Finset.range (B+1-v),
      pairCappedCellExcess k v first x * pairCappedCellExcess k v second x) /
        (k*(v : ℝ)*(v : ℝ)) ≤ pairLcsLength (unitGapWord false first) (unitGapWord false second) := by
  let B := first.length
  let gain (x : ℕ) := pairCappedCellExcess k v first x * pairCappedCellExcess k v second x
  let L : ℝ := pairLcsLength (unitGapWord false first) (unitGapWord false second)
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hd : 0 < k*(v : ℝ) := mul_pos hk hv'
  have hphase (φ : ℕ) (hφ : φ ∈ Finset.range v) :
      (B : ℝ)+(∑ x ∈ phaseWindowStarts B v φ, gain x)/(k*(v : ℝ)) ≤ L := by
    have hn := pairDirect_phase_bound first second hlen hv (Finset.mem_range.mp hφ)
    have hcast : (B : ℝ)+∑ x ∈ phaseWindowStarts B v φ,
        min (pairCellExcess (fun i => (first.getD i 0 : ℝ)) x v)
          (pairCellExcess (fun i => (second.getD i 0 : ℝ)) x v) ≤ L := by
      simp only [real_window_gain_of_nat,← Nat.cast_min,← Nat.cast_sum,← Nat.cast_add]
      dsimp only [B,L]
      exact_mod_cast hn
    have hgain : (∑ x ∈ phaseWindowStarts B v φ, gain x)/(k*(v : ℝ)) ≤
        ∑ x ∈ phaseWindowStarts B v φ,
          min (pairCellExcess (fun i => (first.getD i 0 : ℝ)) x v)
            (pairCellExcess (fun i => (second.getD i 0 : ℝ)) x v) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨h₀,h₁⟩ := pairCapped_bounds hk.le v first x
      obtain ⟨h₂,h₃⟩ := pairCapped_bounds hk.le v second x
      exact (cell_product_le_min hd h₀ h₁ h₂ h₃).trans
        (min_le_min (min_le_left _ _) (min_le_left _ _))
    linarith only [hgain,hcast]
  have hsum := Finset.sum_le_sum hphase
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_div,sum_phaseWindowStarts hv] at hsum
  change (B : ℝ)+(∑ x ∈ Finset.range (B+1-v), gain x)/(k*(v : ℝ)*(v : ℝ)) ≤ L
  have h := (div_le_div_of_nonneg_right hsum hv'.le)
  rw [add_div,mul_div_cancel_left₀ _ hv'.ne',mul_div_cancel_left₀ _ hv'.ne',div_div] at h
  exact h

noncomputable def pairDirect_wordMean {A : Type*} (C : Finset A) (f : A → ℝ) : ℝ :=
  (∑ a ∈ C, f a)/(C.card : ℝ)

theorem pairDirect_wordMean_le_of_forall {A : Type*} (C : Finset A) (hC : C.Nonempty)
    (f : A → ℝ) {a : ℝ} (h : ∀ w ∈ C, a ≤ f w) : a ≤ pairDirect_wordMean C f := by
  have hcard : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  apply (le_div_iff₀ hcard).mpr
  have hs := Finset.sum_le_sum h
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm _ a] using hs

theorem pairDirect_mean_sum_product {A : Type*} (C : Finset A) (hC : C.Nonempty)
    (S : Finset ℕ) (s : A → ℕ → ℝ) (B d : ℝ) (hd : 0 < d) :
    pairMean C (fun a b => B+(∑ x ∈ S, s a x*s b x)/d) =
      B+(∑ x ∈ S, (pairDirect_wordMean C (fun w => s w x))^2)/d := by
  have hcp : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hcard : (C.card : ℝ) ≠ 0 := hcp.ne'
  unfold pairMean pairDirect_wordMean
  have hsum (a : A) : (∑ b ∈ C, ∑ x ∈ S, s a x*s b x) =
      ∑ x ∈ S, s a x*(∑ b ∈ C, s b x) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,nsmul_eq_mul, hsum]
  rw [Finset.sum_comm (s:=C) (t:=S)]
  simp only [← Finset.sum_mul]
  have ht (x : ℕ) : (∑ a ∈ C, s a x) * (∑ b ∈ C, s b x)/(C.card : ℝ)^2 =
      ((∑ a ∈ C, s a x)/(C.card : ℝ))^2 := by
    rw [div_pow,pow_two (∑ a ∈ C, s a x)]
  rw [add_div]
  congr 1
  · field_simp
  · rw [div_right_comm,Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => ht x)

/-- The exact quadratic averaged matching bound from a uniform lower bound
on the difference of the two phase-averaged excesses. -/
theorem pairDirect_mean_of_phase_diff {A : Type*} (C : Finset A) (hC : C.Nonempty)
    (gaps : A → List ℕ) {B v : ℕ} (hB : 0 < B) (hv : 0 < v) {k : ℝ} (hk : 0 < k)
    (hlen : ∀ w ∈ C, (gaps w).length=B) (Δ : ℝ)
    (hdiff : ∀ w ∈ C,
      (B : ℝ)*Δ ≤ pairPhaseExcess (fun i => ((gaps w).getD i 0 : ℝ)) 0 B v 0 -
        pairPhaseExcess (fun i => ((gaps w).getD i 0 : ℝ)) 0 B v k) :
    (B : ℝ)+(B : ℝ)/k*(max Δ 0)^2 ≤ pairMean C (fun a b =>
      pairLcsLength (unitGapWord false (gaps a)) (unitGapWord false (gaps b))) := by
  let S := Finset.range (B+1-v)
  let s (a : A) (x : ℕ) := pairCappedCellExcess k v (gaps a) x
  let m (x : ℕ) := pairDirect_wordMean C (fun a => s a x)
  let d := k*(v : ℝ)*(v : ℝ)
  let α := max Δ 0
  have hB' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hd : 0 < d := by dsimp [d]; positivity
  have hα : 0 ≤ α := le_max_right _ _
  have hsumB (a : A) (ha : a ∈ C) : (B : ℝ)*(v : ℝ)*α ≤ ∑ x ∈ S, s a x := by
    have ht := pairCapped_phase_diff (gaps a) hv k
    rw [hlen a ha] at ht
    have hf := hdiff a ha
    rw [ht] at hf
    have hf' := (le_div_iff₀ hv').mp hf
    have hnn : 0 ≤ ∑ x ∈ S, s a x :=
      Finset.sum_nonneg fun x _ => (pairCapped_bounds hk.le v (gaps a) x).1
    rcases le_total Δ 0 with hh | hh
    · simpa only [α,max_eq_right hh,mul_zero] using hnn
    · simpa only [α,max_eq_left hh] using (show (B : ℝ)*v*Δ ≤ ∑ x ∈ S, s a x by
        calc
          _ = ((B : ℝ)*Δ)*v := by ring
          _ ≤ _ := hf')
  have hmean := pairDirect_wordMean_le_of_forall C hC (fun a => ∑ x ∈ S, s a x) hsumB
  unfold pairDirect_wordMean at hmean
  rw [Finset.sum_comm,Finset.sum_div] at hmean
  change (B : ℝ)*v*α ≤ ∑ x ∈ S, m x at hmean
  have hcount : (S.card : ℝ) ≤ B := by
    change ((Finset.range (B+1-v)).card : ℝ) ≤ B
    rw [Finset.card_range]
    exact_mod_cast (show B+1-v≤B by omega)
  have hcs := (sq_sum_le_card_mul_sum_sq (s:=S) (f:=m)).trans
    (mul_le_mul_of_nonneg_right hcount (Finset.sum_nonneg fun x _ => sq_nonneg (m x)))
  have hsquare := (pow_le_pow_left₀ (show 0 ≤ (B : ℝ)*v*α by positivity) hmean 2).trans hcs
  have hcoef : (B : ℝ)*(v*α)^2 ≤ ∑ x ∈ S, (m x)^2 := by
    apply (mul_le_mul_iff_of_pos_left hB').mp
    nlinarith only [hsquare]
  have hgain : (B : ℝ)/k*α^2 ≤ (∑ x ∈ S, (m x)^2)/d := by
    apply (le_div_iff₀ hd).mpr
    convert hcoef using 1
    dsimp [d]
    field_simp
  have hL : pairMean C (fun a b => (B : ℝ)+(∑ x ∈ S,s a x*s b x)/d) ≤
      pairMean C (fun a b => pairLcsLength (unitGapWord false (gaps a)) (unitGapWord false (gaps b))) := by
    unfold pairMean
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
    have hs := pairDirect_phase_product_bound (gaps a) (gaps b) ((hlen a ha).trans (hlen b hb).symm) hv hk
    simpa only [hlen a ha] using hs
  rw [pairDirect_mean_sum_product C hC S s B d hd] at hL
  exact (add_le_add (le_refl (B : ℝ)) hgain).trans hL

/-- Lemma 10 on the common signature's actual block subwords. Both words are
drawn independently and uniformly from the same finite class. -/
theorem pairDirect_mean (C : Finset (List Bool)) (hC : C.Nonempty)
    (gaps : List Bool → List ℕ) {B v l : ℕ} (hB : 0 < B) (hv : 0 < v) (hl : 2 ≤ l)
    (Γ : Set ℝ) {k : ℝ} (hk : 0 < k) (hΓ₀ : (1 : ℝ) ∈ Γ) (hΓk : 1+k ∈ Γ)
    (H₀ Hk : ℝ) (hlen : ∀ w ∈ C, (gaps w).length=B)
    (hcommon : ∀ w ∈ C, let g (i : ℕ) := ((gaps w).getD i 0 : ℝ)
      pairSelectedWidth g B = v ∧ pairNormalizedExcess g B v 0 = H₀ ∧ pairNormalizedExcess g B v k = Hk)
    (hreg : ∀ w ∈ C, let g (i : ℕ) := ((gaps w).getD i 0 : ℝ)
      pairBlockDensity g B ≤ 2 ∧
      (∀ a N, a+N≤B → |windowZeroCount g a N-pairBlockDensity g B*N| ≤ 7*(B : ℝ)/l) ∧
      (∀ a N, a+N≤B → ∀ c ∈ Γ, ∀ h, 0 < h → h ≤ B →
        |slidingDeficit (fun i => g (a+i)) N c h - (N : ℝ)/B*slidingDeficit g B c h|
          ≤ (5*c+8)*(B : ℝ)/l + 3*c*h)) :
    (B : ℝ)+(B : ℝ)/k*(max (H₀-Hk-(pairPhaseError B l v 0+pairPhaseError B l v k)/(B : ℝ)) 0)^2 ≤
      pairMean C (fun a b => pairLcsLength (unitGapWord false (gaps a))
        (unitGapWord false (gaps b))) := by
  apply pairDirect_mean_of_phase_diff C hC gaps hB hv hk hlen
  intro w hw
  let g (i : ℕ) := ((gaps w).getD i 0 : ℝ)
  obtain ⟨he,h₀,hk'⟩ := hcommon w hw
  obtain ⟨hρ,hZ,hF⟩ := hreg w hw
  have ht := (pairPhaseAveragedExcess g (fun i => Nat.cast_nonneg _) hB hl Γ
    (show 0 < pairSelectedWidth g B by rw [he]; exact hv) hρ hZ hF).1
  have ha := ht 0 le_rfl (by simpa using hΓ₀) 0 B (by simp)
  have hb := ht k hk.le hΓk 0 B (by simp)
  rw [he,h₀] at ha
  rw [he,hk'] at hb
  have hBn : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hBp : (B : ℝ) ≠ 0 := hBn.ne'
  have hcancel : (B : ℝ)*((pairPhaseError B l v 0+pairPhaseError B l v k)/(B : ℝ)) =
      pairPhaseError B l v 0+pairPhaseError B l v k := by field_simp
  rw [mul_sub,hcancel]
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2]

/-- Equal integer signature coordinates give exactly the same normalized
excess at the corresponding rational threshold. -/
theorem pairNormalizedExcess_eq_of_signature (g h : ℕ → ℕ) {B p q v : ℕ}
    (hq : 0 < q) (hv : 0 < v) {β : ℝ} (hβ : 1+β = (p : ℝ)/q)
    (hz : (∑ i ∈ Finset.range B, g i) = ∑ i ∈ Finset.range B, h i)
    (hd : pairDeficitNumerator g B p q v = pairDeficitNumerator h B p q v) :
    pairNormalizedExcess (fun i => (g i : ℝ)) B v β =
      pairNormalizedExcess (fun i => (h i : ℝ)) B v β := by
  unfold pairNormalizedExcess pairBlockDensity
  have hz' : windowZeroCount (fun i => (g i : ℝ)) 0 B =
      windowZeroCount (fun i => (h i : ℝ)) 0 B := by
    simp only [windowZeroCount,zero_add,← Nat.cast_sum,hz]
  have hdef :
      slidingDeficit (fun i => (g i : ℝ)) B ((p : ℝ)/q) v =
        slidingDeficit (fun i => (h i : ℝ)) B ((p : ℝ)/q) v := by
    apply mul_left_cancel₀ (mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hv)).ne'
    rw [pairDeficitNumerator_eq g B p hq hv,pairDeficitNumerator_eq h B p hq hv,hd]
  rw [hz',hβ,hdef]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
