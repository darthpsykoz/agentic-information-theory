import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTraversal
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.TwoEndedScalars
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The final concatenation and distinct-pair extraction in the two-ended deletion bound. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private def commonSubsequences (x y : List Bool) : Finset (List Bool) :=
  x.sublists.toFinset ∩ y.sublists.toFinset

private theorem mem_commonSubsequences {x y w : List Bool} :
    w ∈ commonSubsequences x y ↔ w.Sublist x ∧ w.Sublist y := by
  simp [commonSubsequences, List.mem_sublists]

/-- The largest length of an actual common subsequence of two binary words. -/
def pairLcsLength (x y : List Bool) : ℕ := (commonSubsequences x y).sup List.length

private theorem exists_pairLcsLength (x y : List Bool) :
    ∃ w : List Bool, w.Sublist x ∧ w.Sublist y ∧ pairLcsLength x y = w.length := by
  have h : (commonSubsequences x y).Nonempty := ⟨[], mem_commonSubsequences.mpr
    ⟨List.nil_sublist _, List.nil_sublist _⟩⟩
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_sup _ h List.length
  exact ⟨w, (mem_commonSubsequences.mp hw).1, (mem_commonSubsequences.mp hw).2, he⟩

/-- Every common subsequence bounds the actual pair LCS from below. -/
theorem le_pairLcsLength {x y w : List Bool} (hx : w.Sublist x) (hy : w.Sublist y) :
    w.length ≤ pairLcsLength x y := Finset.le_sup (mem_commonSubsequences.mpr ⟨hx, hy⟩)

private theorem pairLcsLength_le (x y : List Bool) : pairLcsLength x y ≤ x.length := by
  obtain ⟨w, hx, _, he⟩ := exists_pairLcsLength x y
  exact he.le.trans hx.length_le

private theorem flatten_sublist_of_pointwise {k : ℕ} (f g : Fin k → List Bool)
    (h : ∀ i, (f i).Sublist (g i)) : (List.ofFn f).flatten <+ (List.ofFn g).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatten_cons]
    exact (h 0).append (ih _ _ fun i => h i.succ)

private theorem flatten_length {k : ℕ} (f : Fin k → List Bool) :
    (List.ofFn f).flatten.length = ∑ i, (f i).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih, Fin.sum_univ_succ]

/-- Concatenating longest subsequences from the ordered pieces keeps their total length plus the common prefix. -/
theorem piecewise_pairLcsLength_le {k : ℕ} (p : List Bool) (f g : Fin k → List Bool) :
    p.length + (∑ i, pairLcsLength (f i) (g i)) ≤
      pairLcsLength (p ++ (List.ofFn f).flatten) (p ++ (List.ofFn g).flatten) := by
  classical
  choose w hw₁ hw₂ hlength using fun i => exists_pairLcsLength (f i) (g i)
  have hw := le_pairLcsLength (List.Sublist.append (List.Sublist.refl p) (flatten_sublist_of_pointwise w f hw₁))
    (List.Sublist.append (List.Sublist.refl p) (flatten_sublist_of_pointwise w g hw₂))
  simpa only [List.length_append, flatten_length, hlength] using hw

/-- Expectation on two independent uniform draws from a nonempty finite set. -/
noncomputable def pairMean {A : Type*} (C : Finset A) (f : A → A → ℝ) : ℝ :=
  (∑ x ∈ C, ∑ y ∈ C, f x y) / (C.card : ℝ)^2

private theorem pairMean_mono {A : Type*} (C : Finset A) {f g : A → A → ℝ}
    (h : ∀ x ∈ C, ∀ y ∈ C, f x y ≤ g x y) : pairMean C f ≤ pairMean C g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum fun y hy => h x hx y hy) (sq_nonneg _)

private theorem pairMean_const_add_sum {A J : Type*} [Fintype J] (C : Finset A) (hC : C.Nonempty)
    (c : ℝ) (f : J → A → A → ℝ) :
    pairMean C (fun x y => c + ∑ j, f j x y) = c + ∑ j, pairMean C (f j) := by
  have hpos : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  unfold pairMean
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hswap : (∑ x ∈ C, ∑ y ∈ C, ∑ j, f j x y) = ∑ j, ∑ x ∈ C, ∑ y ∈ C, f j x y := by
    simp_rw [Finset.sum_comm (s := C) (t := Finset.univ)]
  rw [hswap, ← Finset.sum_div]
  field_simp <;> ring

/-- The mean over all ordered pairs is at most a bound on distinct pairs plus the diagonal penalty. -/
theorem exists_distinct_pair_of_large_mean (C : Finset (List Bool)) (hC : C.Nonempty)
    (n : ℕ) (hlen : ∀ x ∈ C, x.length = n) {t : ℝ} (ht : 0 ≤ t)
    (hmean : t + n / (C.card : ℝ) < pairMean C (fun x y => pairLcsLength x y)) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∃ w : List Bool, t ≤ (w.length : ℝ) ∧ w.Sublist x ∧ w.Sublist y := by
  classical
  by_contra! hn
  have hpoint x (hx : x ∈ C) y (hy : y ∈ C) :
      (pairLcsLength x y : ℝ) ≤ t + (if x = y then (n : ℝ) else 0) := by
    by_cases hxy : x = y
    · have h := pairLcsLength_le x y
      rw [hlen x hx] at h
      have h' : (pairLcsLength x y : ℝ) ≤ n := by exact_mod_cast h
      simpa [hxy] using h'.trans (le_add_of_nonneg_left ht)
    · obtain ⟨w, hwx, hwy, hL⟩ := exists_pairLcsLength x y
      rw [hL]
      have hlt : (w.length : ℝ) < t := lt_of_not_ge (fun hw => hn x hx y hy hxy w hw hwx hwy)
      simpa [hxy] using hlt.le
  have hdiag : pairMean C (fun x y => t + if x = y then (n : ℝ) else 0) =
      t + n / (C.card : ℝ) := by
    have hp : 0 < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
    unfold pairMean
    have hr x (hx : x ∈ C) : (∑ y ∈ C, (t + if x = y then (n : ℝ) else 0)) = C.card * t + n := by
      rw [Finset.sum_add_distrib]
      simp [eq_comm, hx, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hr]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp <;> ring
  have hm := pairMean_mono C hpoint
  rw [hdiag] at hm
  exact (not_lt_of_ge hm) hmean

private theorem piecewise_pairLcsLength_mean {k lead : ℕ} (C : Finset (List Bool))
    (hC : C.Nonempty) (gaps : List Bool → Fin k → List ℕ)
    (hdecomp : ∀ x ∈ C, x = List.replicate lead false ++
      (List.ofFn fun i => unitGapWord false (gaps x i)).flatten) :
    (lead : ℝ) + ∑ i, pairMean C (fun x y => pairLcsLength
      (unitGapWord false (gaps x i)) (unitGapWord false (gaps y i))) ≤
      pairMean C (fun x y => pairLcsLength x y) := by
  rw [← pairMean_const_add_sum C hC]
  apply pairMean_mono
  intro x hx y hy
  have h := piecewise_pairLcsLength_le (List.replicate lead false)
    (fun i => unitGapWord false (gaps x i)) (fun i => unitGapWord false (gaps y i))
  rw [← hdecomp x hx, ← hdecomp y hy, List.length_replicate] at h
  exact_mod_cast h

private theorem pairMean_ge_const {A : Type*} (C : Finset A) (hC : C.Nonempty)
    (f : A → A → ℝ) (a : ℝ) (h : ∀ x ∈ C, ∀ y ∈ C, a ≤ f x y) :
    a ≤ pairMean C f := by
  have hc : (C.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hC.card_pos).ne'
  have hval : pairMean C (fun _ _ => a) = a := by
    unfold pairMean
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp <;> ring
  exact hval ▸ pairMean_mono C h

private theorem piece_mean_ge_monoBit (C : Finset (List Bool)) (hC : C.Nonempty)
    (gaps : List Bool → List ℕ) (w z : ℕ)
    (hw : ∀ x ∈ C, (gaps x).length = w) (hz : ∀ x ∈ C, (gaps x).sum = z) :
    max (w : ℝ) z ≤ pairMean C (fun x y => pairLcsLength
      (unitGapWord false (gaps x)) (unitGapWord false (gaps y))) := by
  apply pairMean_ge_const C hC
  intro x hx y hy
  rw [max_le_iff]
  constructor
  · exact_mod_cast (show w ≤ pairLcsLength (unitGapWord false (gaps x)) (unitGapWord false (gaps y)) from by
      simpa using le_pairLcsLength (w := List.replicate w true)
        (by simp [List.replicate_sublist_iff, hw x hx]) (by simp [List.replicate_sublist_iff, hw y hy]))
  · exact_mod_cast (show z ≤ pairLcsLength (unitGapWord false (gaps x)) (unitGapWord false (gaps y)) from by
      simpa using le_pairLcsLength (w := List.replicate z false)
        (by simp [List.replicate_sublist_iff, hz x hx]) (by simp [List.replicate_sublist_iff, hz y hy]))

/-- The exact final expectation estimate for a class with common block data, from the paper's
local good-block estimate and its bound on the total exceptional and remainder width. -/
theorem pairSignatureClass_mean_bound {k lead n M l : ℕ} {θ : ℝ}
    (C : Finset (List Bool)) (hC : C.Nonempty) (gaps : List Bool → Fin k → List ℕ)
    (width zeros : Fin k → ℕ) (good : Fin k → Bool)
    (hdecomp : ∀ x ∈ C, x = List.replicate lead false ++
      (List.ofFn fun i => unitGapWord false (gaps x i)).flatten)
    (hw : ∀ x ∈ C, ∀ i, (gaps x i).length = width i)
    (hz : ∀ x ∈ C, ∀ i, (gaps x i).sum = zeros i)
    (hwidth : ∑ i, width i = M) (hsize : lead + M + ∑ i, zeros i = n)
    (hM : n ≤ 2 * M) (hl : 0 < l) (hθ : 0 ≤ θ)
    (hbad : (∑ i, if good i = false ∧ zeros i ≤ 2 * width i then (width i : ℝ) else 0) ≤
      4 * M / (l : ℝ))
    (hgood : ∀ i, good i = true →
      (1 + pairGain - pairAlpha - θ) * width i + pairAlpha * zeros i ≤
        pairMean C (fun x y => pairLcsLength (unitGapWord false (gaps x i))
          (unitGapWord false (gaps y i)))) :
    ((1 + pairGain) / 2 - θ - 1 / (l : ℝ)) * n ≤
      pairMean C (fun x y => pairLcsLength x y) := by
  let a := pairAlpha
  let r := pairGain
  let bad (i : Fin k) : ℝ := if good i = false ∧ zeros i ≤ 2 * width i then width i else 0
  let means (i : Fin k) := pairMean C (fun x y => pairLcsLength
    (unitGapWord false (gaps x i)) (unitGapWord false (gaps y i)))
  have ha : 0 ≤ a := by dsimp [a]; linarith [pairScalarBounds.1]
  have ha₁ : 0 ≤ 1 - a := by dsimp [a]; linarith [pairScalarBounds.2.1]
  have hr : 0 ≤ r := by dsimp [r]; linarith [pairScalarBounds.2.2.1]
  have hr₁ : 4 * r ≤ 1 := by dsimp [r]; linarith [pairScalarBounds.2.2.2.1]
  have hgap : 0 ≤ 1 - r - a := by dsimp [r,a]; linarith [pairScalarBounds.2.1, pairScalarBounds.2.2.2.1]
  have hcoef : 0 ≤ 1 + r - 2*a := by dsimp [r,a]; linarith [pairScalarBounds.2.1, pairScalarBounds.2.2.1]
  have hlocal (i : Fin k) :
      (1 + r - a) * width i + a * zeros i - θ * width i - r * bad i ≤ means i := by
    have hw₀ : (0 : ℝ) ≤ width i := by positivity
    have hzw := piece_mean_ge_monoBit C hC (fun x => gaps x i) (width i) (zeros i)
      (fun x hx => hw x hx i) (fun x hx => hz x hx i)
    by_cases hgoodi : good i = true
    · have hh := hgood i hgoodi
      simp [bad, hgoodi]
      linarith
    · have hfalse : good i = false := Bool.eq_false_iff.mpr hgoodi
      by_cases hzi : zeros i ≤ 2 * width i
      · have hmix : (1 - a) * width i + a * zeros i ≤ max (width i : ℝ) (zeros i) := by
          have h₁ := mul_le_mul_of_nonneg_left (le_max_left (width i : ℝ) (zeros i : ℝ)) ha₁
          have h₂ := mul_le_mul_of_nonneg_left (le_max_right (width i : ℝ) (zeros i : ℝ)) ha
          linarith
        simp only [bad, hfalse, hzi, and_self, if_true]
        exact (by linarith [mul_nonneg hθ hw₀] : _ ≤ max (width i : ℝ) (zeros i)).trans hzw
      · have hlarge : 2 * (width i : ℝ) ≤ zeros i := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hzi))
        have h₁ := mul_le_mul_of_nonneg_left hlarge ha₁
        have h₂ := mul_nonneg hgap hw₀
        simp only [bad, hfalse, hzi, and_false, if_false, mul_zero, sub_zero]
        exact (by linarith [mul_nonneg hθ hw₀] : _ ≤ (zeros i : ℝ)).trans
          ((le_max_right (width i : ℝ) (zeros i : ℝ)).trans hzw)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hlocal i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hm : (∑ i, (width i : ℝ)) = (M : ℝ) := by exact_mod_cast hwidth
  have hn : (∑ i, (zeros i : ℝ)) = (n : ℝ) - M - lead := by
    have h : (lead : ℝ) + M + ∑ i, (zeros i : ℝ) = (n : ℝ) := by exact_mod_cast hsize
    linarith
  rw [hm, hn] at hsum
  have hpieces := piecewise_pairLcsLength_mean C hC gaps hdecomp
  have hMₙ : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  have hnM : 0 ≤ (M : ℝ) - n / 2 := by
    have hh : (n : ℝ) ≤ 2 * M := by exact_mod_cast hM
    linarith
  have hl₀ : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hbadloss : r * (∑ i, bad i) ≤ n / (l : ℝ) := calc
    _ ≤ r * (4 * M / (l : ℝ)) := mul_le_mul_of_nonneg_left hbad hr
    _ = (4 * r * M) / (l : ℝ) := by ring
    _ ≤ (n : ℝ) / l := by
      exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (by positivity) hr₁).trans hMₙ) hl₀.le
  have he : (lead : ℝ) + (1 + r - a) * M + a * ((n : ℝ) - M - lead) =
      (1+r)/2 * n + ((M : ℝ) - n/2)*(1+r-2*a) + (1-a)*lead := by ring
  dsimp [means] at hsum
  have hzbonus := mul_nonneg ha₁ (Nat.cast_nonneg lead)
  have hMbonus := mul_nonneg hnM hcoef
  have hθloss := mul_le_mul_of_nonneg_left hMₙ hθ
  change ((1+r)/2 - θ - 1 / (l : ℝ)) * n ≤ _
  linarith [he, show (1 / (l : ℝ)) * n = n / (l : ℝ) by ring]

/-- The final distinct-word inference for the two-ended theorem with the paper's error budget. -/
theorem pairDistinct_of_signatureClass_mean {n l : ℕ} {θ ε : ℝ}
    (C : Finset (List Bool)) (hC : C.Nonempty) (hlen : ∀ x ∈ C, x.length = n)
    (hn : 0 < n) (hl : 0 < l) (hsize : l ≤ C.card) (hε : ε ≤ 1/100)
    (hslack : θ + 2 / (l : ℝ) < ε)
    (hmean : ((1 + pairGain) / 2 - θ - 1 / (l : ℝ)) * n ≤
      pairMean C (fun x y => pairLcsLength x y)) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∃ w : List Bool,
      ((1 + pairGain) / 2 - ε) * n ≤ (w.length : ℝ) ∧ w.Sublist x ∧ w.Sublist y := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have ht : 0 ≤ ((1 + pairGain) / 2 - ε) * n :=
    mul_nonneg (by linarith [pairScalarBounds.2.2.1]) hn'.le
  apply exists_distinct_pair_of_large_mean C hC n hlen ht
  have hdiag : (n : ℝ) / C.card ≤ n / (l : ℝ) :=
    div_le_div_of_nonneg_left hn'.le hl' (by exact_mod_cast hsize)
  have hslack' : (θ + 2 / (l : ℝ)) * n < ε * n := mul_lt_mul_of_pos_right hslack hn'
  have he : (2 / (l : ℝ)) * n = 2 * (n / (l : ℝ)) := by ring
  have hhalf : (1 / (l : ℝ)) * n = n / (l : ℝ) := by ring
  rw [add_mul, he] at hslack'
  calc
    _ ≤ ((1 + pairGain) / 2 - ε) * n + n / (l : ℝ) := by gcongr
    _ < ((1 + pairGain) / 2 - θ - 1 / (l : ℝ)) * n := by
      simp only [sub_mul, hhalf]
      linarith
    _ ≤ _ := hmean

/-- The manuscript's stage choice `θ = ε/4` and `l ≥ 8/ε` gives the stated
separation between the all-pairs mean and the bound for pairs of distinct words. -/
theorem pairDistinct_of_paper_stage_mean {n l : ℕ} {ε : ℝ}
    (C : Finset (List Bool)) (hC : C.Nonempty) (hlen : ∀ x ∈ C, x.length = n)
    (hn : 0 < n) (hε : 0 < ε) (hε₁ : ε ≤ 1/100) (hstage : 8 / ε ≤ (l : ℝ))
    (hsize : l ≤ C.card)
    (hmean : ((1 + pairGain) / 2 - ε / 4 - 1 / (l : ℝ)) * n ≤
      pairMean C (fun x y => pairLcsLength x y)) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∃ w : List Bool,
      ((1 + pairGain) / 2 - ε) * n ≤ (w.length : ℝ) ∧ w.Sublist x ∧ w.Sublist y := by
  have hl' : 0 < (l : ℝ) := (div_pos (by norm_num) hε).trans_le hstage
  have hl : 0 < l := Nat.cast_pos.mp hl'
  have hbound : 2 / (l : ℝ) ≤ ε / 4 := (div_le_iff₀ hl').mpr (by
    have h := (div_le_iff₀ hε).mp hstage
    linarith [show ε / 4 * l = l * ε / 4 by ring])
  exact pairDistinct_of_signatureClass_mean C hC hlen hn hl hsize hε₁
    (show ε / 4 + 2 / (l : ℝ) < ε by linarith) hmean

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
