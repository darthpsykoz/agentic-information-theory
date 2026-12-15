import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.Bhattacharyya
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ListMiss
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalSampling

/-! The list decoder, word-wise likelihood bound, and the unconditional union estimate. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter (bhatt bhatt_nonneg)
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Word (m : ℕ) := Point m → ZMod 2
private abbrev Output (m k : ℕ) := Point m → Fin k

private noncomputable local instance codeFintype (m r : ℕ) :
    Fintype (reedMullerCode m r) := Fintype.ofFinite _

/-- The physical product-channel likelihood of each observation. -/
noncomputable def rmWordLikelihood {m k : ℕ} (W : DMC Bool (Fin k)) (c : Word m) (y : Output m k) : ℝ :=
  ∏ x, W.trans (decide (c x = 1)) (y x)

theorem rmWordLikelihood_nonneg {m k : ℕ} (W : DMC Bool (Fin k)) (c : Word m) (y : Output m k) :
    0 ≤ rmWordLikelihood W c y := prod_nonneg fun i _ => W.nonneg _ (y i)

theorem rmWordLikelihood_pair_error_le {m k : ℕ} (W : DMC Bool (Fin k)) (c c' : Word m) :
    (∑ y : Output m k, if rmWordLikelihood W c y ≤ rmWordLikelihood W c' y then
      rmWordLikelihood W c y else 0) ≤ bhatt W ^ hammingDist c c' := by
  classical
  let N := Fintype.card (Point m)
  let e : Point m ≃ Fin N := Fintype.equivFin _
  let E : Output m k ≃ (Fin N → Fin k) := e.arrowCongr (Equiv.refl _)
  let b (f : Word m) (j : Fin N) : Bool := decide (f (e.symm j) = 1)
  have hLik (f : Word m) (y : Output m k) :
      (W.power N).trans (b f) (E y) = rmWordLikelihood W f y := by
    change (∏ j : Fin N, W.trans (decide (f (e.symm j) = 1)) (y (e.symm j))) = _
    exact e.symm.prod_comp (fun x : Point m => W.trans (decide (f x = 1)) (y x))
  have hBit (x z : ZMod 2) : decide (x = 1) ≠ decide (z = 1) ↔ x ≠ z := by decide +revert
  have hDist : hammingDist (b c) (b c') = hammingDist c c' := by
    simp only [hammingDist, Finset.card_filter, b, hBit]
    exact e.symm.sum_comp (fun x : Point m => if c x ≠ c' x then (1:ℕ) else 0)
  have h := pairwise_likelihood_error_le W N (b c) (b c')
  rw [← E.sum_comp (fun y => if (W.power N).trans (b c) y ≤ (W.power N).trans (b c') y
        then (W.power N).trans (b c) y else 0), hDist] at h
  simpa only [hLik] using h

theorem hammingDist_eq_sub_weight {m : ℕ} (c c' : Word m) :
    hammingDist c c' = rmWordWeight (c'-c) := by
  have hBit (x z : ZMod 2) : x ≠ z ↔ z-x = 1 := by decide +revert
  simp [hammingDist, rmWordWeight, hBit]

private noncomputable def rmList {m r k : ℕ} (W : DMC Bool (Fin k)) (R : ℕ) (y : Output m k) :
    Finset (reedMullerCode m r) :=
  univ.filter fun c => hammingDist (extrinsicHardWord (r := r) W y) c.val ≤ R

/-- Deterministic maximum likelihood within the radius-`R` list.
An empty list is decoded to the zero codeword. -/
noncomputable def rmListDecoder {m r k : ℕ} (W : DMC Bool (Fin k)) (R : ℕ) (y : Output m k) :
    reedMullerCode m r := by
  classical
  let L := rmList (r := r) W R y
  exact if h : L.Nonempty then (L.exists_max_image (fun c => rmWordLikelihood W c.val y) h).choose else 0

private theorem rmListDecoder_spec {m r k : ℕ} (W : DMC Bool (Fin k)) (R : ℕ) (y : Output m k)
    {c : reedMullerCode m r} (hc : hammingDist (extrinsicHardWord (r := r) W y) c.val ≤ R) :
    hammingDist (extrinsicHardWord (r := r) W y) (rmListDecoder (r := r) W R y).val ≤ R ∧
      rmWordLikelihood W c.val y ≤ rmWordLikelihood W (rmListDecoder (r := r) W R y).val y := by
  classical
  let L := rmList (r := r) W R y
  have hL : c ∈ L := mem_filter.mpr ⟨mem_univ _, hc⟩
  have hNE : L.Nonempty := ⟨c, hL⟩
  have hOpt := (L.exists_max_image (fun d => rmWordLikelihood W d.val y) hNE).choose_spec
  unfold rmListDecoder
  dsimp only
  rw [dif_pos hNE]
  exact ⟨(mem_filter.mp hOpt.1).2, hOpt.2 c hL⟩

/-- Average block risk on the uniform codeword and its actual output law. -/
noncomputable def rmDecoderRisk {m r k : ℕ} (W : DMC Bool (Fin k)) (d : Output m k → reedMullerCode m r) : ℝ := by
  classical
  exact ∑ a : JointState m r k, if d a.2 ≠ a.1 then jointAtom W a else 0

/-- The unconditional union over nonzero competing difference words within
twice the list radius, added to the probability that the list misses the truth. -/
theorem rmListDecoder_error_le {m r k : ℕ} (W : DMC Bool (Fin k)) (R : ℕ) :
    rmDecoderRisk W (rmListDecoder (m := m) (r := r) W R) ≤
      (by classical exact ∑ a : JointState m r k,
        if R < hammingDist (extrinsicHardWord (r := r) W a.2) a.1.val then jointAtom W a else 0) +
      (by classical exact ∑ f : reedMullerCode m r,
        if f ≠ 0 ∧ rmWordWeight f.val ≤ R+R then bhatt W ^ rmWordWeight f.val else 0) := by
  classical
  let q : ℝ := 1/(Nat.card (reedMullerCode m r) : ℝ)
  let M (c : reedMullerCode m r) (y : Output m k) : ℝ :=
    if R < hammingDist (extrinsicHardWord (r := r) W y) c.val then jointAtom W (c,y) else 0
  let A (c f : reedMullerCode m r) (y : Output m k) : ℝ :=
    if f ≠ 0 ∧ rmWordWeight f.val ≤ R+R then
      if rmWordLikelihood W c.val y ≤ rmWordLikelihood W (c+f).val y then
        rmWordLikelihood W c.val y else 0
    else 0
  let B (f : reedMullerCode m r) : ℝ :=
    if f ≠ 0 ∧ rmWordWeight f.val ≤ R+R then bhatt W ^ rmWordWeight f.val else 0
  have hA (c f : reedMullerCode m r) (y : Output m k) : 0 ≤ A c f y := by
    dsimp [A]
    split_ifs <;> first | exact rmWordLikelihood_nonneg W _ _ | exact le_rfl
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hPoint (a : JointState m r k) :
      (if rmListDecoder (r := r) W R a.2 ≠ a.1 then jointAtom W a else 0) ≤
        M a.1 a.2 + q * ∑ f, A a.1 f a.2 := by
    obtain ⟨c,y⟩ := a
    by_cases hMiss : R < hammingDist (extrinsicHardWord (r := r) W y) c.val
    · simp only [M, hMiss, ↓reduceIte]
      exact (by split_ifs <;> first | exact le_rfl | exact jointAtom_nonneg W _ : _ ≤ jointAtom W (c,y)).trans
        (le_add_of_nonneg_right (mul_nonneg hq (sum_nonneg fun f _ => hA c f y)))
    have hc := le_of_not_gt hMiss
    have hOpt := rmListDecoder_spec W R y hc
    simp only [M, hMiss, ↓reduceIte, zero_add]
    split_ifs with hError
    · let c' := rmListDecoder (r := r) W R y
      let f := c'-c
      have hf : f ≠ 0 := sub_ne_zero.mpr hError
      have hsum : c+f = c' := by dsimp [f]; abel
      have hw : rmWordWeight f.val ≤ R+R := by
        change rmWordWeight (c'.val-c.val) ≤ R+R
        rw [← hammingDist_eq_sub_weight c.val c'.val]
        exact (hammingDist_triangle_left c.val c'.val (extrinsicHardWord (r := r) W y)).trans
          (add_le_add hc hOpt.1)
      have hVal : A c f y = rmWordLikelihood W c.val y := by
        unfold A
        rw [ite_eq_left (And.intro hf hw), hsum, ite_eq_left hOpt.2]
      change q * rmWordLikelihood W c.val y ≤ q * ∑ f, A c f y
      rw [← hVal]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun g _ => hA c g y) (mem_univ f)) hq
    · exact mul_nonneg hq (sum_nonneg fun f _ => hA c f y)
  have hPair (c f : reedMullerCode m r) : ∑ y, A c f y ≤ B f := by
    dsimp [A, B]
    split_ifs with hf
    · have h := rmWordLikelihood_pair_error_le W c.val (c+f).val
      rw [hammingDist_eq_sub_weight, show (c+f).val-c.val = f.val by
        change ((c:Word m) + (f:Word m)) - (c:Word m) = (f:Word m); abel] at h
      exact h
    · simp
  change rmDecoderRisk W (rmListDecoder (m := m) (r := r) W R) ≤ (∑ a : JointState m r k, M a.1 a.2) + ∑ f, B f
  unfold rmDecoderRisk
  apply (sum_le_sum (fun a _ => hPoint a)).trans
  rw [sum_add_distrib]
  apply add_le_add (le_refl _)
  rw [← mul_sum, Fintype.sum_prod_type]
  calc
    _ = q * ∑ c : reedMullerCode m r, ∑ f : reedMullerCode m r, ∑ y, A c f y := by
      congr 1
      exact sum_congr rfl fun c _ => sum_comm
    _ ≤ q * ∑ _c : reedMullerCode m r, ∑ f : reedMullerCode m r, B f :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => sum_le_sum fun f _ => hPair c f) hq
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hCard : (Nat.card (reedMullerCode m r) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := reedMullerCode m r)).ne'
      dsimp [q]
      field_simp

run_cmd do
  for result in #[``rmWordLikelihood_pair_error_le, ``hammingDist_eq_sub_weight,
      ``rmListDecoder_error_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
