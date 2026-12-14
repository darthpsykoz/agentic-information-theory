import InfoTheory.Known.Certificates.OrbitalCodesCapacity
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Tensor

/-! Maximum-likelihood success and finite code comparisons. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open InfoTheory.Problems.OrbitalCodesCapacity
open InfoTheory.Known.Certificates.OrbitalCodesCapacity
open ZeroUndetectedErrorThetaConverse (channelProduct)
open scoped BigOperators

variable {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']

/-- Largest output likelihood over the codebook, with zero for an empty code. -/
noncomputable def maxLikelihood (W : DMC X Y) (C : Finset X) (y : Y) : ℝ :=
  if h : C.Nonempty then C.sup' h (fun x => W.trans x y) else 0

theorem likelihood_le_maxLikelihood (W : DMC X Y) {C : Finset X} {x : X}
    (hx : x ∈ C) (y : Y) : W.trans x y ≤ maxLikelihood W C y := by
  rw [maxLikelihood, dif_pos ⟨x,hx⟩]
  exact Finset.le_sup' (fun a => W.trans a y) hx

theorem exists_maxLikelihood (W : DMC X Y) {C : Finset X} (hc : C.Nonempty) (y : Y) :
    ∃ x ∈ C, maxLikelihood W C y = W.trans x y := by
  rw [maxLikelihood, dif_pos hc]
  exact Finset.exists_mem_eq_sup' _ _

theorem maxLikelihood_nonneg (W : DMC X Y) (C : Finset X) (y : Y) :
    0 ≤ maxLikelihood W C y := by
  by_cases h : C.Nonempty
  · obtain ⟨x, _, he⟩ := exists_maxLikelihood W h y
    rw [he]
    exact W.nonneg _ _
  · simp [maxLikelihood, h]

theorem maxLikelihood_mono (W : DMC X Y) {C D : Finset X} (h : C ⊆ D) (y : Y) :
    maxLikelihood W C y ≤ maxLikelihood W D y := by
  by_cases hc : C.Nonempty
  · obtain ⟨x, hx, he⟩ := exists_maxLikelihood W hc y
    rw [he]
    exact likelihood_le_maxLikelihood W (h hx) y
  · rw [maxLikelihood, dif_neg hc]
    exact maxLikelihood_nonneg W D y

/-- Optimal uniform-message success in its maximum-likelihood form. -/
noncomputable def channelSuccess (W : DMC X Y) (C : Finset X) : ℝ :=
  (∑ y, maxLikelihood W C y) / C.card

theorem channelSuccess_nonneg (W : DMC X Y) (C : Finset X) :
    0 ≤ channelSuccess W C :=
  div_nonneg (Finset.sum_nonneg fun y _ => maxLikelihood_nonneg W C y) (Nat.cast_nonneg _)

theorem card_mul_channelSuccess (W : DMC X Y) (C : Finset X) :
    (C.card : ℝ) * channelSuccess W C = ∑ y, maxLikelihood W C y := by
  by_cases hc : C.Nonempty
  · have hn : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.card_ne_zero
    exact mul_div_cancel₀ _ hn
  · simp [channelSuccess, maxLikelihood, hc]

/-- Multiplying the optimal success by the code size is monotone under
code enlargement. -/
theorem channelSuccess_enlargement (W : DMC X Y) {C D : Finset X} (h : C ⊆ D) :
    (C.card : ℝ) * channelSuccess W C ≤ (D.card : ℝ) * channelSuccess W D := by
  simp_rw [card_mul_channelSuccess]
  exact Finset.sum_le_sum (fun y _ => maxLikelihood_mono W h y)

private theorem maxLikelihood_product [DecidableEq X] [DecidableEq X']
    (W : DMC X Y) (W' : DMC X' Y') (C : Finset X) (C' : Finset X')
    (hc : C.Nonempty) (hc' : C'.Nonempty) (y : Y) (y' : Y') :
    maxLikelihood (channelProduct W W') (C ×ˢ C') (y,y') =
      maxLikelihood W C y * maxLikelihood W' C' y' := by
  obtain ⟨x,hx,he⟩ := exists_maxLikelihood W hc y
  obtain ⟨x',hx',he'⟩ := exists_maxLikelihood W' hc' y'
  obtain ⟨⟨z,z'⟩,hz,hzmax⟩ :=
    exists_maxLikelihood (channelProduct W W') (hc.product hc') (y,y')
  refine le_antisymm ?_ ?_
  · rw [hzmax]
    obtain ⟨hz,hz'⟩ := Finset.mem_product.mp hz
    exact mul_le_mul (likelihood_le_maxLikelihood W hz y) (likelihood_le_maxLikelihood W' hz' y')
      (W'.nonneg _ _) (maxLikelihood_nonneg W C y)
  · rw [he,he']
    have hxprod : (x,x') ∈ C ×ˢ C' := Finset.mem_product.mpr ⟨hx,hx'⟩
    exact likelihood_le_maxLikelihood (channelProduct W W') hxprod _

/-- Optimal success factors exactly over Cartesian products of nonempty codes
on independent channels. -/
theorem channelSuccess_product [DecidableEq X] [DecidableEq X']
    (W : DMC X Y) (W' : DMC X' Y') (C : Finset X) (C' : Finset X')
    (hc : C.Nonempty) (hc' : C'.Nonempty) :
    channelSuccess (channelProduct W W') (C ×ˢ C') =
      channelSuccess W C * channelSuccess W' C' := by
  unfold channelSuccess
  rw [Finset.card_product, Fintype.sum_prod_type, Nat.cast_mul]
  simp_rw [maxLikelihood_product W W' C C' hc hc', ← Finset.mul_sum]
  rw [← Finset.sum_mul, div_mul_div_comm]

/-- Finite genie bound for a union of codebooks. For disjoint codebooks the
weights are the uniform-message probabilities of the component indices. -/
theorem channelSuccess_biUnion [DecidableEq X] {ι : Type*} (W : DMC X Y)
    (I : Finset ι) (C : ι → Finset X) :
    ((I.biUnion C).card : ℝ) * channelSuccess W (I.biUnion C) ≤
      ∑ i ∈ I, (C i).card * channelSuccess W (C i) := by
  simp_rw [card_mul_channelSuccess]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : (I.biUnion C).Nonempty
  · obtain ⟨x,hx,he⟩ := exists_maxLikelihood W h y
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
    rw [he]
    exact (likelihood_le_maxLikelihood W hxi y).trans
      (Finset.single_le_sum (fun j _ => maxLikelihood_nonneg W (C j) y) hi)
  · rw [maxLikelihood, dif_neg h]
    exact Finset.sum_nonneg fun i _ => maxLikelihood_nonneg W (C i) y

variable {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

private theorem codeAvgError_add_success (C : Finset (Fin n → Bool)) (hc : C.Nonempty)
    (D : (Fin n → Bool) → Fin n → Bool) :
    codeAvgError p hp0 hp1 C D +
      (∑ y : Fin n → Bool, if D y ∈ C then ((bsc p hp0 hp1).power n).trans (D y) y else 0) /
        C.card = 1 := by
  classical
  let W := (bsc p hp0 hp1).power n
  have hn : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.card_ne_zero
  have hs (y : Fin n → Bool) :
      (∑ c ∈ C, if D y = c then W.trans c y else 0) =
      if D y ∈ C then W.trans (D y) y else 0 := by
    rw [Finset.sum_ite_eq]
  change (1/(C.card : ℝ)) * (∑ c ∈ C, ∑ y, if D y ≠ c then W.trans c y else 0) +
    (∑ y : Fin n → Bool, if D y ∈ C then W.trans (D y) y else 0) / C.card = 1
  simp_rw [← hs]
  rw [Finset.sum_comm (f := fun c y => if D y ≠ c then W.trans c y else 0),
    one_div_mul_eq_div, ← add_div, ← Finset.sum_add_distrib]
  have ht (y : Fin n → Bool) : (∑ c ∈ C, if D y ≠ c then W.trans c y else 0) +
      (∑ c ∈ C, if D y = c then W.trans c y else 0) = ∑ c ∈ C, W.trans c y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases he : D y = c <;> simp [he]
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp [W.sum_one, nsmul_eq_mul, hn]

/-- The maximum-likelihood formula is exactly the success probability associated
with the frozen minimum-error decoder definition. -/
theorem channelSuccess_eq_one_sub_codeMinError (C : Finset (Fin n → Bool)) (hc : C.Nonempty) :
    channelSuccess ((bsc p hp0 hp1).power n) C = 1 - codeMinError p hp0 hp1 C := by
  classical
  let W := (bsc p hp0 hp1).power n
  obtain ⟨D,hD⟩ := exists_decoder_eq_codeMinError p hp0 hp1 C
  have hupper (dec : (Fin n → Bool) → (Fin n → Bool)) :
      (∑ y : Fin n → Bool, if dec y ∈ C then W.trans (dec y) y else 0) / C.card ≤
      channelSuccess W C := by
    unfold channelSuccess
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro y _
    by_cases h : dec y ∈ C
    · rw [if_pos h]
      exact likelihood_le_maxLikelihood W h y
    · rw [if_neg h]
      exact maxLikelihood_nonneg W C y
  have hE := codeAvgError_add_success p hp0 hp1 C hc D
  have hDE := hupper D
  have hl : 1 - codeMinError p hp0 hp1 C ≤ channelSuccess W C := by
    linarith [hD]
  choose D' hDmem hDval using fun y => exists_maxLikelihood W hc y
  have hE' := codeAvgError_add_success p hp0 hp1 C hc D'
  have hE'' := codeMinError_le p hp0 hp1 C D'
  have hpoint (y : Fin n → Bool) :
      (if D' y ∈ C then ((bsc p hp0 hp1).power n).trans (D' y) y else 0) =
        maxLikelihood W C y := by rw [if_pos (hDmem y), hDval y]
  simp_rw [hpoint] at hE'
  change codeAvgError p hp0 hp1 C D' + channelSuccess W C = 1 at hE'
  exact le_antisymm (by linarith) hl

/-- Form of code enlargement for the frozen BSC model. -/
theorem codeSuccess_enlargement {C D : Finset (Fin n → Bool)} (hc : C.Nonempty)
    (hd : D.Nonempty) (h : C ⊆ D) :
    (C.card : ℝ) * (1 - codeMinError p hp0 hp1 C) ≤
      (D.card : ℝ) * (1 - codeMinError p hp0 hp1 D) := by
  rw [← channelSuccess_eq_one_sub_codeMinError p hp0 hp1 C hc,
    ← channelSuccess_eq_one_sub_codeMinError p hp0 hp1 D hd]
  exact channelSuccess_enlargement _ h

theorem channelSuccess_relabel (W : DMC X Y) (W' : DMC X' Y') (C : Finset X)
    (hc : C.Nonempty) (eX : X ≃ X') (eY : Y ≃ Y')
    (h : ∀ x y, W'.trans (eX x) (eY y) = W.trans x y) :
    channelSuccess W' (C.map eX.toEmbedding) = channelSuccess W C := by
  classical
  have hmax (y : Y) : maxLikelihood W' (C.map eX.toEmbedding) (eY y) = maxLikelihood W C y := by
    obtain ⟨x,hx,hex⟩ := exists_maxLikelihood W hc y
    have hc' : (C.map eX.toEmbedding).Nonempty := hc.map
    obtain ⟨z,hz,hez⟩ := exists_maxLikelihood W' hc' (eY y)
    obtain ⟨z',hz',rfl⟩ := Finset.mem_map.mp hz
    refine le_antisymm ?_ ?_
    · rw [hez]
      change W'.trans (eX z') (eY y) ≤ _
      rw [h]
      exact likelihood_le_maxLikelihood W hz' y
    · rw [hex, ← h x y]
      have hxm : eX x ∈ C.map eX.toEmbedding := Finset.mem_map.mpr ⟨x,hx,rfl⟩
      exact likelihood_le_maxLikelihood W' hxm (eY y)
  unfold channelSuccess
  rw [Finset.card_map]
  congr 1
  rw [← Equiv.sum_comp eY]
  exact Finset.sum_congr rfl fun y _ => hmax y

/-- Concatenation of two binary words, via the canonical ordered split into
their first and second blocks. -/
def appendWords (a b : ℕ) : ((Fin a → Bool) × (Fin b → Bool)) ≃ (Fin (a+b) → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

private theorem power_appendWords (W : DMC Bool Bool) {a b : ℕ}
    (x y : (Fin a → Bool) × (Fin b → Bool)) :
    (W.power (a+b)).trans (appendWords a b x) (appendWords a b y) =
      (channelProduct (W.power a) (W.power b)).trans x y := by
  calc
    _ = ∏ i : Fin (a+b), W.trans (appendWords a b x i) (appendWords a b y i) := rfl
    _ = ∏ i : Fin a ⊕ Fin b, W.trans
        (appendWords a b x (finSumFinEquiv i)) (appendWords a b y (finSumFinEquiv i)) :=
      (Equiv.prod_comp finSumFinEquiv _).symm
    _ = _ := by
      rw [Fintype.prod_sum_type]
      rcases x with ⟨x,x'⟩
      rcases y with ⟨y,y'⟩
      simp [appendWords, channelProduct, DMC.power, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
        Equiv.sumArrowEquivProdArrow_symm_apply_inr]

/-- Exact Cartesian factorization in the frozen binary symmetric-channel
model, with the product codebook concatenated on disjoint coordinates. -/
theorem codeSuccess_cartesian (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : ℕ}
    (C : Finset (Fin a → Bool)) (D : Finset (Fin b → Bool))
    (hc : C.Nonempty) (hd : D.Nonempty) :
    1 - codeMinError p hp0 hp1 ((C ×ˢ D).map (appendWords a b).toEmbedding) =
      (1 - codeMinError p hp0 hp1 C) * (1 - codeMinError p hp0 hp1 D) := by
  let W := bsc p hp0 hp1
  have hC : ((C ×ˢ D).map (appendWords a b).toEmbedding).Nonempty := (hc.product hd).map
  rw [← channelSuccess_eq_one_sub_codeMinError p hp0 hp1 _ hC,
    ← channelSuccess_eq_one_sub_codeMinError p hp0 hp1 C hc,
    ← channelSuccess_eq_one_sub_codeMinError p hp0 hp1 D hd]
  change channelSuccess (W.power (a+b)) ((C ×ˢ D).map (appendWords a b).toEmbedding) = _
  rw [channelSuccess_relabel (channelProduct (W.power a) (W.power b))
    (W.power (a+b)) (C ×ˢ D) (hc.product hd) (appendWords a b) (appendWords a b)
    (power_appendWords W), channelSuccess_product _ _ _ _ hc hd]

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
