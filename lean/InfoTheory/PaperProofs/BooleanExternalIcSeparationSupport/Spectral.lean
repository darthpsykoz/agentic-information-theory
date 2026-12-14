import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Gadget
import Mathlib.Data.Matrix.Mul

/-! Parseval and exact contraction for the masked Walsh gadget. -/

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def walsh (u v : Word ι) : ℝ := bitSign (dotProduct u v)

theorem walsh_comm (u v : Word ι) : walsh u v = walsh v u := by rw [walsh, walsh, dotProduct_comm]

private theorem walsh_add_right (u v w : Word ι) : walsh u (v+w) = walsh u v * walsh u w := by
  rw [walsh, dotProduct_add, bitSign_add]
  rfl

private theorem walsh_add_left (u v w : Word ι) : walsh (u+v) w = walsh u w * walsh v w := by
  rw [walsh_comm (u+v) w, walsh_add_right, walsh_comm w u, walsh_comm w v]

private theorem walsh_sum (w : Word ι) :
    (∑ v, walsh v w) = if w = 0 then (Fintype.card (Word ι) : ℝ) else 0 := by
  classical
  by_cases hw : w = 0
  · simp [hw, walsh, bitSign, dotProduct]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    let v : Word ι := Pi.single i 1
    have hd : dotProduct v w = w i := by
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hj
        simp [v, Pi.single_eq_of_ne hj]
      · simp
    have hv : walsh v w = -1 := by simp [walsh, hd, bitSign, hi]
    let e : Word ι ≃ Word ι := Equiv.addLeft v
    have ht (a : Word ι) : walsh (e a) w = -walsh a w := by
      change walsh (v+a) w = _
      rw [walsh_add_left, hv, neg_one_mul]
    have heq := e.sum_comp (fun a => walsh a w)
    simp_rw [ht, Finset.sum_neg_distrib] at heq
    rw [ite_eq_right hw]
    linarith

private theorem add_eq_zero_binary (u v : Word ι) : u+v = 0 ↔ u = v := by
  have hneg : -v = v := by
    funext i
    change -v i = v i
    have h (b : ZMod 2) : -b = b := by rcases bit_cases b with rfl | rfl <;> decide
    exact h _
  rw [add_eq_zero_iff_eq_neg, hneg]

theorem walsh_orthogonal (u v : Word ι) :
    (∑ a, walsh a u * walsh a v) = if u = v then (Fintype.card (Word ι) : ℝ) else 0 := by
  classical
  simp_rw [← walsh_add_right]
  rw [walsh_sum]
  simp only [add_eq_zero_binary]

theorem walsh_sq_sum (h : Word ι → ℝ) :
    (∑ a, (∑ x, walsh a x * h x)^2) =
      (Fintype.card (Word ι) : ℝ) * ∑ x, (h x)^2 := by
  classical
  let N : ℝ := Fintype.card (Word ι)
  calc
    _ = ∑ a, ∑ x, ∑ y, (h x * h y) * (walsh a x * walsh a y) := by
      simp_rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x, ∑ y, (h x * h y) * (∑ a, walsh a x * walsh a y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ x, ∑ y, if x = y then (h x)^2 * N else 0 := by
      simp only [walsh_orthogonal]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hxy : x = y <;> simp [hxy, pow_two, N]
    _ = _ := by simp [Finset.mul_sum, mul_comm, N]

def gadgetAverage (h : GadgetInput ι → ℝ) (s : GadgetInput ι) : ℝ :=
  (∑ t, gadgetKernel s t * h t) / (Fintype.card (GadgetInput ι) : ℝ)

private def maskDifference (h : GadgetInput ι → ℝ) (v : Word ι) : ℝ :=
  h (v, 0) - h (v, 1)

theorem gadgetAverage_factor (h : GadgetInput ι → ℝ) (s : GadgetInput ι) :
    gadgetAverage h s = bitSign s.2 * (∑ v, walsh s.1 v * maskDifference h v) /
      (2 * (Fintype.card (Word ι) : ℝ)) := by
  have he (v : Word ι) (b : ZMod 2) :
      gadgetKernel s (v,b) = walsh s.1 v * bitSign s.2 * bitSign b := by
    unfold gadgetKernel gadgetBit walsh dotProduct
    simp only [bitSign_add]
  unfold gadgetAverage
  rw [Fintype.sum_prod_type]
  simp_rw [sum_binary_field, he]
  have hsum (v : Word ι) :
      walsh s.1 v * bitSign s.2 * bitSign 0 * h (v, 0) +
        walsh s.1 v * bitSign s.2 * bitSign 1 * h (v, 1) =
          bitSign s.2 * (walsh s.1 v * maskDifference h v) := by
    simp only [maskDifference, bitSign_zero, bitSign_one]
    ring
  simp_rw [hsum, ← Finset.mul_sum]
  simp [Fintype.card_prod, mul_comm]

theorem gadgetAverage_sq_sum (h : GadgetInput ι → ℝ) :
    (∑ s, (gadgetAverage h s)^2) =
      (∑ v, (maskDifference h v)^2) / (2 * (Fintype.card (Word ι) : ℝ)) := by
  let N : ℝ := Fintype.card (Word ι)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  simp only [gadgetAverage_factor, Fintype.sum_prod_type, sum_binary_field, bitSign_zero, bitSign_one,
    one_mul, neg_one_mul, neg_div, neg_sq, div_pow]
  change (∑ a, ((∑ v, walsh a v * maskDifference h v)^2 / (2*N)^2 +
      (∑ v, walsh a v * maskDifference h v)^2 / (2*N)^2)) = _
  rw [Finset.sum_add_distrib, ← Finset.sum_div, walsh_sq_sum]
  change N * (∑ v, (maskDifference h v)^2) / (2*N)^2 + _ =
    (∑ v, (maskDifference h v)^2) / (2*N)
  field_simp <;> ring

theorem gadgetAverage_contraction (h : GadgetInput ι → ℝ) :
    (∑ s, (gadgetAverage h s)^2) ≤
      (∑ s, (h s)^2) / (Fintype.card (Word ι) : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card (Word ι) := by exact_mod_cast Fintype.card_pos
  rw [gadgetAverage_sq_sum, Fintype.sum_prod_type]
  simp_rw [sum_binary_field]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb (v : Word ι) :
      (maskDifference h v)^2 ≤ 2*((h (v,0))^2 + (h (v,1))^2) := by
    unfold maskDifference
    nlinarith [sq_nonneg (h (v,0)+h (v,1))]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hb v)
  rw [← Finset.mul_sum] at ht
  nlinarith [mul_le_mul_of_nonneg_right ht hN.le]

/-- The contraction is attained by a nonzero mask-dependent function. -/
theorem gadgetAverage_contraction_attained :
    ∃ h : GadgetInput ι → ℝ, 0 < (∑ s, (h s)^2) ∧
      (∑ s, (gadgetAverage h s)^2) = (∑ s, (h s)^2) / (Fintype.card (Word ι) : ℝ) := by
  let h : GadgetInput ι → ℝ := fun s => bitSign s.2
  let N : ℝ := Fintype.card (Word ι)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : (∑ s, (h s)^2) = 2*N := by
    rw [Fintype.sum_prod_type]
    simp [h, bitSign, N, mul_comm]
  have hd (v : Word ι) : maskDifference h v = 2 := by
    norm_num [maskDifference, h, bitSign]
  refine ⟨h, ?_, ?_⟩
  · rw [hnorm]
    positivity
  · rw [gadgetAverage_sq_sum, hnorm]
    simp only [hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * 2^2 / (2*N) = (2*N)/N
    field_simp

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
