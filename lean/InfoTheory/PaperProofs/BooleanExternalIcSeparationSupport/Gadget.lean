import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The actual inner-product-plus-mask gadget and its likelihood. -/

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

noncomputable section

abbrev Word (ι : Type*) := ι → ZMod 2
abbrev GadgetInput (ι : Type*) := Word ι × ZMod 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have h : b.val = 0 ∨ b.val = 1 := by have := b.val_lt; omega
  exact h.imp (fun h => (ZMod.val_eq_zero b).mp h)
    (fun h => (ZMod.val_injective 2) (h.trans (by decide)))

def bitSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem bitSign_zero : bitSign 0 = 1 := by simp [bitSign]
theorem bitSign_one : bitSign 1 = -1 := by norm_num [bitSign]

theorem bitSign_add (b c : ZMod 2) : bitSign (b+c) = bitSign b * bitSign c := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bit_cases b with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;>
    simp [bitSign, h]

theorem sum_binary_field (f : ZMod 2 → ℝ) : (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext b
    rcases bit_cases b with rfl | rfl <;> simp
  rw [hu, Finset.sum_insert (by decide)]
  simp

private theorem bitSign_sum_two : (∑ b : ZMod 2, bitSign b) = 0 := by
  rw [sum_binary_field]
  norm_num [bitSign]

def gadgetBit (s t : GadgetInput ι) : ZMod 2 :=
  (∑ i, s.1 i * t.1 i) + s.2 + t.2

def gadgetKernel (s t : GadgetInput ι) : ℝ :=
  bitSign (gadgetBit s t)

theorem gadgetInput_card : Fintype.card (GadgetInput ι) = 2^(Fintype.card ι+1) := by
  simp [GadgetInput, Word, Fintype.card_fun, pow_succ]

theorem gadgetKernel_symm (s t : GadgetInput ι) : gadgetKernel s t = gadgetKernel t s := by
  have h : (∑ i, s.1 i * t.1 i) = ∑ i, t.1 i * s.1 i :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  unfold gadgetKernel gadgetBit
  rw [h, add_right_comm]

theorem gadgetKernel_rows (s : GadgetInput ι) : (∑ t : GadgetInput ι, gadgetKernel s t) = 0 := by
  rw [Fintype.sum_prod_type]
  have h (v : Word ι) : (∑ b : ZMod 2, gadgetKernel s (v, b)) = 0 := by
    unfold gadgetKernel gadgetBit
    simp only [bitSign_add, ← Finset.mul_sum, bitSign_sum_two, mul_zero]
  simp [h]

theorem gadgetKernel_columns (t : GadgetInput ι) : (∑ s : GadgetInput ι, gadgetKernel s t) = 0 := by
  simp_rw [gadgetKernel_symm _ t]
  exact gadgetKernel_rows t

theorem gadget_likelihood_single (s t : GadgetInput ι) (z : ZMod 2) :
    1 + bitSign z * gadgetKernel s t = if gadgetBit s t = z then (2 : ℝ) else 0 := by
  unfold gadgetKernel
  rcases bit_cases z with rfl | rfl <;> rcases bit_cases (gadgetBit s t) with hg | hg <;>
    norm_num [hg, bitSign]

/-- Exactly half of the entries in each row produce each bit. -/
theorem gadget_fiber_half (s : GadgetInput ι) (z : ZMod 2) :
    (∑ t : GadgetInput ι, (if gadgetBit s t = z then (1 : ℝ) else 0)) =
      (Fintype.card (GadgetInput ι) : ℝ)/2 := by
  have h : (∑ t : GadgetInput ι, (1 + bitSign z * gadgetKernel s t)) =
      ∑ t : GadgetInput ι, if gadgetBit s t = z then (2 : ℝ) else 0 :=
    Finset.sum_congr rfl (fun t _ => gadget_likelihood_single s t z)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, gadgetKernel_rows, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hpoint (t : GadgetInput ι) : (if gadgetBit s t = z then (2 : ℝ) else 0) =
      2 * (if gadgetBit s t = z then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  simp_rw [hpoint, ← Finset.mul_sum] at h
  linarith

/-- Density of the planted coordinate law relative to independent uniform
tables. This expands exactly over subsets of the set of valid coordinates. -/
def plantedLikelihood {n : Type*} (V : Finset n) (U W : n → GadgetInput ι) (z : ZMod 2) : ℝ :=
  ∏ i ∈ V, (1 + bitSign z * gadgetKernel (U i) (W i))

theorem plantedLikelihood_factor {n : Type*} (V : Finset n)
    (U W : n → GadgetInput ι) (z : ZMod 2) :
    plantedLikelihood V U W z = ∏ i ∈ V, (if gadgetBit (U i) (W i) = z then (2 : ℝ) else 0) := by
  simp only [plantedLikelihood, gadget_likelihood_single]

theorem plantedLikelihood_expand {n : Type*} [DecidableEq n] (V : Finset n)
    (U W : n → GadgetInput ι) (z : ZMod 2) :
    plantedLikelihood V U W z =
      ∑ S ∈ V.powerset, (bitSign z)^S.card * ∏ i ∈ S, gadgetKernel (U i) (W i) := by
  unfold plantedLikelihood
  simp_rw [add_comm (1 : ℝ)]
  rw [Finset.prod_add]
  simp [Finset.prod_mul_distrib]

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
