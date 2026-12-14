import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Gadget

/-! Finite probability laws for the planted Boolean lift. -/

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Cell (ι : Type*) := GadgetInput ι × GadgetInput ι

/-- The conditional uniform law on one gadget fiber. -/
def gadgetFiber (z : ZMod 2) : ProbDist (Cell ι) where
  pmf st := (1 + bitSign z * gadgetKernel st.1 st.2) / (Fintype.card (Cell ι) : ℝ)
  nonneg st := by
    rw [gadget_likelihood_single]
    split_ifs <;> positivity
  sum_one := by
    have hcard : (Fintype.card (Cell ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← Finset.sum_div]
    have hsum : (∑ st : Cell ι, (1 + bitSign z * gadgetKernel st.1 st.2)) =
        (Fintype.card (Cell ι) : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp [gadgetKernel_rows]
    rw [hsum, div_self hcard]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The independent cell laws before the row and column tables are separated. -/
def cellLaw (V : Finset n) (z : ZMod 2) (i : n) : ProbDist (Cell ι) :=
  if i ∈ V then gadgetFiber z else ProbDist.uniform

/-- The actual conditional product law given the planted bit. -/
def plantedTable (V : Finset n) (z : ZMod 2) : ProbDist (n → Cell ι) where
  pmf w := ∏ i, (cellLaw (ι := ι) V z i).pmf (w i)
  nonneg w := Finset.prod_nonneg fun i _ => (cellLaw V z i).nonneg _
  sum_one := by
    rw [← Fintype.prod_sum]
    simp only [ProbDist.sum_one, Finset.prod_const_one]

theorem plantedTable_pmf_eq_null_mul (V : Finset n) (z : ZMod 2) (w : n → Cell ι) :
    (plantedTable V z).pmf w =
      (∏ _i : n, (1 : ℝ)/(Fintype.card (Cell ι) : ℝ)) *
        plantedLikelihood V (fun i => (w i).1) (fun i => (w i).2) z := by
  have hf (i : n) : (cellLaw V z i).pmf (w i) =
      (1 / (Fintype.card (Cell ι) : ℝ)) *
        (if i ∈ V then 1 + bitSign z * gadgetKernel (w i).1 (w i).2 else 1) := by
    by_cases hi : i ∈ V
    · simp only [cellLaw, ite_eq_left hi, gadgetFiber]
      ring
    · simp [cellLaw, hi, ProbDist.uniform]
  simp only [plantedTable, hf, Finset.prod_mul_distrib, plantedLikelihood]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp

theorem plantedTable_fixes_valid_bit (V : Finset n) (z : ZMod 2) (w : n → Cell ι)
    (hw : 0 < (plantedTable V z).pmf w) {i : n} (hi : i ∈ V) :
    gadgetBit (w i).1 (w i).2 = z := by
  by_contra h
  have hz : (cellLaw V z i).pmf (w i) = 0 := by
    simp [cellLaw, hi, gadgetFiber, gadget_likelihood_single, h]
  have hzero : (plantedTable V z).pmf w = 0 := by
    unfold plantedTable
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  exact hw.ne' hzero

/-- The total Boolean output uses the least valid search index. -/
def liftedBit [LinearOrder n] (V : Finset n) (hV : V.Nonempty) (w : n → Cell ι) : ZMod 2 :=
  gadgetBit (w (V.min' hV)).1 (w (V.min' hV)).2

theorem liftedBit_eq_planted [LinearOrder n] (V : Finset n) (hV : V.Nonempty)
    (z : ZMod 2) (w : n → Cell ι) (hw : 0 < (plantedTable V z).pmf w) :
    liftedBit V hV w = z :=
  plantedTable_fixes_valid_bit V z w hw (V.min'_mem hV)

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
