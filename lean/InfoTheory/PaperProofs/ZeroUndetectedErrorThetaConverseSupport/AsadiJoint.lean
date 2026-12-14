import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Refinement
import Mathlib.Analysis.Convex.StdSimplex

/-! The published maximal-joint condition for the erasures-only mismatch metric. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Asadi Kangarshahi–Guillén i Fàbregas, IEEE TIT 67(4) (2021), Example 3,
equation (32). The score is zero at possible outputs and minus one otherwise. -/
noncomputable def erasureMetric (W : DMC X Y) (x : X) (y : Y) : ℤ :=
  if 0 < W.trans x y then 0 else -1

/-- Definition 1 and equations (15)–(16) of the same source, using (32). -/
def maximalErasuresEntry (W : DMC X Y) (x : X) (y z : Y) : Prop :=
  ∀ u, erasureMetric W u z - erasureMetric W u y ≤ erasureMetric W x z - erasureMetric W x y

/-- Actual conditional joint tables `P(Y, Z | X)` with first output marginal `W`. -/
def maximalJointTables (W : DMC X Y) : Set (X → Y → Y → ℝ) :=
  {K | (∀ x y z, 0 ≤ K x y z) ∧ (∀ x y, (∑ z, K x y z) = W.trans x y) ∧
       (∀ x y z, ¬ maximalErasuresEntry W x y z → K x y z = 0)}

/-- Keep the original output in both coordinates. -/
noncomputable def diagonalJointTable (W : DMC X Y) : maximalJointTables W :=
  ⟨fun x y z => if z = y then W.trans x y else 0, by
    refine ⟨fun x y z => ?_, fun x y => ?_, fun x y z hn => ?_⟩
    · change 0 ≤ if z = y then W.trans x y else 0
      split_ifs <;> first | exact W.nonneg _ _ | exact le_rfl
    · simp
    · have hne : z ≠ y := by
        rintro rfl
        exact hn (by simp [maximalErasuresEntry])
      simp [hne]⟩

noncomputable def auxiliaryMarginal (K : X → Y → Y → ℝ) (x : X) (z : Y) : ℝ :=
  ∑ y, K x y z

theorem auxiliaryMarginal_nonnegative {W : DMC X Y} {K : X → Y → Y → ℝ}
    (h : K ∈ maximalJointTables W) (x : X) (z : Y) : 0 ≤ auxiliaryMarginal K x z :=
  Finset.sum_nonneg fun y _ => h.1 x y z

theorem auxiliaryMarginal_sum_one {W : DMC X Y} {K : X → Y → Y → ℝ}
    (h : K ∈ maximalJointTables W) (x : X) : (∑ z, auxiliaryMarginal K x z) = 1 := by
  unfold auxiliaryMarginal
  rw [Finset.sum_comm]
  simp [h.2.1, W.sum_one]

noncomputable def asadiAuxiliaryChannel {W : DMC X Y} (K : maximalJointTables W) : DMC X Y where
  trans := auxiliaryMarginal K.1
  nonneg := auxiliaryMarginal_nonnegative K.2
  sum_one := auxiliaryMarginal_sum_one K.2

private theorem original_positive_of_joint {W : DMC X Y} (K : maximalJointTables W)
    {x : X} {y z : Y} (h : 0 < K.1 x y z) : 0 < W.trans x y := by
  rw [← K.2.2.1 x y]
  exact h.trans_le (Finset.single_le_sum (fun a _ => K.2.1 x y a) (Finset.mem_univ z))

private theorem allowed_of_joint {W : DMC X Y} (K : maximalJointTables W) {x : X} {y z : Y}
    (h : 0 < K.1 x y z) : maximalErasuresEntry W x y z := by
  by_contra hnot
  exact h.ne' (K.2.2.2 x y z hnot)

private theorem joint_positive_of_auxiliary {W : DMC X Y} (K : maximalJointTables W) {x : X} {z : Y}
    (h : 0 < auxiliaryMarginal K.1 x z) : ∃ y, 0 < K.1 x y z := by
  by_contra! hn
  exact h.not_ge (Finset.sum_nonpos fun y _ => hn y)

/-- Every auxiliary output column is supported inside each original column to
which the joint table routes positive mass. This includes an unused original
column as an auxiliary label, where a separate maximality argument is needed. -/
theorem maximalAuxiliary_support_subset (W : DMC X Y) (K : maximalJointTables W)
    {x u : X} {y z : Y} (h : 0 < K.1 x y z) (hu : 0 < (asadiAuxiliaryChannel K).trans u z) :
    0 < W.trans u y := by
  have hxy := original_positive_of_joint K h
  have hmax := allowed_of_joint K h u
  by_contra hun
  by_cases huz : 0 < W.trans u z
  · by_cases hxz : 0 < W.trans x z <;> simp [erasureMetric, huz, hun, hxy, hxz] at hmax
  · obtain ⟨a, ha⟩ := joint_positive_of_auxiliary K hu
    have hua := original_positive_of_joint K ha
    have hp (w : X) : ¬ 0 < W.trans w z := by
      intro hw
      have hineq := allowed_of_joint K ha w
      by_cases hwa : 0 < W.trans w a <;> simp [erasureMetric, hw, hwa, hua, huz] at hineq
    simp [erasureMetric, hp, hxy, hun] at hmax

/-- Group the auxiliary outputs by their actual row supports, preserving the
joint route to the original channel. -/
theorem U_le_asadiAuxiliary_capacity (W : DMC X Y) [Nonempty X] (K : maximalJointTables W) :
    U W ≤ (asadiAuxiliaryChannel K).capacity := by
  let labels (z : Y) := Finset.univ.filter (fun x => 0 < (asadiAuxiliaryChannel K).trans x z)
  apply U_le_labeled_capacity W (asadiAuxiliaryChannel K) labels (fun x z y => K.1 x y z)
  · exact fun x z y => K.2.1 x y z
  · exact fun _ _ => rfl
  · exact K.2.2.1
  · simp [labels]
  · intro x z y h u hu
    exact maximalAuxiliary_support_subset W K h ((Finset.mem_filter.mp hu).2)

theorem asadiAuxiliary_diagonal (W : DMC X Y) : asadiAuxiliaryChannel (diagonalJointTable W) = W := by
  have he : (asadiAuxiliaryChannel (diagonalJointTable W)).trans = W.trans := by
    funext x z
    simp [asadiAuxiliaryChannel, auxiliaryMarginal, diagonalJointTable]
  have extTrans (V T : DMC X Y) (h : V.trans = T.trans) : V = T := by
    cases V
    cases T
    cases h
    rfl
  exact extTrans _ _ he

private theorem maximalJointTables_isClosed (W : DMC X Y) : IsClosed (maximalJointTables W) := by
  have he : maximalJointTables W =
      (⋂ x, ⋂ y, ⋂ z, {K | 0 ≤ K x y z}) ∩
      (⋂ x, ⋂ y, {K | (∑ z, K x y z) = W.trans x y}) ∩
      (⋂ x, ⋂ y, ⋂ z, ⋂ (_ : ¬ maximalErasuresEntry W x y z), {K | K x y z = 0}) := by
    ext K
    simp [maximalJointTables, and_assoc]
  rw [he]
  have hcont (x : X) (y z : Y) : Continuous (fun K : X → Y → Y → ℝ => K x y z) := by
    fun_prop
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_le continuous_const (hcont x y z)
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_finsetSum _ fun z _ => hcont x y z) continuous_const
  · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_iInter fun _ => isClosed_eq (hcont x y z) continuous_const

theorem maximalJointTables_isCompact (W : DMC X Y) : IsCompact (maximalJointTables W) := by
  apply (isCompact_Icc (a := (0 : X → Y → Y → ℝ)) (b := 1)).of_isClosed_subset
    (maximalJointTables_isClosed W)
  intro K hK
  refine Set.mem_Icc.mpr ⟨hK.1,fun x y z => ?_⟩
  have hsum := Finset.single_le_sum (fun a _ => hK.1 x y a) (Finset.mem_univ z)
  rw [hK.2.1] at hsum
  have hout : W.trans x y ≤ 1 := by
    rw [← W.sum_one x]
    exact Finset.single_le_sum (fun z _ => W.nonneg x z) (Finset.mem_univ y)
  exact hsum.trans hout

theorem maximalJointTables_convex (W : DMC X Y) : Convex ℝ (maximalJointTables W) := by
  intro K hK L hL a b ha hb hab
  change (∀ x y z, 0 ≤ a*K x y z+b*L x y z) ∧
    (∀ x y, (∑ z, (a*K x y z+b*L x y z)) = W.trans x y) ∧
    (∀ x y z, ¬ maximalErasuresEntry W x y z → a*K x y z+b*L x y z = 0)
  refine ⟨fun x y z => add_nonneg (mul_nonneg ha (hK.1 x y z)) (mul_nonneg hb (hL.1 x y z)), ?_, ?_⟩
  · intro x y
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK.2.1, hL.2.1,
      ← add_mul, hab, one_mul]
  · intro x y z hn
    simp [hK.2.2 x y z hn, hL.2.2 x y z hn]

/-- The literal minimax expression in Theorem 1, equation (17), specialized
to the erasures-only metric from Example 3. -/
noncomputable def asadiErasuresBound (W : DMC X Y) : ℝ :=
  sSup (Set.range fun P : ProbDist X =>
    sInf (Set.range fun K : maximalJointTables W => (asadiAuxiliaryChannel K).mutualInfo P))

theorem asadiErasuresBound_le_capacity (W : DMC X Y) [Nonempty X] :
    asadiErasuresBound W ≤ W.capacity := by
  letI : Nonempty (ProbDist X) := ⟨ProbDist.uniform⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨P, rfl⟩
  have hb : BddBelow (Set.range fun K : maximalJointTables W => (asadiAuxiliaryChannel K).mutualInfo P) :=
    ⟨0, by rintro _ ⟨K,rfl⟩; exact Bridge.mutualInfo_nonneg _⟩
  refine (csInf_le hb ⟨diagonalJointTable W,rfl⟩).trans ?_
  change (asadiAuxiliaryChannel (diagonalJointTable W)).mutualInfo P ≤ W.capacity
  rw [asadiAuxiliary_diagonal]
  exact Known.mutualInfo_le_capacity W P

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
