import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.Bridge.RateDistortion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sion

/-! The finite-channel minimax step in the refinement dominance argument. -/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open Set
open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The entries of a finite channel are nonnegative, and each input row sums to one. -/
def StochasticTable (T : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ T x y) ∧ (∀ x, ∑ y, T x y = 1)

/-- Bundle a row-stochastic table as the repository DMC. -/
def channelOfTable (T : X → Y → ℝ) (hT : StochasticTable T) : DMC X Y :=
  ⟨T, hT.1, hT.2⟩

@[simp] theorem channelOfTable_trans (T : X → Y → ℝ) (hT : StochasticTable T) (x : X) (y : Y) :
    (channelOfTable T hT).trans x y = T x y := rfl

private def priorOfSimplex (p : X → ℝ) (h : p ∈ stdSimplex ℝ X) : ProbDist X :=
  ⟨p, h.1, h.2⟩

private theorem pmf_mem_simplex (P : ProbDist X) : P.pmf ∈ stdSimplex ℝ X :=
  ⟨P.nonneg, P.sum_one⟩

private theorem probDist_ext {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  have he := funext h
  cases P
  cases Q
  cases he
  rfl

private noncomputable def outputEntropy (T : X → Y → ℝ) (p : X → ℝ) : ℝ :=
  ∑ y, negPLogP (∑ x, p x * T x y)

private noncomputable def rowEntropyAverage (T : X → Y → ℝ) (p : X → ℝ) : ℝ :=
  ∑ x, p x * ∑ y, negPLogP (T x y)

/-- Mutual information in ambient coordinates, using the output entropy
minus the expected row entropy. This expression is continuous at zero entries. -/
private noncomputable def tableInformation (T : X → Y → ℝ) (p : X → ℝ) : ℝ :=
  outputEntropy T p - rowEntropyAverage T p

private theorem outputEntropy_eq (T : X → Y → ℝ) (hT : StochasticTable T) (P : ProbDist X) :
    outputEntropy T P.pmf = shannonEntropy (((channelOfTable T hT).joint P).snd) := rfl

private theorem tableInformation_eq (T : X → Y → ℝ) (hT : StochasticTable T) (P : ProbDist X) :
    tableInformation T P.pmf = (channelOfTable T hT).mutualInfo P := by
  unfold tableInformation DMC.mutualInfo mutualInfo
  rw [outputEntropy_eq T hT P, Bridge.dmc_joint_fst, Bridge.dmc_joint_shannonEntropy]
  have hr : rowEntropyAverage T P.pmf =
      ∑ x, P.pmf x * shannonEntropy (Bridge.dmcRow (channelOfTable T hT) x) := rfl
  rw [hr]
  ring

private theorem continuous_negPLogP : Continuous negPLogP := by
  have h : Continuous (fun p : ℝ => -p * log2 p) := by
    refine (Real.continuous_mul_log.neg.div_const (Real.log 2)).congr fun p => ?_
    simp only [Pi.neg_apply, log2]
    ring
  change Continuous (fun p : ℝ => if p ≤ 0 then 0 else -p * log2 p)
  exact Continuous.if_le continuous_const h continuous_id continuous_const (fun p hp => by simp [hp])

private theorem continuous_tableInformation_left (p : X → ℝ) :
    Continuous (fun T : X → Y → ℝ => tableInformation T p) := by
  unfold tableInformation outputEntropy rowEntropyAverage
  apply Continuous.sub
  · exact continuous_finsetSum _ fun y _ =>
      continuous_negPLogP.comp (continuous_finsetSum _ fun x _ =>
        continuous_const.mul ((continuous_apply y).comp (continuous_apply x)))
  · exact continuous_finsetSum _ fun x _ =>
      continuous_const.mul (continuous_finsetSum _ fun y _ =>
        continuous_negPLogP.comp ((continuous_apply y).comp (continuous_apply x)))

private theorem continuous_tableInformation_right (T : X → Y → ℝ) :
    Continuous (fun p : X → ℝ => tableInformation T p) := by
  unfold tableInformation outputEntropy rowEntropyAverage
  apply Continuous.sub
  · exact continuous_finsetSum _ fun y _ =>
      continuous_negPLogP.comp (continuous_finsetSum _ fun x _ =>
        (continuous_apply x).mul continuous_const)
  · exact continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const

private theorem tableInformation_concave (T : X → Y → ℝ) (hT : StochasticTable T) :
    ConcaveOn ℝ (stdSimplex ℝ X) (tableInformation T) := by
  refine ⟨convex_stdSimplex ℝ X, ?_⟩
  intro p hp q hq a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst b
  have ha₁ : a ≤ 1 := by linarith
  have hpq := (convex_stdSimplex ℝ X) hp hq ha hb (by ring : a + (1 - a) = 1)
  let W := channelOfTable T hT
  let P := priorOfSimplex p hp
  let Q := priorOfSimplex q hq
  let R := priorOfSimplex (a • p + (1 - a) • q) hpq
  have hm : (W.joint R).snd =
      Bridge.probMix a ha ha₁ (W.joint P).snd (W.joint Q).snd := by
    apply probDist_ext
    intro y
    change (∑ x, (a * p x + (1 - a) * q x) * T x y) =
      a * (∑ x, p x * T x y) + (1 - a) * (∑ x, q x * T x y)
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have he := Bridge.shannonEntropy_concave a ha ha₁ (W.joint P).snd (W.joint Q).snd
  rw [← hm] at he
  change a * outputEntropy T p + (1 - a) * outputEntropy T q ≤
    outputEntropy T (a • p + (1 - a) • q) at he
  have hl : rowEntropyAverage T (a • p + (1 - a) • q) =
      a * rowEntropyAverage T p + (1 - a) * rowEntropyAverage T q := by
    unfold rowEntropyAverage
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  change a * tableInformation T p + (1 - a) * tableInformation T q ≤
    tableInformation T (a • p + (1 - a) • q)
  unfold tableInformation
  rw [hl]
  linarith only [he]

private theorem tableInformation_convex (S : Set (X → Y → ℝ)) (hconvex : Convex ℝ S)
    (hsto : ∀ T ∈ S, StochasticTable T) (p : X → ℝ) (hp : p ∈ stdSimplex ℝ X) :
    ConvexOn ℝ S (fun T => tableInformation T p) := by
  refine ⟨hconvex, ?_⟩
  intro T hT U hU a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst b
  have ha₁ : a ≤ 1 := by linarith
  have hm := hconvex hT hU ha hb (by ring : a + (1 - a) = 1)
  let P := priorOfSimplex p hp
  let WT := channelOfTable T (hsto T hT)
  let WU := channelOfTable U (hsto U hU)
  let V := channelOfTable (a • T + (1 - a) • U) (hsto _ hm)
  have hmix : V.joint P = Bridge.mixtureDist (ProbDist.bernoulli a ha ha₁)
      (fun b : Bool => if b then WT.joint P else WU.joint P) := by
    apply probDist_ext
    rintro ⟨x,y⟩
    simp only [Bridge.mixtureDist, ProbDist.bernoulli, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, DMC.joint, V, WT, WU, channelOfTable_trans, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc := Bridge.mutualInfo_convex_channel (Bridge.dmc_joint_fst WT P)
    (Bridge.dmc_joint_fst WU P) ha ha₁
  dsimp only at hc
  rw [← hmix] at hc
  change tableInformation (a • T + (1 - a) • U) P.pmf ≤
    a * tableInformation T P.pmf + (1 - a) * tableInformation U P.pmf
  rw [tableInformation_eq _ (hsto _ hm) P, tableInformation_eq _ (hsto _ hT) P,
    tableInformation_eq _ (hsto _ hU) P]
  exact hc

/-- Sion's minimax equality for a compact convex nonempty set of finite channels.
The values on both sides use the repository mutual information and capacity. -/
theorem channelCapacity_minimax [Nonempty X] (S : Set (X → Y → ℝ)) (hne : S.Nonempty)
    (hcompact : IsCompact S) (hconvex : Convex ℝ S) (hsto : ∀ T ∈ S, StochasticTable T) :
    (⨅ T : S, (channelOfTable T.val (hsto T.val T.property)).capacity) =
      ⨆ P : ProbDist X, ⨅ T : S, (channelOfTable T.val (hsto T.val T.property)).mutualInfo P := by
  let : Nonempty S := hne.to_subtype
  let : Nonempty (ProbDist X) := ⟨ProbDist.uniform⟩
  have hprior : (stdSimplex ℝ X).Nonempty := ⟨_, pmf_mem_simplex ProbDist.uniform⟩
  obtain ⟨T₀, hT₀, p₀, hp₀, hs⟩ := Sion.exists_isSaddlePointOn
    (X := S) (Y := stdSimplex ℝ X) (f := tableInformation)
    hne hconvex hcompact
    (fun p _ => (continuous_tableInformation_left p).continuousOn.lowerSemicontinuousOn)
    (fun p hp => (tableInformation_convex S hconvex hsto p hp).quasiconvexOn)
    (convex_stdSimplex ℝ X) hprior (isCompact_stdSimplex ℝ X)
    (fun T _ => (continuous_tableInformation_right T).continuousOn.upperSemicontinuousOn)
    (fun T hT => (tableInformation_concave T (hsto T hT)).quasiconcaveOn)
  let Tstar : S := ⟨T₀, hT₀⟩
  let Pstar := priorOfSimplex p₀ hp₀
  let W (T : S) := channelOfTable T.val (hsto T.val T.property)
  let v := (W Tstar).mutualInfo Pstar
  have he (T : S) (P : ProbDist X) : tableInformation T.val P.pmf = (W T).mutualInfo P :=
    tableInformation_eq T.val (hsto T.val T.property) P
  have hvmin (T : S) : v ≤ (W T).mutualInfo Pstar := by
    change (W Tstar).mutualInfo Pstar ≤ (W T).mutualInfo Pstar
    rw [← he, ← he]
    exact hs T.val T.property p₀ hp₀
  have hvmax (P : ProbDist X) : (W Tstar).mutualInfo P ≤ v := by
    change (W Tstar).mutualInfo P ≤ (W Tstar).mutualInfo Pstar
    rw [← he, ← he]
    exact hs T₀ hT₀ P.pmf (pmf_mem_simplex P)
  have hClower (T : S) : v ≤ (W T).capacity :=
    (hvmin T).trans (Bridge.dmc_mutualInfo_le_capacity (W T) Pstar)
  have hCupper : (W Tstar).capacity ≤ v := by
    apply csSup_le
    · exact ⟨v, Pstar, rfl⟩
    · rintro _ ⟨P, rfl⟩
      exact hvmax P
  have hleft : (⨅ T : S, (W T).capacity) = v := by
    apply le_antisymm
    · exact (ciInf_le ⟨v, by rintro _ ⟨T, rfl⟩; exact hClower T⟩ Tstar).trans hCupper
    · exact le_ciInf hClower
  have hright_le (P : ProbDist X) : (⨅ T : S, (W T).mutualInfo P) ≤ v := by
    exact (ciInf_le ⟨0, by rintro _ ⟨T, rfl⟩; exact Bridge.mutualInfo_nonneg ((W T).joint P)⟩
      Tstar).trans (hvmax P)
  have hright : (⨆ P : ProbDist X, ⨅ T : S, (W T).mutualInfo P) = v := by
    apply le_antisymm (ciSup_le hright_le)
    exact (le_ciInf hvmin).trans
      (le_ciSup ⟨v, by rintro _ ⟨P, rfl⟩; exact hright_le P⟩ Pstar)
  exact hleft.trans hright.symm

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
