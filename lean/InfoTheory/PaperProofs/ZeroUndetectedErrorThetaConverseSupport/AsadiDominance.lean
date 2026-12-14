import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.AsadiJoint
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ChannelMinimax

/-! The theta, refinement, and erasures-only mismatch dominance chain. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

private noncomputable def auxiliaryMarginalLinear : (X → Y → Y → ℝ) →ₗ[ℝ] (X → Y → ℝ) where
  toFun := auxiliaryMarginal
  map_add' f g := by
    funext x z
    exact Finset.sum_add_distrib
  map_smul' a f := by
    funext x z
    exact (Finset.mul_sum Finset.univ (fun y => f x y z) a).symm

private noncomputable def auxiliaryTables (W : DMC X Y) : Set (X → Y → ℝ) :=
  auxiliaryMarginal '' maximalJointTables W

private theorem auxiliaryTables_nonempty (W : DMC X Y) : (auxiliaryTables W).Nonempty :=
  ⟨_, (diagonalJointTable W).1, (diagonalJointTable W).2, rfl⟩

private theorem auxiliaryTables_compact (W : DMC X Y) : IsCompact (auxiliaryTables W) := by
  apply (maximalJointTables_isCompact W).image
  apply continuous_pi
  intro x
  apply continuous_pi
  intro z
  unfold auxiliaryMarginal
  exact continuous_finsetSum _ fun y _ => by fun_prop

private theorem auxiliaryTables_convex (W : DMC X Y) : Convex ℝ (auxiliaryTables W) :=
  (maximalJointTables_convex W).linear_image auxiliaryMarginalLinear

private theorem auxiliaryTables_stochastic (W : DMC X Y) (T : X → Y → ℝ)
    (h : T ∈ auxiliaryTables W) : StochasticTable T := by
  obtain ⟨K, hK, rfl⟩ := h
  exact ⟨auxiliaryMarginal_nonnegative hK, auxiliaryMarginal_sum_one hK⟩

private noncomputable def channelOnAuxiliaryTables (W : DMC X Y) (T : auxiliaryTables W) : DMC X Y :=
  channelOfTable T.val (auxiliaryTables_stochastic W T.val T.property)

private noncomputable def outputOfJoint {W : DMC X Y} (K : maximalJointTables W) : auxiliaryTables W :=
  ⟨auxiliaryMarginal K.1, ⟨K.1, K.2, rfl⟩⟩

private theorem channelOnAuxiliaryTables_eq {W : DMC X Y} (K : maximalJointTables W) :
    channelOnAuxiliaryTables W (outputOfJoint K) = asadiAuxiliaryChannel K := rfl

private theorem outputOfJoint_surjective (W : DMC X Y) :
    Function.Surjective (outputOfJoint (W := W)) := by
  intro T
  obtain ⟨K, hK, he⟩ := T.property
  exact ⟨⟨K,hK⟩, Subtype.ext he⟩

private theorem range_auxiliary_channels (W : DMC X Y) {A : Type*} (f : DMC X Y → A) :
    Set.range (fun T : auxiliaryTables W => f (channelOnAuxiliaryTables W T)) =
      Set.range (fun K : maximalJointTables W => f (asadiAuxiliaryChannel K)) := by
  ext a
  constructor
  · rintro ⟨T,rfl⟩
    obtain ⟨K,rfl⟩ := outputOfJoint_surjective W T
    exact ⟨K,rfl⟩
  · rintro ⟨K,rfl⟩
    exact ⟨outputOfJoint K,rfl⟩

/-- Equation (20) is an equality on the actual maximal erasures-only joint tables. -/
theorem asadiErasuresBound_eq_inf_capacity (W : DMC X Y) [Nonempty X] :
    asadiErasuresBound W = sInf (Set.range fun K : maximalJointTables W => (asadiAuxiliaryChannel K).capacity) := by
  have h := channelCapacity_minimax (auxiliaryTables W) (auxiliaryTables_nonempty W)
    (auxiliaryTables_compact W) (auxiliaryTables_convex W) (auxiliaryTables_stochastic W)
  change (⨅ T : auxiliaryTables W, (channelOnAuxiliaryTables W T).capacity) =
    (⨆ P : ProbDist X, ⨅ T : auxiliaryTables W, (channelOnAuxiliaryTables W T).mutualInfo P) at h
  calc
    asadiErasuresBound W = (⨆ P : ProbDist X, ⨅ T : auxiliaryTables W,
        (channelOnAuxiliaryTables W T).mutualInfo P) := by
      unfold asadiErasuresBound
      change (⨆ P : ProbDist X, ⨅ K : maximalJointTables W, (asadiAuxiliaryChannel K).mutualInfo P) = _
      congr 1
      funext P
      exact congrArg sInf (range_auxiliary_channels W (fun V => V.mutualInfo P)).symm
    _ = (⨅ T : auxiliaryTables W, (channelOnAuxiliaryTables W T).capacity) := h.symm
    _ = _ := congrArg sInf (range_auxiliary_channels W DMC.capacity)

/-- The bound values in Theorem 2(c), with (17) and (32) of the published
Asadi Kangarshahi–Guillén i Fàbregas paper unfolded. -/
theorem thetaCirc_dominance_chain (W : DMC X Y) [Nonempty X] :
    thetaCirc W ≤ U W ∧ U W ≤ asadiErasuresBound W ∧ asadiErasuresBound W ≤ W.capacity := by
  refine ⟨thetaCirc_le_U W, ?_, asadiErasuresBound_le_capacity W⟩
  rw [asadiErasuresBound_eq_inf_capacity]
  refine le_csInf ⟨_,diagonalJointTable W,rfl⟩ ?_
  rintro _ ⟨K,rfl⟩
  exact U_le_asadiAuxiliary_capacity W K

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
