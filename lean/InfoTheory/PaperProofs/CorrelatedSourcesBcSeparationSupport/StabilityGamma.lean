import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SuperpositionCardinality
import Mathlib.Analysis.Convex.StdSimplex

/-! The cardinality-limited superposition converse for the actual optimal transmission ratio. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

section FiniteCode

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]

private theorem jsccConverseInputLaw_snd (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) (i : Fin n) :
    (jsccConverseInputLaw P W enc i).snd = (iidDist P k).map (fun s => enc s i) := by
  rw [← map_snd_eq_snd, jsccConverseInputLaw, map_comp_eq]
  change (jsccBroadcastLaw P W enc).map ((fun s => enc s i) ∘ Prod.fst) = _
  rw [← map_comp_eq, map_fst_eq_fst, jsccBroadcastLaw, dmc_joint_fst]

/-- The actual information in (a)–(b) equals that of the single-use channel
driven by the auxiliary input extracted at coordinate i. -/
private theorem jsccConverseInputLaw_information (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {k n : ℕ} (enc : (Fin k → U × V) → Fin n → X) (i : Fin n) :
    superpositionCommonInfo W (jsccConverseInputLaw P W enc i) =
        mutualInfo ((jsccBroadcastLaw P W enc).map (fun z => (jsccConverseHistory i z,(z.2 i).2))) ∧
      superpositionPrivateInfo W (jsccConverseInputLaw P W enc i) =
        condMutualInfo ((jsccBroadcastLaw P W enc).map
          (fun z => (enc z.1 i,(z.2 i).1,jsccConverseHistory i z))) := by
  constructor
  · rw [superpositionCommonInfo, ← jscc_converseAuxiliary_joint, map_comp_eq]
    rfl
  · rw [superpositionPrivateInfo, ← jscc_converseAuxiliary_joint, map_comp_eq]
    rfl

/-- All three cuts of Theorem 5(3) hold for a single input law on an auxiliary
with |X|+1 values, with the actual finite-code Fano errors. -/
theorem jscc_superposition_singleLetter_fano [DecidableEq U] [DecidableEq V]
    [Nonempty U] [Nonempty V] (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (V₁ : DMC X Y₁) (V₂ : DMC X Y₂) (hm : MoreCapable V₁ V₂) {k n : ℕ} (hn : 0 < n)
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) {ε : ℝ} (hε : bcJsccError P W k n enc dec₁ dec₂ ≤ ε) :
    let Δ := fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)
    let F := log2 (Fintype.card U : ℝ) + log2 (Fintype.card V : ℝ)
    ∃ Q : ProbDist (Fin (Fintype.card X + 1) × X),
      (k : ℝ) * shannonEntropy P.snd ≤ n * superpositionCommonInfo W Q + 1 +
        k * ε * log2 (Fintype.card V : ℝ) ∧
      (k : ℝ) * shannonEntropy P ≤ n * (superpositionCommonInfo W Q + superpositionPrivateInfo W Q) +
        2 + k * ε * F ∧
      (k : ℝ) * shannonEntropy P ≤ n * ((marginalFst W).mutualInfo Q.snd + Δ) + 2 + k * ε * F := by
  dsimp only
  let A (i : Fin n) := (Fin k → V) × (Fin i.val → Y₁) × (Fin (n-1-i.val) → Y₂)
  let p (i : Fin n) : ProbDist (A i × X) := jsccConverseInputLaw P W enc i
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨Q,hc,hp,hi⟩ := superposition_timeShare_cardinality (A := A) W
    (ProbDist.uniform : ProbDist (Fin n)) p
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [ProbDist.uniform, Fintype.card_fin] at hc hp hi
  rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul] at hc hp hi
  have hc' := (div_le_iff₀ hnR).mp hc
  have hp' := (div_le_iff₀ hnR).mp hp
  have hi' := (div_le_iff₀ hnR).mp hi
  have hcommon (i : Fin n) := (jsccConverseInputLaw_information P W enc i).1
  have hprivate (i : Fin n) := (jsccConverseInputLaw_information P W enc i).2
  have hinput (i : Fin n) : (p i).snd = _ := jsccConverseInputLaw_snd P W enc i
  have hcommon' (i : Fin n) := hcommon i
  have hprivate' (i : Fin n) := hprivate i
  change ∀ i, superpositionCommonInfo W (p i) = _ at hcommon'
  change ∀ i, superpositionPrivateInfo W (p i) = _ at hprivate'
  simp_rw [hcommon'] at hc'
  simp_rw [hprivate'] at hp'
  simp_rw [hinput] at hi'
  obtain ⟨ha,hb⟩ := jscc_superposition_cuts_fano P W enc dec₁ dec₂ hε
  simp only [Finset.sum_add_distrib] at hb
  have hj := jscc_moreCapable_joint_entropy_cut_fano P W V₁ V₂ hm enc dec₁ dec₂ hε
  dsimp only at hj
  refine ⟨Q,?_,?_,?_⟩
  · linarith only [ha,hc']
  · linarith only [hb,hc',hp']
  · linarith only [hj,hi']

end FiniteCode

section Gamma

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- The objective in the manuscript's Γ_Δ evaluated at one auxiliary law.
The common constraint drops out when the second source word has zero entropy. -/
noncomputable def superpositionGammaValue (W : BroadcastChannel X Y₁ Y₂)
    (hV hUV Δ : ℝ) (Q : ProbDist (Fin (Fintype.card X + 1) × X)) : ℝ :=
  let common := superpositionCommonInfo W Q
  let total := min ((common + superpositionPrivateInfo W Q) / hUV)
    (((marginalFst W).mutualInfo Q.snd + Δ) / hUV)
  if hV = 0 then total else min (common / hV) total

/-- The manuscript's superposition functional. Its supremum is achieved on the
fixed auxiliary simplex by superpositionGamma_attains. -/
noncomputable def superpositionGamma (W : BroadcastChannel X Y₁ Y₂) (hV hUV Δ : ℝ) : ℝ :=
  sSup (Set.range (superpositionGammaValue W hV hUV Δ))

private def gammaSimplexLaw {A : Type*} [Fintype A] (p : Convexity.StdSimplex ℝ A) : ProbDist A :=
  ⟨p.weights,p.weights_nonneg,by
    simp⟩

private noncomputable def gammaLawSimplex {A : Type*} [Fintype A] (p : ProbDist A) :
    Convexity.StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm p.pmf
  nonneg := p.nonneg
  total := by simpa [Finsupp.sum_fintype] using p.sum_one

private theorem gammaSimplexLaw_inverse {A : Type*} [Fintype A] (p : ProbDist A) :
    gammaSimplexLaw (gammaLawSimplex p) = p :=
  probDist_eq_of_pmf fun _ => rfl

private theorem continuous_simplex_coordinate {A : Type*} [Fintype A] (a : A) :
    Continuous (fun p : Convexity.StdSimplex ℝ A => p.weights a) :=
  (continuous_apply a).comp (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous

private theorem continuous_negPLogP : Continuous negPLogP := by
  have h : negPLogP = fun p => Real.negMulLog (max p 0) / Real.log 2 := by
    funext p
    rcases le_or_gt p 0 with hp | hp
    · simp [negPLogP,hp]
    · rw [max_eq_left hp.le, InfoTheory.Known.negPLogP_eq_negMulLog hp.le]
  rw [h]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

private theorem continuous_projected_entropy {T A B : Type*} [TopologicalSpace T] [Fintype A] [Fintype B]
    (Q : T → ProbDist A) (hQ : ∀ a, Continuous (fun t => (Q t).pmf a)) (f : A → B) :
    Continuous (fun t => shannonEntropy ((Q t).map f)) := by
  unfold shannonEntropy
  apply continuous_finsetSum
  intro b _
  apply continuous_negPLogP.comp
  change Continuous (fun t => ∑ a, if f a = b then (Q t).pmf a else 0)
  apply continuous_finsetSum
  intro a _
  by_cases h : f a = b
  · simpa only [h,ite_true] using hQ a
  · simpa only [h,ite_false] using (continuous_const : Continuous (fun _ : T => (0 : ℝ)))

private theorem continuous_projected_mutualInfo {T A B C : Type*}
    [TopologicalSpace T] [Fintype A] [Fintype B] [Fintype C]
    (Q : T → ProbDist A) (hQ : ∀ a, Continuous (fun t => (Q t).pmf a)) (f : A → B × C) :
    Continuous (fun t => mutualInfo ((Q t).map f)) := by
  unfold mutualInfo
  simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq]
  exact ((continuous_projected_entropy Q hQ _).add (continuous_projected_entropy Q hQ _)).sub
    (continuous_projected_entropy Q hQ _)

private theorem continuous_projected_condMutualInfo {T A B C D : Type*}
    [TopologicalSpace T] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (Q : T → ProbDist A) (hQ : ∀ a, Continuous (fun t => (Q t).pmf a)) (f : A → B × C × D) :
    Continuous (fun t => condMutualInfo ((Q t).map f)) := by
  unfold condMutualInfo
  simp only [map_comp_eq]
  exact (((continuous_projected_entropy Q hQ _).add (continuous_projected_entropy Q hQ _)).sub
    (continuous_projected_entropy Q hQ _)).sub (continuous_projected_entropy Q hQ _)

private theorem continuous_superpositionGammaValue (W : BroadcastChannel X Y₁ Y₂) (hV hUV Δ : ℝ) :
    Continuous (fun p : Convexity.StdSimplex ℝ (Fin (Fintype.card X + 1) × X) =>
      superpositionGammaValue W hV hUV Δ (gammaSimplexLaw p)) := by
  let A := Fin (Fintype.card X + 1)
  let J (p : Convexity.StdSimplex ℝ (A × X)) := bcAuxJoint W (gammaSimplexLaw p)
  have hJ (z : (A × X) × (Y₁ × Y₂)) : Continuous (fun p => (J p).pmf z) := by
    exact (continuous_simplex_coordinate z.1).mul_const _
  have hc := continuous_projected_mutualInfo J hJ (fun z => (z.1.1,z.2.2))
  have hp := continuous_projected_condMutualInfo J hJ (fun z => (z.1.2,z.2.1,z.1.1))
  let J₁ (p : Convexity.StdSimplex ℝ (A × X)) := (marginalFst W).joint (gammaSimplexLaw p).snd
  have hJ₁ (z : X × Y₁) : Continuous (fun p => (J₁ p).pmf z) := by
    change Continuous (fun p : Convexity.StdSimplex ℝ (A × X) =>
      (∑ a : A, p.weights (a,z.1)) * (marginalFst W).trans z.1 z.2)
    exact (continuous_finsetSum _ fun a _ =>
      continuous_simplex_coordinate (a,z.1)).mul_const _
  have hi := continuous_projected_mutualInfo J₁ hJ₁ id
  simp only [InfoTheory.Known.Certificates.BroadcastChannel.map_id_eq] at hi
  unfold superpositionGammaValue superpositionCommonInfo superpositionPrivateInfo DMC.mutualInfo
  dsimp only
  by_cases hv : hV = 0
  · simpa only [ite_eq_left hv, Pi.add_apply, J, J₁, A] using
      (((hc.add hp).div_const hUV).min ((hi.add_const Δ).div_const hUV))
  · simpa only [ite_eq_right hv, Pi.add_apply, J, J₁, A] using
      ((hc.div_const hV).min (((hc.add hp).div_const hUV).min ((hi.add_const Δ).div_const hUV)))

/-- The maximum in Γ_Δ exists, including in the zero-entropy case of the
common-message denominator. -/
theorem superpositionGamma_attains [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) (hV hUV Δ : ℝ) :
    ∃ Q : ProbDist (Fin (Fintype.card X + 1) × X),
      superpositionGamma W hV hUV Δ = superpositionGammaValue W hV hUV Δ Q ∧
      ∀ Q', superpositionGammaValue W hV hUV Δ Q' ≤ superpositionGammaValue W hV hUV Δ Q := by
  let A := Fin (Fintype.card X + 1) × X
  obtain ⟨p,_,hm⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Convexity.StdSimplex ℝ A))).exists_isMaxOn
    ⟨gammaLawSimplex ProbDist.uniform,Set.mem_univ _⟩
    (continuous_superpositionGammaValue W hV hUV Δ).continuousOn
  let Q := gammaSimplexLaw p
  have hmax (Q' : ProbDist A) :
      superpositionGammaValue W hV hUV Δ Q' ≤ superpositionGammaValue W hV hUV Δ Q := by
    have h := hm (Set.mem_univ (gammaLawSimplex Q'))
    change superpositionGammaValue W hV hUV Δ (gammaSimplexLaw (gammaLawSimplex Q')) ≤
      superpositionGammaValue W hV hUV Δ Q at h
    simpa only [gammaSimplexLaw_inverse] using h
  refine ⟨Q, ?_, hmax⟩
  unfold superpositionGamma
  have hUb := show BddAbove (Set.range (superpositionGammaValue W hV hUV Δ)) from
    ⟨_, fun _ ⟨Q', h⟩ => h ▸ hmax Q'⟩
  exact le_antisymm (csSup_le ⟨_,⟨Q,rfl⟩⟩ fun _ ⟨Q',h⟩ => h ▸ hmax Q')
    (le_csSup hUb ⟨Q,rfl⟩)

theorem superpositionGammaValue_le [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) (hV hUV Δ : ℝ)
    (Q : ProbDist (Fin (Fintype.card X + 1) × X)) :
    superpositionGammaValue W hV hUV Δ Q ≤ superpositionGamma W hV hUV Δ := by
  obtain ⟨Q',h,hmax⟩ := superpositionGamma_attains W hV hUV Δ
  rw [h]
  exact hmax Q

/-- Increasing only the input-information constraint by Δ adds at most
Δ/H(U,V) to the optimum. -/
theorem superpositionGamma_le_add_defect [Nonempty X] (W : BroadcastChannel X Y₁ Y₂)
    {hV hUV Δ : ℝ} (hH : 0 < hUV) (hΔ : 0 ≤ Δ) :
    superpositionGamma W hV hUV Δ ≤ superpositionGamma W hV hUV 0 + Δ / hUV := by
  obtain ⟨Q,hQ,_⟩ := superpositionGamma_attains W hV hUV Δ
  rw [hQ]
  refine le_trans ?_ (add_le_add (superpositionGammaValue_le W hV hUV 0 Q) le_rfl)
  let d := Δ / hUV
  let a := (superpositionCommonInfo W Q + superpositionPrivateInfo W Q) / hUV
  let b := (marginalFst W).mutualInfo Q.snd / hUV
  let c := superpositionCommonInfo W Q / hV
  have hd : 0 ≤ d := div_nonneg hΔ hH.le
  have hmin : min a (b + d) ≤ min a b + d := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hd)
    · rw [min_eq_right h]
      exact min_le_right _ _
  unfold superpositionGammaValue
  dsimp only
  rw [add_zero, show ((marginalFst W).mutualInfo Q.snd + Δ) / hUV = b + d from add_div _ _ _]
  change (if hV = 0 then min a (b+d) else min c (min a (b+d))) ≤
    (if hV = 0 then min a b else min c (min a b)) + d
  by_cases hz : hV = 0
  · simpa only [ite_eq_left hz] using hmin
  · simp only [ite_eq_right hz]
    rcases le_total c (min a b) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hd)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hmin

end Gamma

private theorem rate_le_constraint_with_slack {k n c d m e : ℝ}
    (hm : 0 < m) (hmd : m ≤ d) (he : 0 ≤ e) (h : k * d ≤ n * c + e) :
    k ≤ n * (c / d) + e / m := by
  have hd : 0 < d := hm.trans_le hmd
  have h' := div_le_div_of_nonneg_right h hd.le
  rw [mul_div_cancel_right₀ _ hd.ne', add_div, mul_div_assoc] at h'
  exact h'.trans (add_le_add le_rfl (div_le_div_of_nonneg_left he hm hmd))

private theorem rate_le_min_with_slack {k n a b e : ℝ}
    (ha : k ≤ n * a + e) (hb : k ≤ n * b + e) : k ≤ n * min a b + e := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

section Swap

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- Swapping the two physical receiver outputs leaves the channel input unchanged. -/
def swapBroadcast (W : BroadcastChannel X Y₁ Y₂) : BroadcastChannel X Y₂ Y₁ where
  trans := fun x y => W.trans x y.swap
  nonneg := fun x y => W.nonneg x y.swap
  sum_one := fun x =>
    (Fintype.sum_equiv (Equiv.prodComm Y₂ Y₁) (fun y => W.trans x y.swap) (W.trans x) (fun _ => rfl)).trans
      (W.sum_one x)

theorem swapBroadcast_marginalFst (W : BroadcastChannel X Y₁ Y₂) :
    marginalFst (swapBroadcast W) = marginalSnd W := rfl

theorem swapBroadcast_marginalSnd (W : BroadcastChannel X Y₁ Y₂) :
    marginalSnd (swapBroadcast W) = marginalFst W := rfl

private theorem swapBroadcast_twice (W : BroadcastChannel X Y₁ Y₂) :
    swapBroadcast (swapBroadcast W) = W := by
  cases W
  rfl

private def swapWord (A B : Type*) (n : ℕ) : (Fin n → A × B) ≃ (Fin n → B × A) :=
  Equiv.piCongrRight fun _ => Equiv.prodComm A B

private theorem swapWord_apply {A B : Type*} {n : ℕ} (s : Fin n → A × B) (i : Fin n) :
    swapWord A B n s i = (s i).swap := rfl

private theorem source_pmf_swap (P : ProbDist (U × V)) (x : V × U) :
    (P.map Prod.swap).pmf x = P.pmf x.swap := by
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single x.swap]
  · simp
  · intro y _ hy
    exact ite_eq_right (by intro h; exact hy (congrArg Prod.swap h))
  · simp

/-- The exact code error is invariant when the source and receiver labels are both swapped. -/
theorem jsccError_swap_receivers [DecidableEq U] [DecidableEq V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin k → U) (dec₂ : (Fin n → Y₂) → Fin k → V) :
    bcJsccError (P.map Prod.swap) (swapBroadcast W) k n (enc ∘ swapWord V U k) dec₂ dec₁ =
      bcJsccError P W k n enc dec₁ dec₂ := by
  unfold bcJsccError
  refine Fintype.sum_equiv (swapWord V U k) _ _ (fun s => ?_)
  simp_rw [source_pmf_swap, swapWord_apply]
  congr 1
  refine Fintype.sum_equiv (swapWord Y₂ Y₁ n) _ _ (fun y => ?_)
  simp only [swapWord_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  exact ite_congr (propext or_comm) (fun _ => rfl) (fun _ => rfl)

theorem IsBcTransmissibleAtRatio.swap_receivers [DecidableEq U] [DecidableEq V]
    {P : ProbDist (U × V)} {W : BroadcastChannel X Y₁ Y₂} {ρ : ℝ}
    (h : IsBcTransmissibleAtRatio P W ρ) :
    IsBcTransmissibleAtRatio (P.map Prod.swap) (swapBroadcast W) ρ := by
  refine ⟨h.1,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := h.2 ε hε
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨enc,d₁,d₂,hcode⟩ := hN n hn
  refine ⟨enc ∘ swapWord V U _,d₂,d₁,?_⟩
  exact (jsccError_swap_receivers P W enc d₁ d₂).le.trans hcode

/-- The frozen lossless transmission ratio is invariant under receiver relabeling. -/
theorem optimalBcTransmissionRatio_swap_receivers [DecidableEq U] [DecidableEq V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) :
    optimalBcTransmissionRatio (P.map Prod.swap) (swapBroadcast W) = optimalBcTransmissionRatio P W := by
  unfold optimalBcTransmissionRatio
  congr 1
  ext ρ
  constructor
  · intro h
    have hr := IsBcTransmissibleAtRatio.swap_receivers h
    rw [swapBroadcast_twice,map_comp_eq] at hr
    change IsBcTransmissibleAtRatio (P.map id) W ρ at hr
    rwa [InfoTheory.Known.Certificates.BroadcastChannel.map_id_eq] at hr
  · exact IsBcTransmissibleAtRatio.swap_receivers

end Swap

section Operational

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] [Nonempty X]

/-- Theorem 5(3) for each transmissible rate, with Γ_Δ optimized over the
cardinality-limited simplex in the manuscript. -/
theorem transmissibleRate_le_superpositionGamma
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (V₁ : DMC X Y₁) (V₂ : DMC X Y₂) (hm : MoreCapable V₁ V₂)
    {ρ : ℝ} (hρ : IsBcTransmissibleAtRatio P W ρ) (hH : 0 < shannonEntropy P) :
    let Δ := fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)
    ρ ≤ superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) Δ := by
  let H := shannonEntropy P
  let HV := shannonEntropy P.snd
  let Δ := fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
    fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)
  let Γ := superpositionGamma W HV H Δ
  let F := log2 (Fintype.card U : ℝ) + log2 (Fintype.card V : ℝ)
  let m := if HV = 0 then H else min HV H
  have hHV : 0 ≤ HV := shannonEntropy_nonneg _
  have hF : 0 ≤ F := add_nonneg (logCardNonnegative U) (logCardNonnegative V)
  have hmH : m ≤ H := by
    by_cases z : HV = 0 <;> simp [m,z]
  have hmin : 0 < m := by
    by_cases z : HV = 0
    · simpa [m,z] using hH
    · simpa [m,z] using lt_min (lt_of_le_of_ne hHV (Ne.symm z)) hH
  change ρ ≤ Γ
  apply le_of_mul_le_mul_right _ hmin
  apply rate_le_of_floor_bound hρ.1 hmin hF
  intro ε hε
  obtain ⟨N,hN⟩ := hρ.2 ε hε
  refine ⟨max N 1,fun n hn => ?_⟩
  have hnN := (le_max_left N 1).trans hn
  have hnpos := zero_lt_one.trans_le ((le_max_right N 1).trans hn)
  obtain ⟨enc,dec₁,dec₂,hcode⟩ := hN n hnN
  obtain ⟨Q,hA,hB,hC⟩ := jscc_superposition_singleLetter_fano P W V₁ V₂ hm hnpos enc dec₁ dec₂ hcode
  let k := Nat.floor (ρ * n)
  let E := 2 + (k : ℝ) * ε * F
  let score := superpositionGammaValue W HV H Δ Q
  have hE : 0 ≤ E := add_nonneg (by norm_num) (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg k) hε.le) hF)
  have hB' : (k : ℝ) * H ≤ n * (superpositionCommonInfo W Q + superpositionPrivateInfo W Q) + E := by
    dsimp only [H,E,F,k]
    linarith only [hB]
  have hC' : (k : ℝ) * H ≤ n * ((marginalFst W).mutualInfo Q.snd + Δ) + E := by
    dsimp only [H,Δ,E,F,k]
    linarith only [hC]
  have hB'' := rate_le_constraint_with_slack hmin hmH hE hB'
  have hC'' := rate_le_constraint_with_slack hmin hmH hE hC'
  have hBC := rate_le_min_with_slack hB'' hC''
  have hscore : (k : ℝ) ≤ n * score + E / m := by
    by_cases hz : HV = 0
    · simpa only [score,superpositionGammaValue,ite_eq_left hz] using hBC
    · have hmV : m ≤ HV := by simp [m,hz]
      have hA' : (k : ℝ) * HV ≤ n * superpositionCommonInfo W Q + E := by
        have hu := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hε.le)
          (logCardNonnegative U)
        dsimp only [HV,E,F,k] at hu ⊢
        nlinarith only [hA,hu]
      have hA'' := rate_le_constraint_with_slack hmin hmV hE hA'
      simpa only [score,superpositionGammaValue,ite_eq_right hz] using
        (rate_le_min_with_slack hA'' hBC)
  have hΓ : score ≤ Γ := superpositionGammaValue_le W HV H Δ Q
  have hscaled := mul_le_mul_of_nonneg_right hscore hmin.le
  change (k : ℝ) * m ≤ n * (Γ * m) + 2 + (k : ℝ) * ε * F
  calc
    _ ≤ (n * score + E / m) * m := hscaled
    _ = n * (score * m) + E := by rw [add_mul, div_mul_cancel₀ E hmin.ne']; ring
    _ ≤ n * (Γ * m) + E := add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΓ hmin.le) (Nat.cast_nonneg n)) le_rfl
    _ = _ := by dsimp [E]; ring

/-- The raw operational Γ_Δ upper bound in Theorem 5(3), for every
more-capable approximation pair on the same alphabets. -/
theorem optimalBcTransmissionRatio_le_superpositionGamma
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (V₁ : DMC X Y₁) (V₂ : DMC X Y₂) (hm : MoreCapable V₁ V₂) (hH : 0 < shannonEntropy P) :
    let Δ := fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)
    optimalBcTransmissionRatio P W ≤ superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) Δ := by
  dsimp only
  apply csSup_le ⟨0,zero_transmissible P W⟩
  intro ρ hρ
  exact transmissibleRate_le_superpositionGamma P W V₁ V₂ hm hρ hH

/-- The one-direction stability upper bound after taking the infimum over
the same-alphabet more-capable approximations. -/
theorem optimalBcTransmissionRatio_le_superpositionGamma_zero_add_defect
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P) :
    optimalBcTransmissionRatio P W ≤ superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0 +
      moreCapableDefect (marginalFst W) (marginalSnd W) / shannonEntropy P := by
  let G := superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0
  have hdef : (optimalBcTransmissionRatio P W - G) * shannonEntropy P ≤
      moreCapableDefect (marginalFst W) (marginalSnd W) := by
    apply le_moreCapableDefect_of_le_cost
    intro V₁ V₂ hm
    let Δ := fanoModulus (Fintype.card Y₁) (channelTVDistance (marginalFst W) V₁) +
      fanoModulus (Fintype.card Y₂) (channelTVDistance (marginalSnd W) V₂)
    have hΔ : 0 ≤ Δ := moreCapable_pair_cost_nonneg (marginalFst W) V₁ (marginalSnd W) V₂
    have hraw := optimalBcTransmissionRatio_le_superpositionGamma P W V₁ V₂ hm hH
    have hshift := superpositionGamma_le_add_defect W (hV := shannonEntropy P.snd) hH hΔ
    have hbound : optimalBcTransmissionRatio P W ≤ G + Δ / shannonEntropy P := hraw.trans hshift
    exact (le_div_iff₀ hH).mp (sub_le_iff_le_add.mpr (by linarith only [hbound]))
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ hH).mpr hdef)

/-- The two-direction stability upper bound in Theorem 5(3).
The second Γ is the same functional on the receiver-swapped channel and
uses the first source marginal. -/
theorem optimalBcTransmissionRatio_sub_max_superpositionGamma_le_defect
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P) :
    optimalBcTransmissionRatio P W -
      max (superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0)
        (superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0) ≤
      min (moreCapableDefect (marginalFst W) (marginalSnd W))
        (moreCapableDefect (marginalSnd W) (marginalFst W)) / shannonEntropy P := by
  have hfirst := optimalBcTransmissionRatio_le_superpositionGamma_zero_add_defect P W hH
  have hH' : 0 < shannonEntropy (P.map Prod.swap) := by rwa [shannonEntropy_swap]
  have hsecond := optimalBcTransmissionRatio_le_superpositionGamma_zero_add_defect
    (P.map Prod.swap) (swapBroadcast W) hH'
  rw [optimalBcTransmissionRatio_swap_receivers, snd_map_swap, shannonEntropy_swap,
    swapBroadcast_marginalFst, swapBroadcast_marginalSnd] at hsecond
  let R := optimalBcTransmissionRatio P W
  let G := superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0
  let G' := superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0
  let D := moreCapableDefect (marginalFst W) (marginalSnd W)
  let D' := moreCapableDefect (marginalSnd W) (marginalFst W)
  let H := shannonEntropy P
  change R - max G G' ≤ min D D' / H
  apply (le_div_iff₀ hH).mpr
  refine le_min ?_ ?_
  · apply (le_div_iff₀ hH).mp
    exact (sub_le_sub_left (le_max_left G G') R).trans (sub_le_iff_le_add'.mpr hfirst)
  · apply (le_div_iff₀ hH).mp
    exact (sub_le_sub_left (le_max_right G G') R).trans (sub_le_iff_le_add'.mpr hsecond)

end Operational

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
