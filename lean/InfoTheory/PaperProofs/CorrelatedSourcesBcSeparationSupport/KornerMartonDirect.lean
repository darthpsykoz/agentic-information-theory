import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.PairSuperpositionPacking
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GrayWynerDirect
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphChannelConverse

/-! From average pair-decoding error to the rectangular maximal-error code
used in the published degraded-message-set direct theorem. -/

open Filter InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

section Codes

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

private theorem pairError_nonneg {W : BroadcastChannel X Y₁ Y₂} {n M₀ M₁ : ℕ}
    (C : CommonPrivateCode W n M₀ M₁ 1) (m : Fin M₀ × Fin M₁ × Fin 1) : 0 ≤ C.errorAt m := by
  unfold CommonPrivateCode.errorAt
  exact Finset.sum_nonneg fun y _ => by split_ifs; exacts [le_rfl,(W.power n).nonneg _ _]

private noncomputable def subcodeLabels {α : Type*} (s : Finset α) {m : ℕ}
    (h : m ≤ s.card) : Fin m ↪ s :=
  (Fin.castLEEmb (show m ≤ Fintype.card ↥s by simpa only [Fintype.card_coe] using h)).trans
    (Fintype.equivFin ↥s).symm.toEmbedding

/-- Expurgating bad clouds and then bad satellites retains at least half of
both labels, with joint error at most `ε` for every retained pair. -/
theorem pairSuperposition_expurgate {W : BroadcastChannel X Y₁ Y₂} {n M₀ M₁ : ℕ}
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (C : CommonPrivateCode W n M₀ M₁ 1) {ε : ℝ}
    (hε : 0 < ε) (hC : C.averageError ≤ ε/4) :
    ∃ D : CommonPrivateCode W n (M₀-M₀/2) (M₁-M₁/2) 1, ∀ m, D.errorAt m ≤ ε := by
  let err (i : Fin M₀) (j : Fin M₁) := C.errorAt (i,j,0)
  let row (i : Fin M₀) := ∑ j, err i j
  let badSatellite (i : Fin M₀) := Finset.univ.filter (fun j => ε < err i j)
  let goodSatellite (i : Fin M₀) := Finset.univ.filter (fun j => ¬ ε < err i j)
  let badCloud := Finset.univ.filter (fun i => M₁ < 2*(badSatellite i).card)
  let goodCloud := Finset.univ.filter (fun i => ¬ M₁ < 2*(badSatellite i).card)
  have hsum : (∑ i, row i) ≤ (ε/4)*((M₀ : ℝ)*M₁) := by
    unfold CommonPrivateCode.averageError at hC
    have hpos : (0 : ℝ) < ((M₀*M₁*1 : ℕ) : ℝ) := by positivity
    have hh := (div_le_iff₀ hpos).mp hC
    rw [Nat.mul_one,Nat.cast_mul,Fintype.sum_prod_type] at hh
    simpa only [row,err,Fintype.sum_prod_type,Finset.univ_unique,Finset.sum_singleton,
      show (default : Fin 1) = 0 from Subsingleton.elim _ _] using hh
  have hbadRow (i : Fin M₀) (hi : i ∈ badCloud) : ε*(M₁ : ℝ)/2 ≤ row i := by
    have hbadNat : M₁ < 2*(badSatellite i).card := (Finset.mem_filter.mp hi).2
    have hbad : (M₁ : ℝ) < 2*((badSatellite i).card : ℝ) := by exact_mod_cast hbadNat
    have h₁ : ε*((badSatellite i).card : ℝ) ≤ ∑ j ∈ badSatellite i, err i j := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => ((Finset.mem_filter.mp hj).2 : ε < err i j).le
    have h₂ : (∑ j ∈ badSatellite i, err i j) ≤ row i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => pairError_nonneg C (i,j,0)
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hbad.le hε.le]
  have hcloudCard : 2*badCloud.card ≤ M₀ := by
    have h₀ : ((badCloud.card : ℝ) * (ε*(M₁ : ℝ)/2)) ≤ ∑ i ∈ badCloud, row i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hbadRow
    have h₁ : (∑ i ∈ badCloud, row i) ≤ ∑ i, row i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Finset.sum_nonneg fun j _ => pairError_nonneg C (i,j,0)
    have hreal : 2*(badCloud.card : ℝ) ≤ M₀ := by
      apply (mul_le_mul_iff_of_pos_right (mul_pos hε (Nat.cast_pos.mpr hM₁))).mp
      nlinarith only [h₀,h₁,hsum]
    exact_mod_cast hreal
  have hgoodCloud : M₀-M₀/2 ≤ goodCloud.card := by
    have hs : badCloud.card + goodCloud.card = M₀ := by
      simpa only [badCloud,goodCloud,Finset.card_univ,Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M₀)))
          (fun i => M₁ < 2*(badSatellite i).card)
    omega
  have hgoodSat (i : ↥goodCloud) : M₁-M₁/2 ≤ (goodSatellite i.val).card := by
    have hi : ¬ M₁ < 2*(badSatellite i.val).card := (Finset.mem_filter.mp i.property).2
    have hs : (badSatellite i.val).card + (goodSatellite i.val).card = M₁ := by
      simpa only [badSatellite,goodSatellite,Finset.card_univ,Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M₁)))
          (fun j => ε < err i.val j)
    omega
  let m₀ := M₀-M₀/2
  let m₁ := M₁-M₁/2
  let : Nonempty (Fin m₀) := ⟨⟨0,by dsimp [m₀]; omega⟩⟩
  let : Nonempty (Fin m₁) := ⟨⟨0,by dsimp [m₁]; omega⟩⟩
  let cloud := subcodeLabels goodCloud hgoodCloud
  let cloudId (i : Fin m₀) := (cloud i).val
  let satellite (i : Fin m₀) := subcodeLabels (goodSatellite (cloud i).val) (hgoodSat (cloud i))
  let msg (p : Fin m₀ × Fin m₁) := (cloudId p.1,(satellite p.1 p.2).val)
  have hcloud : Function.Injective cloudId := fun _ _ h => cloud.injective (Subtype.ext h)
  have hmsg : Function.Injective msg := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hi : i=k := hcloud (congrArg Prod.fst h)
    subst k
    have hj : j=l := (satellite i).injective (Subtype.ext (congrArg Prod.snd h))
    exact Prod.ext rfl hj
  let D : CommonPrivateCode W n m₀ m₁ 1 :=
    ⟨fun m => C.encode ((msg (m.1,m.2.1)).1,(msg (m.1,m.2.1)).2,0),
      fun y => Function.invFun msg (C.decode₁ y),
      fun y => (Function.invFun cloudId (C.decode₂ y).1,0)⟩
  refine ⟨D,?_⟩
  rintro ⟨i,j,k⟩
  have hk : k=0 := Subsingleton.elim _ _
  subst k
  let old : Fin M₀ × Fin M₁ × Fin 1 := ((msg (i,j)).1,(msg (i,j)).2,0)
  have hold : C.errorAt old ≤ ε := by
    have hm := (satellite i j).property
    exact le_of_not_gt ((Finset.mem_filter.mp hm).2 : ¬ ε < err (cloud i).val (satellite i j).val)
  refine le_trans ?_ hold
  unfold CommonPrivateCode.errorAt
  refine Finset.sum_le_sum fun y _ => ?_
  let y₁ := fun k => (y k).1
  let y₂ := fun k => (y k).2
  change (if D.decode₁ y₁ = (i,j) ∧ D.decode₂ y₂ = (i,0) then 0 else
    (W.power n).trans (C.encode old) y) ≤
    (if C.decode₁ y₁ = (old.1,old.2.1) ∧ C.decode₂ y₂ = (old.1,old.2.2) then 0 else
    (W.power n).trans (C.encode old) y)
  by_cases h : C.decode₁ y₁ = (old.1,old.2.1) ∧ C.decode₂ y₂ = (old.1,old.2.2)
  · have h₁ : D.decode₁ y₁ = (i,j) := by
      change Function.invFun msg (C.decode₁ y₁) = (i,j)
      rw [h.1]
      exact Function.leftInverse_invFun hmsg (i,j)
    have h₂ : D.decode₂ y₂ = (i,0) := by
      change (Function.invFun cloudId (C.decode₂ y₂).1,0) = (i,0)
      rw [h.2]
      exact Prod.ext (Function.leftInverse_invFun hcloud i) rfl
    simp only [h,h₁,h₂,and_self,ite_true,le_refl]
  · rw [ite_eq_right h]
    split_ifs
    · exact (W.power n).nonneg _ _
    · exact le_rfl

/-- A uniform joint error guarantee implies the two published maximal
marginal error guarantees. -/
theorem maximalMarginal_of_joint {W : BroadcastChannel X Y₁ Y₂} {n M₀ M₁ : ℕ}
    (C : CommonPrivateCode W n M₀ M₁ 1) {ε : ℝ} (hC : ∀ m, C.errorAt m ≤ ε) :
    DegradedMessageMaximalErrors C ε := by
  intro m
  constructor
  · rw [← sum_ite_fst_power W (C.encode m) (fun y => C.decode₁ y ≠ (m.1,m.2.1))]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hC m)
    by_cases h₁ : C.decode₁ (fun i => (y i).1) = (m.1,m.2.1) <;>
      by_cases h₂ : C.decode₂ (fun i => (y i).2) = (m.1,m.2.2) <;>
      simp [h₁,h₂,(W.power n).nonneg (C.encode m) y]
  · rw [← sum_ite_snd_power W (C.encode m) (fun y => C.decode₂ y ≠ (m.1,m.2.2))]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hC m)
    by_cases h₁ : C.decode₁ (fun i => (y i).1) = (m.1,m.2.1) <;>
      by_cases h₂ : C.decode₂ (fun i => (y i).2) = (m.1,m.2.2) <;>
      simp [h₁,h₂,(W.power n).nonneg (C.encode m) y]

private theorem log2_half_count_lower {M : ℕ} (hM : 0 < M) :
    log2 (M : ℝ)-1 ≤ log2 ((M-M/2 : ℕ) : ℝ) := by
  have hm : 0 < M-M/2 := by omega
  have hc : M ≤ 2*(M-M/2) := by omega
  have h := graph_log2_mono (Nat.cast_pos.mpr hM)
    (show (M : ℝ) ≤ 2*((M-M/2 : ℕ) : ℝ) by exact_mod_cast hc)
  rw [graph_log2_two_mul _ (Nat.cast_pos.mpr hm)] at h
  linarith

/-- Direct coding theorem with the published maximal marginal error
convention, proved from actual average-error pair decoding and rectangular
expurgation. -/
theorem kornerMarton1977Achievability_verified (W : BroadcastChannel X Y₁ Y₂) :
    CitedKornerMarton1977Achievability W := by
  intro Q r₀ r₁ hr₀ hr₁ hc hp hi ε hε δ hδ
  let R := r₀+r₁
  let σ := min (1/2 : ℝ) (δ/(2*(R+1)))
  let t := 1-σ
  have hR₀ : 0 ≤ R := add_nonneg hr₀ hr₁
  have hden : 0 < 2*(R+1) := by linarith
  have hσ₀ : 0 < σ := lt_min (by norm_num) (div_pos hδ hden)
  have hσ₁ : σ ≤ 1/2 := min_le_left _ _
  have ht₀ : 0 < t := by dsimp [t]; linarith
  have ht₁ : t < 1 := by dsimp [t]; linarith
  have hwidth : σ*(R+1) ≤ δ/2 := by
    have ht := (le_div_iff₀ hden).mp (min_le_right (1/2 : ℝ) (δ/(2*(R+1))))
    change σ*(2*(R+1)) ≤ δ at ht
    linarith only [ht]
  have hslack {r : ℝ} (hr : r ≤ R+1) : r-δ/2 ≤ t*r := by
    have ht := mul_le_mul_of_nonneg_left hr hσ₀.le
    dsimp [t]
    linarith only [ht,hwidth]
  have hactive {r b : ℝ} (hr : 0 ≤ r) (hb : r ≤ b) : t*r = 0 ∨ t*r < b := by
    rcases hr.eq_or_lt with hz | hz
    · exact Or.inl (by rw [← hz,mul_zero])
    · exact Or.inr ((mul_lt_of_lt_one_left hz ht₁).trans_le hb)
  have hsum : t*r₀ = 0 ∨ t*r₁+t*r₀ <
      mutualInfo ((bcAuxJoint W Q).map (fun z => (z.1.2,z.2.1))) := by
    by_cases hz : r₀=0
    · exact Or.inl (by rw [hz,mul_zero])
    · right
      rw [pairSuperposition_strongInputInfo W Q]
      have hpos : 0 < R := by dsimp [R]; linarith [lt_of_le_of_ne hr₀ (Ne.symm hz)]
      simpa only [R,mul_add,add_comm] using (mul_lt_of_lt_one_left hpos ht₁).trans_le hi
  have hA := pair_superposition_achievable W Q (mul_nonneg ht₀.le hr₁) (mul_nonneg ht₀.le hr₀)
    (hactive hr₀ hc) (hactive hr₁ hp) hsum
  obtain ⟨N,hN⟩ := hA.2 (ε/4) (by positivity)
  obtain ⟨B,hB⟩ := exists_nat_ge (4/δ)
  refine ⟨max N B,fun n hn => ?_⟩
  let M₀ := messageCount n (t*r₀)
  let M₁ := messageCount n (t*r₁)
  have hM₀ : 0 < M₀ := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hM₁ : 0 < M₁ := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have havg := hN n ((le_max_left _ _).trans hn)
  change ∃ C : CommonPrivateCode W n M₀ M₁ (messageCount n 0), C.averageError ≤ ε/4 at havg
  rw [messageCount_zero] at havg
  obtain ⟨C,hC⟩ := havg
  obtain ⟨D,hD⟩ := pairSuperposition_expurgate hM₀ hM₁ C hε hC
  have hnδ : 4 ≤ (n : ℝ)*δ := (div_le_iff₀ hδ).mp
    (hB.trans (by exact_mod_cast (le_max_right N B).trans hn))
  have hrate {r : ℝ} (hr : r ≤ R+1) :
      (n : ℝ)*(r-δ) ≤ log2 ((messageCount n (t*r)-messageCount n (t*r)/2 : ℕ) : ℝ) := by
    have hcount : 0 < messageCount n (t*r) := Nat.zero_lt_one.trans_le (le_max_left _ _)
    nlinarith only [graph_messageCount_log_lower n (t*r),log2_half_count_lower hcount,hnδ,
      mul_le_mul_of_nonneg_left (hslack hr) (Nat.cast_nonneg n)]
  refine ⟨M₀-M₀/2,M₁-M₁/2,by omega,by omega,hrate ?_,hrate ?_,D,maximalMarginal_of_joint D hD⟩
  · dsimp [R]; linarith
  · dsimp [R]; linarith


/-- The rate-split superposition region fits the actual common/private
capacity without a cited coding assumption. -/
theorem commonPrivateCapacity_superposition_unconditional (W : BroadcastChannel X Y₁ Y₂)
    (Q : ProbDist (Fin (Fintype.card X + 1) × X)) {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁)
    (hc : r₀ ≤ superpositionCommonInfo W Q)
    (ht : r₀ + r₁ ≤ superpositionCommonInfo W Q + superpositionPrivateInfo W Q)
    (hi : r₀ + r₁ ≤ (marginalFst W).mutualInfo Q.snd) :
    rates r₀ r₁ 0 ∈ commonPrivateCapacity W :=
  commonPrivateCapacity_superposition W (kornerMarton1977Achievability_verified W) Q h₀ h₁ hc ht hi

end Codes

section Operational

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
variable [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]

/-- Theorem 5(1), with both coding theorems proved. -/
theorem superposition_separation_order_unconditional
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P) :
    max (superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0)
      (superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0) ≤
      trivialSeparationRatio P W ∧ trivialSeparationRatio P W ≤ separationRatio P W ∧
      separationRatio P W ≤ optimalBcTransmissionRatio P W :=
  superposition_separation_order_verified P W hH
    (kornerMarton1977Achievability_verified W) (kornerMarton1977Achievability_verified (swapBroadcast W))

/-- Theorem 5(3), the two-sided additive stability sandwich. -/
theorem operationalSeparationGap_sandwich_unconditional
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P) :
    let R := optimalBcTransmissionRatio P W
    let G := max (superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0)
      (superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0)
    let D := min (moreCapableDefect (marginalFst W) (marginalSnd W))
      (moreCapableDefect (marginalSnd W) (marginalFst W))
    0 ≤ R - separationRatio P W ∧
      R - separationRatio P W ≤ R - G ∧ R - G ≤ D / shannonEntropy P :=
  operationalSeparationGap_sandwich_verified P W hH
    (kornerMarton1977Achievability_verified W) (kornerMarton1977Achievability_verified (swapBroadcast W))

/-- Theorem 5(2) for the first receiver order. -/
theorem operationalSeparation_eq_superpositionGamma_of_moreCapable_unconditional
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (hm : MoreCapable (marginalFst W) (marginalSnd W)) :
    let G := superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0
    optimalBcTransmissionRatio P W = G ∧ separationRatio P W = G ∧ trivialSeparationRatio P W = G :=
  operationalSeparation_eq_superpositionGamma_of_moreCapable_verified P W hH hm
    (kornerMarton1977Achievability_verified W) (kornerMarton1977Achievability_verified (swapBroadcast W))

/-- Theorem 5(2) for the second receiver order. -/
theorem operationalSeparation_eq_superpositionGamma_of_moreCapable_swap_unconditional
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (hm : MoreCapable (marginalSnd W) (marginalFst W)) :
    let G := superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0
    optimalBcTransmissionRatio P W = G ∧ separationRatio P W = G ∧ trivialSeparationRatio P W = G :=
  operationalSeparation_eq_superpositionGamma_of_moreCapable_swap_verified P W hH hm
    (kornerMarton1977Achievability_verified W) (kornerMarton1977Achievability_verified (swapBroadcast W))

/-- Theorem 5(3), the relative separation bound. -/
theorem relativeSeparationRatio_ge_one_sub_defect_unconditional
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (hR : 0 < optimalBcTransmissionRatio P W) :
    let R := optimalBcTransmissionRatio P W
    let D := min (moreCapableDefect (marginalFst W) (marginalSnd W))
      (moreCapableDefect (marginalSnd W) (marginalFst W))
    1 - D / (R * shannonEntropy P) ≤ separationRatio P W / R :=
  relativeSeparationRatio_ge_one_sub_defect P W hH hR
    (kornerMarton1977Achievability_verified W) (kornerMarton1977Achievability_verified (swapBroadcast W))

end Operational

/-- Theorem 5(4), the asymptotic defect bound for varying finite alphabets. -/
theorem nearExtremal_defect_eventually_ge_unconditional
    {U V X Y₁ Y₂ : ℕ → Type*}
    [∀ m, Fintype (U m)] [∀ m, Fintype (V m)] [∀ m, Fintype (X m)]
    [∀ m, Fintype (Y₁ m)] [∀ m, Fintype (Y₂ m)] [∀ m, DecidableEq (U m)] [∀ m, DecidableEq (V m)]
    [∀ m, Nonempty (U m)] [∀ m, Nonempty (V m)] [∀ m, Nonempty (X m)]
    [∀ m, Nonempty (Y₁ m)] [∀ m, Nonempty (Y₂ m)]
    (P : ∀ m, ProbDist (U m × V m)) (W : ∀ m, BroadcastChannel (X m) (Y₁ m) (Y₂ m))
    (hH : ∀ m, 0 < shannonEntropy (P m)) (hR : ∀ m, optimalBcTransmissionRatio (P m) (W m) = 1)
    (hsep : Tendsto (fun m => separationRatio (P m) (W m)) atTop (𝓝 separationConstant)) :
    ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      ((Real.sqrt 2 - 1) / 2 - η) * shannonEntropy (P m) ≤
        min (moreCapableDefect (marginalFst (W m)) (marginalSnd (W m)))
          (moreCapableDefect (marginalSnd (W m)) (marginalFst (W m))) :=
  nearExtremal_defect_eventually_ge P W hH hR
    (fun m => kornerMarton1977Achievability_verified (W m))
    (fun m => kornerMarton1977Achievability_verified (swapBroadcast (W m))) hsep

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
