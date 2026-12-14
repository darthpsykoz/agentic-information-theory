import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SuperpositionConverse
import InfoTheory.Bridge.WynerZiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Single-letter broadcast information constraints and finite auxiliary reduction. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private theorem compress_positive_weights_step {I X : Type*} [Fintype I] [Fintype X]
    (v : I → Option X → ℝ) (hv : ∀ i, ∑ x : X, v i (some x) = 1)
    (g : I → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hlarge : Fintype.card X + 1 < (Finset.univ.filter fun i => 0 < w i).card) :
    ∃ w' : I → ℝ, (∀ i, 0 ≤ w' i) ∧
      (Finset.univ.filter fun i => 0 < w' i).card < (Finset.univ.filter fun i => 0 < w i).card ∧
      (∀ x, ∑ i, w' i * v i x = ∑ i, w i * v i x) ∧
      (∑ i, w i * g i) ≤ ∑ i, w' i * g i := by
  classical
  let S := Finset.univ.filter fun i => 0 < w i
  have hdep : ¬LinearIndependent ℝ (fun i : S => v i) := by
    intro hi
    have hcard := hi.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hcard
    exact (not_le_of_gt hlarge) hcard
  obtain ⟨d₀, hd₀, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let d (i : I) : ℝ := if h : i ∈ S then d₀ ⟨i,h⟩ else 0
  have hd (x : Option X) : ∑ i, d i * v i x = 0 := by
    have hx := congrFun hd₀ x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [d,hi])]
    rw [Finset.sum_subtype (F := Finset.fintypeCoeSort S) S (fun _ => Iff.rfl)]
    simpa [d] using hx
  have hsign : ∃ D : I → ℝ,
      (∀ i ∉ S, D i = 0) ∧ (∃ i, D i ≠ 0) ∧
      (∀ x, ∑ i, D i * v i x = 0) ∧ (0 ≤ ∑ i, D i * g i) := by
    by_cases hsign : 0 ≤ ∑ i, d i * g i
    · exact ⟨d, fun i hi => by simp [d,hi], ⟨i₀, by simpa [d] using hi₀⟩, hd, hsign⟩
    · refine ⟨fun i => -d i, fun i hi => by simp [d,hi], ⟨i₀, by simpa [d] using hi₀⟩, ?_, ?_⟩
      · intro x
        simp [neg_mul, Finset.sum_neg_distrib, hd]
      · simpa [neg_mul, Finset.sum_neg_distrib] using (le_neg_of_le_neg (by simpa using le_of_not_ge hsign) :
          (0 : ℝ) ≤ -(∑ i, d i * g i))
  obtain ⟨D, hDoutside, ⟨iD, hiD⟩, hDmoment, hDobj⟩ := hsign
  have hDsum : ∑ i, D i = 0 := by
    calc
      _ = ∑ i, D i * ∑ x : X, v i (some x) := by simp_rw [hv, mul_one]
      _ = ∑ x : X, ∑ i, D i * v i (some x) := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = _ := by simp [hDmoment]
  let neg := Finset.univ.filter fun i => D i < 0
  have hneg : neg.Nonempty := by
    by_contra hn
    have hnn (i : I) : 0 ≤ D i := le_of_not_gt fun h => hn ⟨i, by simp [neg,h]⟩
    exact (not_lt_of_ge hDsum.le) (Finset.sum_pos' (fun i _ => hnn i)
      ⟨iD,Finset.mem_univ _,lt_of_le_of_ne (hnn iD) (Ne.symm hiD)⟩)
  obtain ⟨j,hj,hmin⟩ := neg.exists_min_image (fun i => w i / (-D i)) hneg
  have hjneg : D j < 0 := (Finset.mem_filter.mp hj).2
  have hjS : j ∈ S := by by_contra hn; exact hjneg.ne (hDoutside _ hn)
  let t := w j / (-D j)
  have ht : 0 ≤ t := div_nonneg (hw j) (neg_pos.mpr hjneg).le
  let w' (i : I) := w i + t * D i
  have hw' (i : I) : 0 ≤ w' i := by
    by_cases hi : D i < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hi)).mp (hmin i (by simp [neg,hi]))
      change t * (-D i) ≤ w i at h
      dsimp only [w']
      linarith
    · exact add_nonneg (hw i) (mul_nonneg ht (le_of_not_gt hi))
  have hw'j : w' j = 0 := by
    dsimp [w',t]
    field_simp [hjneg.ne]
    ring
  refine ⟨w',hw',Finset.card_lt_card ?_,?_,?_⟩
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro i hi
      by_contra hn
      have hz : w i = 0 := le_antisymm (le_of_not_gt (by simpa [S] using hn)) (hw i)
      have hz' : w' i = 0 := by simp [w',hz,hDoutside i hn]
      exact (Finset.mem_filter.mp hi).2.ne' hz'
    · intro he
      have : j ∈ Finset.univ.filter fun i => 0 < w' i := he.symm ▸ hjS
      exact (Finset.mem_filter.mp this).2.ne' hw'j
  · intro x
    simp [w', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hDmoment]
  · simpa [w', add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] using
      (le_add_of_nonneg_right (mul_nonneg ht hDobj) :
        (∑ i, w i * g i) ≤ (∑ i, w i * g i) + t * ∑ i, D i * g i)

/-- Keep the input coordinates and one scalar moment while improving a second scalar moment.
The remaining nonzero weights have support no larger than the number of input coordinates
plus one. Normalization follows from the input coordinates summing to one. -/
theorem compress_positive_weights {I X : Type*} [Fintype I] [Fintype X]
    (v : I → Option X → ℝ) (hv : ∀ i, ∑ x : X, v i (some x) = 1)
    (g : I → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ w' : I → ℝ, (∀ i, 0 ≤ w' i) ∧
      (Finset.univ.filter fun i => 0 < w' i).card ≤ Fintype.card X + 1 ∧
      (∀ x, ∑ i, w' i * v i x = ∑ i, w i * v i x) ∧
      (∑ i, w i * g i) ≤ ∑ i, w' i * g i := by
  classical
  generalize hs : (Finset.univ.filter fun i => 0 < w i).card = m
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    by_cases hsmall : m ≤ Fintype.card X + 1
    · exact ⟨w,hw,hs.le.trans hsmall,fun _ => rfl,le_rfl⟩
    · obtain ⟨w₀,hw₀,hs₀,hv₀,hg₀⟩ := compress_positive_weights_step v hv g w hw
        (hs.symm ▸ lt_of_not_ge hsmall)
      obtain ⟨w',hw',hs',hv',hg'⟩ := ih _ (hs₀.trans_eq hs) w₀ hw₀ rfl
      exact ⟨w',hw',hs',fun x => (hv' x).trans (hv₀ x),hg₀.trans hg'⟩

private def distributionChannel {A B : Type*} [Fintype A] [Fintype B]
    (P : A → ProbDist B) : DMC A B where
  trans := fun a b => (P a).pmf b
  nonneg := fun a => (P a).nonneg
  sum_one := fun a => (P a).sum_one

private theorem distributionChannel_joint_map {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : ProbDist A) (R : A → ProbDist B) (f : B → C) :
    ((distributionChannel R).joint p).map (fun z => (z.1,f z.2)) =
      (distributionChannel (fun a => (R a).map f)).joint p := by
  apply probDist_eq_of_pmf
  rintro ⟨a,c⟩
  simp only [ProbDist.map, DMC.joint, distributionChannel]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.mul_sum]
    simp only [Prod.mk.injEq, true_and, mul_ite, mul_zero]
  · intro x _ hx
    simp [hx]
  · simp

private theorem distributionChannel_joint_snd {A B : Type*} [Fintype A] [Fintype B]
    (p : ProbDist A) (R : A → ProbDist B) :
    ((distributionChannel R).joint p).snd = mixtureDist p R := by
  apply probDist_eq_of_pmf
  intro b
  rfl

private theorem distributionChannel_joint_shannonEntropy {A B : Type*} [Fintype A] [Fintype B]
    (p : ProbDist A) (R : A → ProbDist B) :
    shannonEntropy ((distributionChannel R).joint p) =
      shannonEntropy p + ∑ a : A, p.pmf a * shannonEntropy (R a) :=
  dmc_joint_shannonEntropy _ _

private theorem auxiliaryJoint_eq_slices {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist A) (R : A → ProbDist X) :
    ((dmcPrecomp W Prod.snd).joint ((distributionChannel R).joint p)).map
      (Equiv.prodAssoc A X Y) = (distributionChannel (fun a => W.joint (R a))).joint p := by
  apply probDist_eq_of_pmf
  intro z
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single ((Equiv.prodAssoc A X Y).symm z)]
  · simp only [Equiv.apply_symm_apply, ite_true, DMC.joint, distributionChannel, dmcPrecomp]
    change (p.pmf z.1 * (R z.1).pmf z.2.1) * W.trans z.2.1 z.2.2 =
      p.pmf z.1 * ((R z.1).pmf z.2.1 * W.trans z.2.1 z.2.2)
    exact mul_assoc _ _ _
  · intro u _ hu
    exact ite_eq_right (fun h => hu ((Equiv.eq_symm_apply _).mpr h))
  · simp

private theorem auxiliary_slice_mutualInfo {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist A) (R : A → ProbDist X) :
    mutualInfo (((dmcPrecomp W Prod.snd).joint ((distributionChannel R).joint p)).map
      (fun z => (z.1.1,z.2))) =
        shannonEntropy ((W.joint (mixtureDist p R)).snd) -
          ∑ a : A, p.pmf a * shannonEntropy (W.joint (R a)).snd := by
  let J := (dmcPrecomp W Prod.snd).joint ((distributionChannel R).joint p)
  let K := J.map (fun z => (z.1.1,z.2))
  have hK : K = (distributionChannel (fun a => (W.joint (R a)).snd)).joint p := by
    calc
      _ = (J.map (Equiv.prodAssoc A X Y)).map (fun z => (z.1,z.2.2)) := by
        rw [map_comp_eq]; rfl
      _ = _ := by rw [auxiliaryJoint_eq_slices, distributionChannel_joint_map]
                  simp_rw [map_snd_eq_snd]
  have hY : K.snd = (W.joint (mixtureDist p R)).snd := by
    rw [← map_snd_eq_snd]
    dsimp only [K]
    rw [map_comp_eq]
    change J.map Prod.snd = _
    rw [map_snd_eq_snd]
    apply probDist_eq_of_pmf
    intro y
    change (∑ z : A × X, (p.pmf z.1 * (R z.1).pmf z.2) * W.trans z.2 y) =
      ∑ x : X, (∑ a : A, p.pmf a * (R a).pmf x) * W.trans x y
    rw [Fintype.sum_prod_type_right]
    simp_rw [Finset.sum_mul]
  change mutualInfo K = _
  unfold mutualInfo
  rw [hY, hK, dmc_joint_fst, distributionChannel_joint_shannonEntropy]
  ring

private theorem auxiliary_slice_condMutualInfo {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist A) (R : A → ProbDist X) :
    condMutualInfo (((dmcPrecomp W Prod.snd).joint ((distributionChannel R).joint p)).map
      (fun z => (z.1.2,z.2,z.1.1))) =
        ∑ a : A, p.pmf a * W.mutualInfo (R a) := by
  let J := (dmcPrecomp W Prod.snd).joint ((distributionChannel R).joint p)
  let L := J.map (Equiv.prodAssoc A X Y)
  let K := J.map (fun z => (z.1.2,z.2,z.1.1))
  have hL : L = (distributionChannel (fun a => W.joint (R a))).joint p :=
    auxiliaryJoint_eq_slices W p R
  let e : (A × X × Y) ≃ X × Y × A :=
    (Equiv.prodComm A (X × Y)).trans (Equiv.prodAssoc X Y A)
  have hK : K = L.map e := by
    dsimp only [K,L]
    rw [map_comp_eq]; rfl
  have hX : K.map (fun z => (z.1,z.2.2)) =
      ((distributionChannel R).joint p).map Prod.swap := by
    dsimp only [K]
    rw [map_comp_eq]
    change J.map (Prod.swap ∘ Prod.fst) = _
    rw [← map_comp_eq, map_fst_eq_fst, dmc_joint_fst]
  have hY : K.map (fun z => (z.2.1,z.2.2)) =
      ((distributionChannel (fun a => (W.joint (R a)).snd)).joint p).map Prod.swap := by
    rw [hK, map_comp_eq, hL]
    change (((distributionChannel (fun a => W.joint (R a))).joint p).map
      ((Prod.swap : A × Y → Y × A) ∘ fun z => (z.1,z.2.2))) = _
    rw [← map_comp_eq, distributionChannel_joint_map]
    simp_rw [map_snd_eq_snd]
  have hA : K.map (fun z => z.2.2) = p := by
    rw [hK, map_comp_eq, hL]
    change (((distributionChannel (fun a => W.joint (R a))).joint p).map Prod.fst) = _
    rw [map_fst_eq_fst, dmc_joint_fst]
  change condMutualInfo K = _
  unfold condMutualInfo
  rw [hX,hY,hA]
  dsimp only
  rw [shannonEntropy_swap,shannonEntropy_swap,hK,shannonEntropy_map_equiv,hL]
  simp_rw [distributionChannel_joint_shannonEntropy, DMC.mutualInfo, mutualInfo, dmc_joint_fst,
    mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

section Broadcast

variable {A X Y₁ Y₂ : Type*} [Fintype A] [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- The weak receiver's common information with the auxiliary in the Γ functional. -/
noncomputable def superpositionCommonInfo (W : BroadcastChannel X Y₁ Y₂) (Q : ProbDist (A × X)) : ℝ :=
  mutualInfo ((bcAuxJoint W Q).map (fun z => (z.1.1,z.2.2)))

/-- The strong receiver's conditional input information in the Γ functional. -/
noncomputable def superpositionPrivateInfo (W : BroadcastChannel X Y₁ Y₂) (Q : ProbDist (A × X)) : ℝ :=
  condMutualInfo ((bcAuxJoint W Q).map (fun z => (z.1.2,z.2.1,z.1.1)))

private theorem superpositionCommonInfo_eq_moment (W : BroadcastChannel X Y₁ Y₂)
    (p : ProbDist A) (R : A → ProbDist X) :
    superpositionCommonInfo W ((distributionChannel R).joint p) =
      shannonEntropy (((marginalSnd W).joint (mixtureDist p R)).snd) -
        ∑ a : A, p.pmf a * shannonEntropy ((marginalSnd W).joint (R a)).snd := by
  let Q := (distributionChannel R).joint p
  let J := bcAuxJoint W Q
  unfold superpositionCommonInfo
  change mutualInfo (J.map (fun z => (z.1.1,z.2.2))) = _
  have hJ := InfoTheory.Known.Certificates.BroadcastChannel.joint_map_snd_eq W Q Prod.snd J (fun _ => rfl)
  rw [show J.map (fun z => (z.1.1,z.2.2)) =
    (J.map (fun z => (z.1,z.2.2))).map (fun z => (z.1.1,z.2)) by rw [map_comp_eq]; rfl, hJ]
  exact auxiliary_slice_mutualInfo (marginalSnd W) p R

private theorem superpositionPrivateInfo_eq_moment (W : BroadcastChannel X Y₁ Y₂)
    (p : ProbDist A) (R : A → ProbDist X) :
    superpositionPrivateInfo W ((distributionChannel R).joint p) =
      ∑ a : A, p.pmf a * (marginalFst W).mutualInfo (R a) := by
  let Q := (distributionChannel R).joint p
  let J := bcAuxJoint W Q
  unfold superpositionPrivateInfo
  change condMutualInfo (J.map (fun z => (z.1.2,z.2.1,z.1.1))) = _
  have hJ := InfoTheory.Known.Certificates.BroadcastChannel.joint_map_fst_eq W Q Prod.snd J (fun _ => rfl)
  rw [show J.map (fun z => (z.1.2,z.2.1,z.1.1)) =
    (J.map (fun z => (z.1,z.2.1))).map (fun z => (z.1.2,z.2,z.1.1)) by rw [map_comp_eq]; rfl, hJ]
  exact auxiliary_slice_condMutualInfo (marginalFst W) p R

private theorem extend_auxiliary_weights (p : ProbDist A) (R : A → ProbDist X)
    (v : A → Option X → ℝ) (hv : ∀ a x, v a (some x) = (R a).pmf x) (g : A → ℝ) :
    ∃ p' : ProbDist (Fin (Fintype.card X + 1)),
      ∃ a' : Fin (Fintype.card X + 1) → A,
      (∀ x, ∑ j, p'.pmf j * v (a' j) x = ∑ a, p.pmf a * v a x) ∧
        (∑ a, p.pmf a * g a) ≤ ∑ j, p'.pmf j * g (a' j) := by
  classical
  have hvsum (a : A) : ∑ x : X, v a (some x) = 1 := by simp [hv,(R a).sum_one]
  obtain ⟨w,hw,hcard,hmom,hg⟩ := compress_positive_weights v hvsum g p.pmf p.nonneg
  have hsum : ∑ a, w a = 1 := by
    calc
      _ = ∑ a, w a * ∑ x : X, v a (some x) := by simp_rw [hvsum,mul_one]
      _ = ∑ x : X, ∑ a, w a * v a (some x) := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ a, p.pmf a * ∑ x : X, v a (some x) := by
        simp_rw [hmom,Finset.mul_sum]; exact Finset.sum_comm
      _ = _ := by simp [hvsum,p.sum_one]
  let S := Finset.univ.filter fun a => 0 < w a
  have hok {a : A} (h : a ∉ S) : w a = 0 :=
    le_antisymm (le_of_not_gt (by simpa [S] using h)) (hw a)
  have hsumS (f : A → ℝ) : (∑ a : S, w a * f a) = ∑ a : A, w a * f a := by
    rw [← Finset.sum_subtype (F := Finset.fintypeCoeSort S) S (fun _ => Iff.rfl)
      (fun a => w a * f a)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => by simp [hok ha])
  let q : ProbDist S :=
    ⟨fun a => w a, fun a => hw a, by have hs := hsumS (fun _ => 1); simp only [mul_one] at hs; exact hs.trans hsum⟩
  have hS : Fintype.card S ≤ Fintype.card X + 1 := by rwa [Fintype.card_coe]
  let e : S ↪ Fin (Fintype.card X + 1) :=
    (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hS)
  have hne : Nonempty A := by
    classical
    by_contra hn
    have : IsEmpty A := not_nonempty_iff.mp hn
    simpa using p.sum_one
  let a' := Function.extend e (fun a : S => (a : A)) (fun _ => hne.some)
  have ha' (a : S) : a' (e a) = a := Function.Injective.extend_apply e.injective _ _ _
  refine ⟨q.map e,a',?_,?_⟩
  · intro x
    rw [← sum_pmf_mul_comp]
    simp only [ha']
    exact (hsumS (fun a => v a x)).trans (hmom x)
  · rw [← sum_pmf_mul_comp]
    simp only [ha']
    exact hg.trans_eq (hsumS g).symm

/-- An auxiliary of size |X| + 1 preserves the input and common information
and can only increase the conditional information at receiver 1. -/
theorem superposition_auxiliary_cardinality (W : BroadcastChannel X Y₁ Y₂) (Q : ProbDist (A × X)) :
    ∃ Q' : ProbDist (Fin (Fintype.card X + 1) × X),
      Q'.snd = Q.snd ∧ superpositionCommonInfo W Q' = superpositionCommonInfo W Q ∧
        superpositionPrivateInfo W Q ≤ superpositionPrivateInfo W Q' := by
  let p := Q.fst
  let R (a : A) := dmcRow (condChannelOfJoint Q) a
  have hQ : (distributionChannel R).joint p = Q := by
    apply probDist_eq_of_pmf
    rintro ⟨a,x⟩
    exact condChannelOfJoint_mul Q a x
  let v (a : A) (x : Option X) : ℝ := x.elim
    (shannonEntropy ((marginalSnd W).joint (R a)).snd) (R a).pmf
  let g (a : A) := (marginalFst W).mutualInfo (R a)
  obtain ⟨p',a',hMom,hObj⟩ := extend_auxiliary_weights p R v (fun _ _ => rfl) g
  let Q' := (distributionChannel (R ∘ a')).joint p'
  have hInput : mixtureDist p' (R ∘ a') = mixtureDist p R :=
    probDist_eq_of_pmf fun x => hMom (some x)
  refine ⟨Q',?_,?_,?_⟩
  · rw [← hQ]
    exact (distributionChannel_joint_snd p' _).trans
      (hInput.trans (distributionChannel_joint_snd p R).symm)
  · change superpositionCommonInfo W ((distributionChannel (R ∘ a')).joint p') =
      superpositionCommonInfo W Q
    rw [← hQ, superpositionCommonInfo_eq_moment, superpositionCommonInfo_eq_moment, hInput]
    rw [show (∑ j, p'.pmf j * shannonEntropy
        ((marginalSnd W).joint ((R ∘ a') j)).snd) =
        ∑ a, p.pmf a * shannonEntropy ((marginalSnd W).joint (R a)).snd from hMom none]
  · change superpositionPrivateInfo W Q ≤
      superpositionPrivateInfo W ((distributionChannel (R ∘ a')).joint p')
    rw [← hQ, superpositionPrivateInfo_eq_moment, superpositionPrivateInfo_eq_moment]
    exact hObj

end Broadcast

private theorem mixture_output {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist I) (R : I → ProbDist X) :
    (W.joint (mixtureDist p R)).snd = mixtureDist p (fun i => (W.joint (R i)).snd) := by
  apply probDist_eq_of_pmf
  intro y
  change (∑ x : X, (∑ i : I, p.pmf i * (R i).pmf x) * W.trans x y) =
    ∑ i : I, p.pmf i * ∑ x : X, (R i).pmf x * W.trans x y
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem entropy_mixture_ge {I Y : Type*} [Fintype I] [Fintype Y]
    (p : ProbDist I) (T : I → ProbDist Y) :
    (∑ i : I, p.pmf i * shannonEntropy (T i)) ≤ shannonEntropy (mixtureDist p T) := by
  let J := (distributionChannel T).joint p
  have h := condEntropy_le_shannonEntropy (J.map Prod.swap)
  rw [condEntropy, snd_map_swap, fst_map_swap, shannonEntropy_swap] at h
  change shannonEntropy ((distributionChannel T).joint p) -
    shannonEntropy ((distributionChannel T).joint p).fst ≤
    shannonEntropy ((distributionChannel T).joint p).snd at h
  rw [distributionChannel_joint_shannonEntropy, dmc_joint_fst, add_sub_cancel_left,
    distributionChannel_joint_snd] at h
  exact h

private theorem mutualInfo_channel_eq_entropy_sub {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist X) :
    W.mutualInfo p = shannonEntropy (W.joint p).snd -
      ∑ x, p.pmf x * shannonEntropy (dmcRow W x) := by
  rw [DMC.mutualInfo, mutualInfo, dmc_joint_fst, dmc_joint_shannonEntropy]
  ring

private theorem mutualInfo_input_mixture_ge {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    (W : DMC X Y) (r : ProbDist I) (Q : I → ProbDist X) :
    (∑ i : I, r.pmf i * W.mutualInfo (Q i)) ≤ W.mutualInfo (mixtureDist r Q) := by
  have h := entropy_mixture_ge r (fun i => (W.joint (Q i)).snd)
  have hc : (∑ x : X, (mixtureDist r Q).pmf x * shannonEntropy (dmcRow W x)) =
      ∑ i : I, r.pmf i * ∑ x : X, (Q i).pmf x * shannonEntropy (dmcRow W x) := by
    simp only [mixtureDist]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simp_rw [mutualInfo_channel_eq_entropy_sub]
  rw [hc,mixture_output]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith only [h]

section TimeShare

variable {I X Y₁ Y₂ : Type*} [Fintype I] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable {A : I → Type*} [∀ i, Fintype (A i)]

private def timeShareWeights (r : ProbDist I) (p : ∀ i, ProbDist (A i)) : ProbDist (Sigma A) where
  pmf := fun a => r.pmf a.1 * (p a.1).pmf a.2
  nonneg := fun a => mul_nonneg (r.nonneg a.1) ((p a.1).nonneg a.2)
  sum_one := by
    rw [Fintype.sum_sigma' (fun i a => r.pmf i * (p i).pmf a)]
    simp_rw [← Finset.mul_sum, (p _).sum_one, mul_one]
    exact r.sum_one

private theorem sum_timeShareWeights (r : ProbDist I) (p : ∀ i, ProbDist (A i)) (f : Sigma A → ℝ) :
    (∑ a : Sigma A, (timeShareWeights r p).pmf a * f a) =
      ∑ i : I, r.pmf i * ∑ a : A i, (p i).pmf a * f ⟨i,a⟩ := by
  change (∑ a : Sigma A, (r.pmf a.1 * (p a.1).pmf a.2) * f a) = _
  rw [Fintype.sum_sigma' (fun i a => (r.pmf i * (p i).pmf a) * f ⟨i,a⟩)]
  simp_rw [Finset.mul_sum, mul_assoc]

/-- With the index retained in the auxiliary, arbitrary time sharing increases common
information and input information and averages the conditional information exactly. -/
theorem superposition_timeShare (W : BroadcastChannel X Y₁ Y₂) (r : ProbDist I)
    (Q : ∀ i, ProbDist (A i × X)) :
    ∃ Q' : ProbDist (Sigma A × X),
      Q'.snd = mixtureDist r (fun i => (Q i).snd) ∧
      (∑ i : I, r.pmf i * superpositionCommonInfo W (Q i)) ≤ superpositionCommonInfo W Q' ∧
      (∑ i : I, r.pmf i * superpositionPrivateInfo W (Q i)) = superpositionPrivateInfo W Q' ∧
      (∑ i : I, r.pmf i * (marginalFst W).mutualInfo (Q i).snd) ≤
        (marginalFst W).mutualInfo Q'.snd := by
  let p (i : I) := (Q i).fst
  let R (i : I) (a : A i) := dmcRow (condChannelOfJoint (Q i)) a
  have hQ (i : I) : (distributionChannel (R i)).joint (p i) = Q i := by
    apply probDist_eq_of_pmf
    rintro ⟨a,x⟩
    exact condChannelOfJoint_mul (Q i) a x
  have hInput (i : I) : mixtureDist (p i) (R i) = (Q i).snd :=
    (distributionChannel_joint_snd (p i) (R i)).symm.trans (congrArg ProbDist.snd (hQ i))
  let p' := timeShareWeights r p
  let R' (a : Sigma A) := R a.1 a.2
  let Q' := (distributionChannel R').joint p'
  have hmix : mixtureDist p' R' = mixtureDist r (fun i : I => (Q i).snd) := by
    apply probDist_eq_of_pmf
    intro x
    change (∑ a : Sigma A, (timeShareWeights r p).pmf a * (R' a).pmf x) =
      ∑ i : I, r.pmf i * (Q i).snd.pmf x
    rw [sum_timeShareWeights]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun q : ProbDist X => r.pmf i * q.pmf x) (hInput i)
  have hfinal : Q'.snd = mixtureDist r (fun i : I => (Q i).snd) :=
    (distributionChannel_joint_snd p' R').trans hmix
  refine ⟨Q',hfinal,?_,?_,?_⟩
  · let V := marginalSnd W
    have h (i : I) : superpositionCommonInfo W (Q i) =
        shannonEntropy (V.joint (Q i).snd).snd -
          ∑ a : A i, (p i).pmf a * shannonEntropy (V.joint (R i a)).snd := by
      conv_lhs => rw [← hQ i, superpositionCommonInfo_eq_moment]
      rw [hInput]
    simp_rw [h,mul_sub,Finset.sum_sub_distrib]
    change _ ≤ superpositionCommonInfo W ((distributionChannel R').joint p')
    rw [superpositionCommonInfo_eq_moment,hmix,sum_timeShareWeights,mixture_output]
    exact sub_le_sub_right (entropy_mixture_ge r (fun i => (V.joint (Q i).snd).snd)) _
  · have h (i : I) : superpositionPrivateInfo W (Q i) =
        ∑ a : A i, (p i).pmf a * (marginalFst W).mutualInfo (R i a) := by
      rw [← hQ i, superpositionPrivateInfo_eq_moment]
    simp_rw [h]
    change _ = superpositionPrivateInfo W ((distributionChannel R').joint p')
    rw [superpositionPrivateInfo_eq_moment,sum_timeShareWeights]
  · rw [hfinal]
    exact mutualInfo_input_mixture_ge _ _ _

/-- Time sharing and the finite reduction combined. The three bounds apply to
the same auxiliary of size at most |X| + 1. -/
theorem superposition_timeShare_cardinality (W : BroadcastChannel X Y₁ Y₂) (r : ProbDist I)
    (Q : ∀ i, ProbDist (A i × X)) :
    ∃ Q' : ProbDist (Fin (Fintype.card X + 1) × X),
      (∑ i : I, r.pmf i * superpositionCommonInfo W (Q i)) ≤ superpositionCommonInfo W Q' ∧
      (∑ i : I, r.pmf i * superpositionPrivateInfo W (Q i)) ≤ superpositionPrivateInfo W Q' ∧
      (∑ i : I, r.pmf i * (marginalFst W).mutualInfo (Q i).snd) ≤
        (marginalFst W).mutualInfo Q'.snd := by
  obtain ⟨R,_,hc,hp,hi⟩ := superposition_timeShare W r Q
  obtain ⟨R',hm,hc',hp'⟩ := superposition_auxiliary_cardinality W R
  refine ⟨R',hc.trans_eq hc'.symm,hp.le.trans hp',?_⟩
  rwa [hm]

end TimeShare

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
