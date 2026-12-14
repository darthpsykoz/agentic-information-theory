import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.MoreCapableDefect
import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Phi

/-! The memoryless more-capable comparison, with an additive one-letter defect. -/

open InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

variable {A B Y Y' Z Z' : Type*}
  [Fintype A] [Fintype B] [Fintype Y] [Fintype Y'] [Fintype Z] [Fintype Z']

private theorem pmf_ext {T : Type*} [Fintype T] {P Q : ProbDist T}
    (h : ∀ t, P.pmf t = Q.pmf t) : P = Q := by
  cases P
  cases Q
  congr
  funext t
  exact h t

private def parallel (W : DMC A Y) (V : DMC B Z) : DMC (A × B) (Y × Z) where
  trans x o := W.trans x.1 o.1 * V.trans x.2 o.2
  nonneg x o := mul_nonneg (W.nonneg x.1 o.1) (V.nonneg x.2 o.2)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, V.sum_one, mul_one, W.sum_one]

private theorem mutualInfo_output_sub_row (W : DMC A Y) (P : ProbDist A) :
    W.mutualInfo P = shannonEntropy (W.joint P).snd -
      ∑ a, P.pmf a * shannonEntropy (dmcRow W a) := by
  unfold DMC.mutualInfo mutualInfo
  rw [dmc_joint_fst, dmc_joint_shannonEntropy]
  ring

/-- The joint law of the unchanged output and the input at the first channel. -/
private def sideInformation (P : ProbDist (A × B)) (V : DMC B Z) : ProbDist (A × Z) where
  pmf p := ∑ b, P.pmf (p.1, b) * V.trans b p.2
  nonneg p := Finset.sum_nonneg fun b _ => mul_nonneg (P.nonneg _) (V.nonneg b _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Z)), ← Finset.mul_sum,
      V.sum_one, mul_one]
    exact (Fintype.sum_prod_type _).symm.trans P.sum_one

private noncomputable def posterior (Q : ProbDist (A × Z)) (z : Z) : ProbDist A :=
  if h : 0 < Q.snd.pmf z then
    { pmf := fun a => Q.pmf (a, z) / Q.snd.pmf z
      nonneg := fun a => div_nonneg (Q.nonneg _) h.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  else Q.fst

private theorem posterior_mass (Q : ProbDist (A × Z)) (a : A) (z : Z) :
    Q.snd.pmf z * (posterior Q z).pmf a = Q.pmf (a, z) := by
  by_cases h : 0 < Q.snd.pmf z
  · simp only [posterior, h, ↓reduceDIte]
    field_simp
  · have hz : Q.snd.pmf z = 0 := le_antisymm (not_lt.mp h) (Q.snd.nonneg z)
    have ha : Q.pmf (a, z) ≤ Q.snd.pmf z :=
      Finset.single_le_sum (fun a' _ => Q.nonneg (a', z)) (Finset.mem_univ a)
    have : Q.pmf (a, z) = 0 := le_antisymm (ha.trans hz.le) (Q.nonneg _)
    simp [hz, this]

private noncomputable def posteriorOutput (Q : ProbDist (A × Z)) (W : DMC A Y) : DMC Z Y where
  trans z := ((W.joint (posterior Q z)).snd).pmf
  nonneg z := ((W.joint (posterior Q z)).snd).nonneg
  sum_one z := ((W.joint (posterior Q z)).snd).sum_one

private theorem pmf_map_equiv {T S : Type*} [Fintype T] [Fintype S] (e : T ≃ S)
    (P : ProbDist T) (s : S) : (P.map e).pmf s = P.pmf (e.symm s) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (e.symm s)]
  · simp
  · intro t _ h
    have hn : e t ≠ s := fun ht => h (e.eq_symm_apply.mpr ht)
    simp [hn]
  · simp

private theorem side_output (W : DMC A Y) (V : DMC B Z) (P : ProbDist (A × B)) :
    (((parallel W V).joint P).snd.map Prod.swap) =
      (posteriorOutput (sideInformation P V) W).joint (sideInformation P V).snd := by
  apply pmf_ext
  rintro ⟨z, y⟩
  change (((parallel W V).joint P).snd.map (Equiv.prodComm Y Z)).pmf (z, y) = _
  rw [pmf_map_equiv]
  change (∑ x : A × B, P.pmf x * (W.trans x.1 y * V.trans x.2 z)) =
    (sideInformation P V).snd.pmf z *
      ∑ a : A, (posterior (sideInformation P V) z).pmf a * W.trans a y
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, posterior_mass]
  change (∑ b, P.pmf (a, b) * (W.trans a y * V.trans b z)) =
    (∑ b, P.pmf (a, b) * V.trans b z) * W.trans a y
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem average_posterior (P : ProbDist (A × B)) (V : DMC B Z) (f : A → ℝ) :
    ∑ z, (sideInformation P V).snd.pmf z * ∑ a, (posterior (sideInformation P V) z).pmf a * f a =
      ∑ x : A × B, P.pmf x * f x.1 := by
  simp_rw [Finset.mul_sum, ← mul_assoc, posterior_mass]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (∑ z, (∑ b, P.pmf (a, b) * V.trans b z) * f a) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [mul_right_comm (P.pmf (a, b)), ← Finset.mul_sum]
  rw [V.sum_one, mul_one]

private theorem parallel_mutualInfo (W : DMC A Y) (V : DMC B Z) (P : ProbDist (A × B)) :
    (parallel W V).mutualInfo P =
      shannonEntropy (sideInformation P V).snd -
      (∑ x : A × B, P.pmf x * shannonEntropy (dmcRow V x.2)) +
      ∑ z, (sideInformation P V).snd.pmf z * W.mutualInfo (posterior (sideInformation P V) z) := by
  rw [mutualInfo_output_sub_row, ← shannonEntropy_swap ((parallel W V).joint P).snd,
    side_output, dmc_joint_shannonEntropy]
  have hrow (x : A × B) :
      shannonEntropy (dmcRow (parallel W V) x) =
        shannonEntropy (dmcRow W x.1) + shannonEntropy (dmcRow V x.2) := by
    exact shannonEntropy_prod (dmcRow W x.1) (dmcRow V x.2)
  simp_rw [hrow, mul_add, Finset.sum_add_distrib, mutualInfo_output_sub_row W, mul_sub,
    Finset.sum_sub_distrib]
  rw [average_posterior]
  change _ + (∑ z, (sideInformation P V).snd.pmf z *
    shannonEntropy ((W.joint (posterior (sideInformation P V) z)).snd)) - _ = _
  ring

private theorem parallel_compare_left (W : DMC A Y) (W' : DMC A Y') (V : DMC B Z)
    (P : ProbDist (A × B)) {η : ℝ} (h : ∀ Q, W'.mutualInfo Q ≤ W.mutualInfo Q + η) :
    (parallel W' V).mutualInfo P ≤ (parallel W V).mutualInfo P + η := by
  rw [parallel_mutualInfo, parallel_mutualInfo, add_assoc]
  apply add_le_add_right
  calc
    _ ≤ ∑ z, (sideInformation P V).snd.pmf z * (W.mutualInfo (posterior (sideInformation P V) z) + η) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h _) ((sideInformation P V).snd.nonneg z)
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul]

private theorem mutualInfo_transport {A' Y₀ : Type*} [Fintype A'] [Fintype Y₀]
    (W : DMC A Y) (W' : DMC A' Y₀) (P : ProbDist A)
    (e : A ≃ A') (f : Y ≃ Y₀) (h : ∀ a y, W'.trans (e a) (f y) = W.trans a y) :
    W'.mutualInfo (P.map e) = W.mutualInfo P := by
  have hjoint : W'.joint (P.map e) = (W.joint P).map (Equiv.prodCongr e f) := by
    apply pmf_ext
    rintro ⟨a, y⟩
    rw [pmf_map_equiv]
    change (P.map e).pmf a * W'.trans a y = P.pmf (e.symm a) * W.trans (e.symm a) (f.symm y)
    rw [pmf_map_equiv]
    simpa using congrArg (fun t => P.pmf (e.symm a) * t) (h (e.symm a) (f.symm y))
  have hout : (W'.joint (P.map e)).snd = (W.joint P).snd.map f := by
    apply pmf_ext
    intro y
    rw [pmf_map_equiv]
    change (∑ a : A', (W'.joint (P.map e)).pmf (a, y)) =
      ∑ a : A, (W.joint P).pmf (a, f.symm y)
    rw [hjoint]
    simp_rw [pmf_map_equiv]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  unfold DMC.mutualInfo mutualInfo
  rw [dmc_joint_fst, dmc_joint_fst, hout, hjoint, shannonEntropy_map_equiv,
    shannonEntropy_map_equiv, shannonEntropy_map_equiv]

private theorem parallel_swap (W : DMC A Y) (V : DMC B Z) (P : ProbDist (A × B)) :
    (parallel V W).mutualInfo (P.map (Equiv.prodComm A B)) = (parallel W V).mutualInfo P :=
  mutualInfo_transport _ _ _ (Equiv.prodComm A B) (Equiv.prodComm Y Z) (fun _ _ => mul_comm _ _)

private theorem parallel_compare_right (W : DMC A Y) (V : DMC B Z) (V' : DMC B Z')
    (P : ProbDist (A × B)) {η : ℝ} (h : ∀ Q, V'.mutualInfo Q ≤ V.mutualInfo Q + η) :
    (parallel W V').mutualInfo P ≤ (parallel W V).mutualInfo P + η := by
  simpa only [parallel_swap] using parallel_compare_left V V' W (P.map (Equiv.prodComm A B)) h

private def splitHead (T : Type*) (n : ℕ) : (Fin (n + 1) → T) ≃ (T × (Fin n → T)) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by simp
  right_inv p := by simp

private theorem power_mutualInfo_split (W : DMC A Y) (n : ℕ) (P : ProbDist (Fin (n + 1) → A)) :
    (parallel W (W.power n)).mutualInfo (P.map (splitHead A n)) = (W.power (n + 1)).mutualInfo P := by
  apply mutualInfo_transport _ _ _ (splitHead A n) (splitHead Y n)
  intro x y
  exact (Fin.prod_univ_succ (fun i : Fin (n + 1) => W.trans (x i) (y i))).symm

private theorem mutualInfo_power_zero (W : DMC A Y) (P : ProbDist (Fin 0 → A)) :
    (W.power 0).mutualInfo P = 0 := by
  unfold DMC.mutualInfo mutualInfo
  rw [shannonEntropy_eq_zero_of_card_le_one, shannonEntropy_eq_zero_of_card_le_one,
    shannonEntropy_eq_zero_of_card_le_one] <;> simp [Fintype.card_prod]

/-- A uniform one-letter mutual-information defect tensorizes linearly for the actual
memoryless channels, with no independence assumption on the input coordinates. -/
theorem moreCapable_additive_power (W₁ : DMC A Y) (W₂ : DMC A Y')
    {η : ℝ} (h : ∀ P, W₂.mutualInfo P ≤ W₁.mutualInfo P + η)
    (n : ℕ) (P : ProbDist (Fin n → A)) :
    (W₂.power n).mutualInfo P ≤ (W₁.power n).mutualInfo P + n * η := by
  induction n with
  | zero => simp only [mutualInfo_power_zero, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ n ih =>
    let Q := P.map (splitHead A n)
    rw [← power_mutualInfo_split W₁, ← power_mutualInfo_split W₂]
    have hr := parallel_compare_right W₂ (W₁.power n) (W₂.power n) Q ih
    have hl := parallel_compare_left W₁ W₂ (W₁.power n) Q h
    simp only [Nat.cast_succ]
    linarith

/-- The manuscript's more-capable comparison is preserved by every memoryless blocklength. -/
theorem moreCapable_power (W₁ : DMC A Y) (W₂ : DMC A Y') (h : MoreCapable W₁ W₂)
    (n : ℕ) : MoreCapable (W₁.power n) (W₂.power n) := by
  intro P
  have h' := moreCapable_additive_power W₁ W₂ (η := 0) (fun Q => by simpa using h Q) n P
  simpa using h'

private def sideExchange : ((A × Z) × Y) ≃ (A × Y × Z) :=
  (Equiv.prodAssoc A Z Y).trans (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm Z Y))

/-- The law of `(X, Y, U)` when `(X, U)` has law `P` and the channel generates
`Y` from `X` conditionally independently of `U`. -/
noncomputable def channelJointWithSide (W : DMC A Y) (P : ProbDist (A × Z)) :
    ProbDist (A × Y × Z) :=
  ((dmcPrecomp W Prod.fst).joint P).map sideExchange

theorem channelJointWithSide_pmf (W : DMC A Y) (P : ProbDist (A × Z)) (x : A) (y : Y) (u : Z) :
    (channelJointWithSide W P).pmf (x, y, u) = P.pmf (x, u) * W.trans x y := by
  rw [channelJointWithSide, pmf_map_equiv]
  rfl

private theorem map_fst_eq {T S : Type*} [Fintype T] [Fintype S] (P : ProbDist (T × S)) :
    P.map Prod.fst = P.fst := by
  classical
  apply pmf_ext
  intro t
  change (∑ q : T × S, if q.1 = t then P.pmf q else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp [ProbDist.fst]
  · intro q _ h
    simp [h]
  · simp

private theorem map_snd_eq {T S : Type*} [Fintype T] [Fintype S] (P : ProbDist (T × S)) :
    P.map Prod.snd = P.snd := by
  rw [← fst_map_swap, ← map_fst_eq, map_comp_eq]
  rfl

private theorem jointSide_marginal_input (W : DMC A Y) (P : ProbDist (A × Z)) :
    (channelJointWithSide W P).map (fun t => (t.1, t.2.2)) = P := by
  rw [channelJointWithSide, map_comp_eq]
  change ((dmcPrecomp W Prod.fst).joint P).map Prod.fst = P
  rw [map_fst_eq, dmc_joint_fst]

private theorem jointSide_marginal_output (W : DMC A Y) (P : ProbDist (A × Z)) :
    (channelJointWithSide W P).map Prod.snd =
      ((posteriorOutput P W).joint P.snd).map (Equiv.prodComm Z Y) := by
  apply pmf_ext
  rintro ⟨y, z⟩
  rw [map_snd_eq, pmf_map_equiv]
  change (∑ a, (channelJointWithSide W P).pmf (a, y, z)) =
    P.snd.pmf z * ∑ a, (posterior P z).pmf a * W.trans a y
  simp_rw [channelJointWithSide_pmf, Finset.mul_sum, ← mul_assoc, posterior_mass]

private theorem weighted_posterior_average (P : ProbDist (A × Z)) (f : A → ℝ) :
    ∑ z, P.snd.pmf z * ∑ a, (posterior P z).pmf a * f a =
      ∑ p : A × Z, P.pmf p * f p.1 := by
  simp_rw [Finset.mul_sum, ← mul_assoc, posterior_mass]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem channelCondMutualInfo_eq_average (W : DMC A Y) (P : ProbDist (A × Z)) :
    condMutualInfo (channelJointWithSide W P) =
      ∑ z, P.snd.pmf z * W.mutualInfo (posterior P z) := by
  have hside : (channelJointWithSide W P).map (fun t => t.2.2) = P.snd := by
    calc
      _ = ((channelJointWithSide W P).map (fun t => (t.1, t.2.2))).map Prod.snd :=
        (map_comp_eq _ _ _).symm
      _ = _ := by rw [jointSide_marginal_input, map_snd_eq]
  have hf :
      shannonEntropy (channelJointWithSide W P) =
        shannonEntropy P + ∑ q : A × Z, P.pmf q * shannonEntropy (dmcRow W q.1) := by
    rw [channelJointWithSide, shannonEntropy_map_equiv, dmc_joint_shannonEntropy]
    rfl
  unfold condMutualInfo
  dsimp only
  rw [jointSide_marginal_input, jointSide_marginal_output, shannonEntropy_map_equiv,
    dmc_joint_shannonEntropy, hf, hside]
  simp_rw [mutualInfo_output_sub_row, mul_sub, Finset.sum_sub_distrib, weighted_posterior_average]
  change _ + (shannonEntropy P.snd + ∑ z, P.snd.pmf z *
    shannonEntropy ((W.joint (posterior P z)).snd)) - _ - _ = _
  ring

/-- The same defect bound holds for the conditional mutual information given arbitrary
side information generated jointly with the block input before channel transmission. -/
theorem moreCapable_additive_power_conditional (W₁ : DMC A Y) (W₂ : DMC A Y')
    {η : ℝ} (h : ∀ P, W₂.mutualInfo P ≤ W₁.mutualInfo P + η)
    (n : ℕ) (P : ProbDist ((Fin n → A) × Z)) :
    condMutualInfo (channelJointWithSide (W₂.power n) P) ≤
      condMutualInfo (channelJointWithSide (W₁.power n) P) + n * η := by
  rw [channelCondMutualInfo_eq_average, channelCondMutualInfo_eq_average]
  calc
    _ ≤ ∑ z, P.snd.pmf z * ((W₁.power n).mutualInfo (posterior P z) + n * η) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (moreCapable_additive_power W₁ W₂ h n (posterior P z)) (P.snd.nonneg z)
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul]

/-- The exact conditional more-capable comparison used in the stability converse. -/
theorem moreCapable_power_conditional (W₁ : DMC A Y) (W₂ : DMC A Y') (h : MoreCapable W₁ W₂)
    (n : ℕ) (P : ProbDist ((Fin n → A) × Z)) :
    condMutualInfo (channelJointWithSide (W₂.power n) P) ≤
      condMutualInfo (channelJointWithSide (W₁.power n) P) := by
  simpa using moreCapable_additive_power_conditional W₁ W₂ (η := 0) (fun Q => by simpa using h Q) n P

private theorem mapped_joint {T S : Type*} [Fintype T] [Fintype S] (C : DMC A T) (D : DMC A S)
    (f : T → S) (h : ∀ a, (dmcRow C a).map f = dmcRow D a) (P : ProbDist A) :
    (C.joint P).map (Prod.map id f) = D.joint P := by
  classical
  apply pmf_ext
  rintro ⟨a,s⟩
  unfold ProbDist.map
  dsimp only [DMC.joint, Prod.map, id_eq]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [Prod.mk.injEq, true_and]
    have hp (t : T) : (if f t = s then P.pmf a * C.trans a t else 0) =
        P.pmf a * (if f t = s then C.trans a t else 0) := by split_ifs <;> simp
    simp_rw [hp, ← Finset.mul_sum]
    exact congrArg (P.pmf a * ·) (congrArg (fun Q => Q.pmf s) (h a))
  · intro a' _ ha'
    simp [ha']
  · simp

private noncomputable def coupleChannel (W V : DMC A Y) : DMC A (Y × Y) where
  trans a := (maxCoupling (dmcRow W a) (dmcRow V a)).pmf
  nonneg a := (maxCoupling (dmcRow W a) (dmcRow V a)).nonneg
  sum_one a := (maxCoupling (dmcRow W a) (dmcRow V a)).sum_one

private theorem coupled_error_le (W V : DMC A Y) (P : ProbDist A) :
    estErrorProb ((coupleChannel W V).joint P).snd id ≤ channelTVDistance W V := by
  classical
  change (∑ p : Y × Y, if p.2 ≠ p.1 then
    ∑ a, P.pmf a * (coupleChannel W V).trans a p else 0) ≤ _
  have hterm (p : Y × Y) :
      (if p.2 ≠ p.1 then ∑ a, P.pmf a * (coupleChannel W V).trans a p else 0) =
      ∑ a, P.pmf a * (if p.2 ≠ p.1 then (coupleChannel W V).trans a p else 0) := by
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ a, P.pmf a * estErrorProb (maxCoupling (dmcRow W a) (dmcRow V a)) id) ≤ _
  simp_rw [maxCoupling_estErrorProb]
  calc
    _ ≤ ∑ a, P.pmf a * channelTVDistance W V := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (P.nonneg a)
      unfold channelTVDistance
      exact le_csSup (Set.finite_range _).bddAbove ⟨a, rfl⟩
    _ = _ := by rw [← Finset.sum_mul, P.sum_one, one_mul]

private theorem coupled_fano (Q : ProbDist (Y × Y)) {δ : ℝ} (hδ : estErrorProb Q id ≤ δ) :
    condEntropy Q ≤ fanoModulus (Fintype.card Y) δ := by
  let b := Fintype.card Y
  by_cases h : b ≤ 1
  · rw [fanoModulus, ite_eq_left h]
    exact (condEntropy_le_shannonEntropy Q).trans
      (shannonEntropy_eq_zero_of_card_le_one Q.fst h).le
  · have hb : 2 ≤ b := by omega
    have hbound : condEntropy Q ≤ MutualInformationSharpContinuity.fanoFn b (estErrorProb Q id) :=
      fano_inequality Q id hb
    rw [fanoModulus, ite_eq_right h]
    change condEntropy Q ≤ MutualInformationSharpContinuity.fanoFn b (min δ (1 - 1 / (b : ℝ)))
    rw [← MutualInformationSharpContinuity.phi_eq_fanoFn_min hb]
    exact hbound.trans <|
      (MutualInformationSharpContinuity.fanoFn_le_phi hb (estErrorProb_nonneg Q id)
        (estErrorProb_le_one Q id)).trans
        (MutualInformationSharpContinuity.phi_mono hb (estErrorProb_nonneg Q id) hδ)

/-- The model's one-letter mutual information changes by at most the clipped Fano cost
of the supremum of the input-wise total variation distances. -/
theorem mutualInfo_le_add_channelFano (W V : DMC A Y) (P : ProbDist A) :
    W.mutualInfo P ≤ V.mutualInfo P + fanoModulus (Fintype.card Y) (channelTVDistance W V) := by
  let C := coupleChannel W V
  let R := (C.joint P).snd
  have hrow₁ (x : A) : (dmcRow C x).map Prod.fst = dmcRow W x := by
    rw [map_fst_eq]
    exact maxCoupling_fst _ _
  have hrow₂ (x : A) : (dmcRow C x).map Prod.snd = dmcRow V x := by
    rw [map_snd_eq]
    exact maxCoupling_snd _ _
  have hleft : W.mutualInfo P ≤ C.mutualInfo P := by
    unfold DMC.mutualInfo
    rw [← mapped_joint C W Prod.fst hrow₁ P]
    exact mutualInfo_map_right_le _ _
  have hR : R.snd = (V.joint P).snd := by
    apply pmf_ext
    intro y
    change (∑ y' : Y, ∑ a : A, P.pmf a * C.trans a (y',y)) = ∑ a : A, P.pmf a * V.trans a y
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have hrow := hrow₂ a
    rw [map_snd_eq] at hrow
    exact congrArg (fun Q => Q.pmf y) hrow
  have hC : C.mutualInfo P ≤ V.mutualInfo P + condEntropy R := by
    have hrows : (∑ a, P.pmf a * shannonEntropy (dmcRow V a)) ≤
        ∑ a, P.pmf a * shannonEntropy (dmcRow C a) := by
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg a)
      rw [← hrow₂ a]
      exact shannonEntropy_map_le _ _
    rw [mutualInfo_output_sub_row, mutualInfo_output_sub_row, condEntropy, hR]
    change _ ≤ _ + (shannonEntropy ((C.joint P).snd) - _)
    linarith
  exact hleft.trans (hC.trans (add_le_add_right (coupled_fano R (coupled_error_le W V P)) _))

/-- The finite-block conditional information inequality in Theorem 5(3)(c), for the
actual and approximating marginal channels and the manuscript's two clipped Fano costs. -/
theorem conditional_moreCapable_tv_shift (W₁ V₁ : DMC A Y) (W₂ V₂ : DMC A Y')
    (h : MoreCapable V₁ V₂) (n : ℕ) (P : ProbDist ((Fin n → A) × Z)) :
    condMutualInfo (channelJointWithSide (W₂.power n) P) ≤
      condMutualInfo (channelJointWithSide (W₁.power n) P) +
        n * (fanoModulus (Fintype.card Y) (channelTVDistance W₁ V₁) +
          fanoModulus (Fintype.card Y') (channelTVDistance W₂ V₂)) := by
  apply moreCapable_additive_power_conditional
  intro Q
  have h2 := mutualInfo_le_add_channelFano W₂ V₂ Q
  have h1 := mutualInfo_le_add_channelFano V₁ W₁ Q
  have hsym : channelTVDistance V₁ W₁ = channelTVDistance W₁ V₁ := by
    unfold channelTVDistance
    congr 1
    ext d
    simp only [Set.mem_range]
    exact exists_congr fun x => by rw [tvDistance_comm]
  rw [hsym] at h1
  linarith [h Q]

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
