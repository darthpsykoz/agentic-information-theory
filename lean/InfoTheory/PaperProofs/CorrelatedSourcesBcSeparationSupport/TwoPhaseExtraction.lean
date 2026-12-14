import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.CloudPacking
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ConditionalExtraction

/-! Code construction and packing for the two-phase operational extraction. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private abbrev FirstSourceWord (U V : Type*) (k : ℕ) := (Fin k → U) × (Fin k → V)
private abbrev TwoPhaseCenter (U V : Type*) (k₁ k₂ : ℕ) := (Fin k₁ → U) × (Fin k₂ → V)

section Packing

variable {U V : Type*} [Fintype U] [Fintype V] {k₁ k₂ : ℕ}

private def firstCenterMatch (P : ProbDist (U × V)) (δ : ℝ) (a : TwoPhaseCenter U V k₁ k₂)
    (u₁ : Fin k₁ → U) (u₂ : Fin k₂ → U) : Prop :=
  a.1 = u₁ ∧ (u₂,a.2) ∈ jointTypicalSet P k₂ δ

private def secondCenterMatch (P : ProbDist (U × V)) (δ : ℝ) (a : TwoPhaseCenter U V k₁ k₂)
    (v₁ : Fin k₁ → V) (v₂ : Fin k₂ → V) : Prop :=
  a.2 = v₂ ∧ (a.1,v₁) ∈ jointTypicalSet P k₁ δ

private noncomputable def wrongCenterCost (P : ProbDist (U × V)) (δ : ℝ)
    (s₁ : FirstSourceWord U V k₁) (s₂ : FirstSourceWord U V k₂)
    (a : TwoPhaseCenter U V k₁ k₂) : ℝ :=
  if s₁ ∈ jointTypicalSet P k₁ δ ∧ s₂ ∈ jointTypicalSet P k₂ δ then
    (if firstCenterMatch P δ a s₁.1 s₂.1 then 1 else 0) +
      (if secondCenterMatch P δ a s₁.2 s₂.2 then 1 else 0)
  else 0

private theorem wrongCenterCost_nonneg (P : ProbDist (U × V)) (δ : ℝ)
    (s₁ : FirstSourceWord U V k₁) (s₂ : FirstSourceWord U V k₂)
    (a : TwoPhaseCenter U V k₁ k₂) : 0 ≤ wrongCenterCost P δ s₁ s₂ a := by
  unfold wrongCenterCost
  split_ifs <;> norm_num

/-- The sum of the two wrong-common-message probabilities per competitor. -/
noncomputable def twoPhasePackingBound (P : ProbDist (U × V)) (k₁ k₂ : ℕ) (δ : ℝ) : ℝ :=
  (2 : ℝ)^(-(k₁ * (shannonEntropy P.fst - δ)) - (k₂ * (mutualInfo P - 3*δ))) +
    (2 : ℝ)^(-(k₂ * (shannonEntropy P.snd - δ)) - (k₁ * (mutualInfo P - 3*δ)))

private theorem firstCenterMatch_mean (P : ProbDist (U × V)) (δ : ℝ)
    (s₁ : FirstSourceWord U V k₁) (s₂ : FirstSourceWord U V k₂)
    (ht : s₁ ∈ jointTypicalSet P k₁ δ) :
    ∑ a, ((iidDist P.fst k₁).prod (iidDist P.snd k₂)).pmf a * (if firstCenterMatch P δ a s₁.1 s₂.1 then (1 : ℝ) else 0) ≤
          (2 : ℝ)^(-(k₁ * (shannonEntropy P.fst - δ)) - (k₂ * (mutualInfo P - 3*δ))) := by
  let p := iidDist P.fst k₁
  let q := iidDist P.snd k₂
  have hu := (mem_jointTypicalSet.mp ht).1
  simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  let T := Finset.univ.filter (fun v => (s₂.1,v) ∈ jointTypicalSet P k₂ δ)
  have heq : (∑ a, (p.prod q).pmf a * (if firstCenterMatch P δ a s₁.1 s₂.1 then (1 : ℝ) else 0)) =
      p.pmf s₁.1 * (∑ v ∈ T, q.pmf v) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s₁.1]
    · simp only [firstCenterMatch, true_and, ProbDist.prod, mul_ite, mul_one,
        mul_zero, T, Finset.sum_filter]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
    · intro u _ hu'
      simp [firstCenterMatch,hu']
    · simp
  rw [heq, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul hu.2 (iid_wrong_partner_mass_le P k₂ δ s₂.1)
    (Finset.sum_nonneg (fun v _ => q.nonneg v)) (by positivity)

private theorem secondCenterMatch_mean (P : ProbDist (U × V)) (δ : ℝ)
    (s₁ : FirstSourceWord U V k₁) (s₂ : FirstSourceWord U V k₂)
    (ht : s₂ ∈ jointTypicalSet P k₂ δ) :
    ∑ a, ((iidDist P.fst k₁).prod (iidDist P.snd k₂)).pmf a * (if secondCenterMatch P δ a s₁.2 s₂.2 then (1 : ℝ) else 0) ≤
          (2 : ℝ)^(-(k₂ * (shannonEntropy P.snd - δ)) - (k₁ * (mutualInfo P - 3*δ))) := by
  let p := iidDist P.fst k₁
  let q := iidDist P.snd k₂
  have hv := (mem_jointTypicalSet.mp ht).2.1
  simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  let T := Finset.univ.filter (fun u => (u,s₁.2) ∈ jointTypicalSet P k₁ δ)
  have heq : (∑ a, (p.prod q).pmf a * (if secondCenterMatch P δ a s₁.2 s₂.2 then (1 : ℝ) else 0)) =
      q.pmf s₂.2 * (∑ u ∈ T, p.pmf u) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single s₂.2]
    · simp only [secondCenterMatch, true_and, ProbDist.prod, mul_ite,
        mul_one, mul_zero, T, Finset.sum_filter]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp [mul_comm])
    · intro v _ hv'
      simp [secondCenterMatch,hv']
    · simp
  rw [heq, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul hv.2 (iid_wrong_partner_mass_fst_le P k₁ δ s₁.2)
    (Finset.sum_nonneg (fun u _ => p.nonneg u)) (by positivity)

private theorem wrongCenterCost_mean (P : ProbDist (U × V)) (δ : ℝ)
    (s₁ : FirstSourceWord U V k₁) (s₂ : FirstSourceWord U V k₂) :
    ∑ a, ((iidDist P.fst k₁).prod (iidDist P.snd k₂)).pmf a *
      wrongCenterCost P δ s₁ s₂ a ≤ twoPhasePackingBound P k₁ k₂ δ := by
  by_cases h : s₁ ∈ jointTypicalSet P k₁ δ ∧ s₂ ∈ jointTypicalSet P k₂ δ
  · simp only [wrongCenterCost, ite_eq_left h, mul_add, Finset.sum_add_distrib, twoPhasePackingBound]
    exact add_le_add (firstCenterMatch_mean P δ s₁ s₂ h.1) (secondCenterMatch_mean P δ s₁ s₂ h.2)
  · simp only [wrongCenterCost, ite_eq_right h, mul_zero, Finset.sum_const_zero, twoPhasePackingBound]
    positivity

private abbrev ThreePhaseCenter (U V : Type*) (k₁ k₂ k₃ : ℕ) :=
  TwoPhaseCenter U V k₁ k₂ × FirstSourceWord U V k₃

private noncomputable def threePhaseCenterLaw (P : ProbDist (U × V)) (k₁ k₂ k₃ : ℕ) :
    ProbDist (ThreePhaseCenter U V k₁ k₂ k₃) :=
  ((iidDist P.fst k₁).prod (iidDist P.snd k₂)).prod (jointIidDist P k₃)

private def firstThreePhaseMatch {k₃ : ℕ} (P : ProbDist (U × V)) (δ : ℝ)
    (c : ThreePhaseCenter U V k₁ k₂ k₃) (u₁ : Fin k₁ → U) (u₂ : Fin k₂ → U) (u₃ : Fin k₃ → U) : Prop :=
  firstCenterMatch P δ c.1 u₁ u₂ ∧ c.2.1 = u₃

private def secondThreePhaseMatch {k₃ : ℕ} (P : ProbDist (U × V)) (δ : ℝ)
    (c : ThreePhaseCenter U V k₁ k₂ k₃) (v₁ : Fin k₁ → V) (v₂ : Fin k₂ → V) (v₃ : Fin k₃ → V) : Prop :=
  secondCenterMatch P δ c.1 v₁ v₂ ∧ c.2.2 = v₃

private noncomputable def threePhaseWrongCost {k₃ : ℕ} (P : ProbDist (U × V)) (δ : ℝ)
    (s₁ : FirstSourceWord U V k₁) (s₂ : FirstSourceWord U V k₂) (s₃ : FirstSourceWord U V k₃)
    (c : ThreePhaseCenter U V k₁ k₂ k₃) : ℝ :=
  if s₁ ∈ jointTypicalSet P k₁ δ ∧ s₂ ∈ jointTypicalSet P k₂ δ ∧ s₃ ∈ jointTypicalSet P k₃ δ then
    (if firstThreePhaseMatch P δ c s₁.1 s₂.1 s₃.1 then 1 else 0) +
      (if secondThreePhaseMatch P δ c s₁.2 s₂.2 s₃.2 then 1 else 0)
  else 0

private theorem threePhaseWrongCost_nonneg {k₃ : ℕ} (P : ProbDist (U × V)) (δ : ℝ)
    (s₁ : FirstSourceWord U V k₁) (s₂ : FirstSourceWord U V k₂) (s₃ : FirstSourceWord U V k₃)
    (c : ThreePhaseCenter U V k₁ k₂ k₃) : 0 ≤ threePhaseWrongCost P δ s₁ s₂ s₃ c := by
  unfold threePhaseWrongCost
  split_ifs <;> norm_num

/-- Each receiver's wrong-center bound includes its own typical marginal
probability for the full source-pair block. -/
noncomputable def threePhasePackingBound (P : ProbDist (U × V)) (k₁ k₂ k₃ : ℕ) (δ : ℝ) : ℝ :=
  (2 : ℝ)^(-(k₁*(shannonEntropy P.fst-δ))-k₂*(mutualInfo P-3*δ)-k₃*(shannonEntropy P.fst-δ)) +
    (2 : ℝ)^(-(k₁*(mutualInfo P-3*δ))-k₂*(shannonEntropy P.snd-δ)-k₃*(shannonEntropy P.snd-δ))

private theorem prod_independent_match_mass {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (Q : ProbDist B) (f : A → Prop) (g : B → Prop) :
    (∑ c, (P.prod Q).pmf c*(@ite ℝ (f c.1 ∧ g c.2) (Classical.propDecidable _) 1 0)) =
      (∑ a, P.pmf a*(if f a then 1 else 0)) * (∑ b, Q.pmf b*(if g b then 1 else 0)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : f a <;> by_cases hb : g b <;> simp [ProbDist.prod,ha,hb]

private theorem thirdPhase_marginal_match {k : ℕ} (P : ProbDist (U × V)) (s : FirstSourceWord U V k) :
    (∑ z, (jointIidDist P k).pmf z * @ite ℝ (z.1 = s.1) (Classical.propDecidable _) 1 0) = (iidDist P.fst k).pmf s.1 ∧
      (∑ z, (jointIidDist P k).pmf z * @ite ℝ (z.2 = s.2) (Classical.propDecidable _) 1 0) = (iidDist P.snd k).pmf s.2 := by
  constructor
  · calc
      _ = (jointIidDist P k).fst.pmf s.1 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single s.1]
        · simp [ProbDist.fst]
        · intro u _ hu; simp [hu]
        · simp
      _ = _ := by rw [jointIidDist_fst]
  · calc
      _ = (jointIidDist P k).snd.pmf s.2 := by
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single s.2]
        · simp [ProbDist.snd]
        · intro v _ hv; simp [hv]
        · simp
      _ = _ := by rw [jointIidDist_snd]

private theorem threePhaseWrongCost_mean {k₃ : ℕ} (P : ProbDist (U × V)) (δ : ℝ)
    (s₁ : FirstSourceWord U V k₁) (s₂ : FirstSourceWord U V k₂) (s₃ : FirstSourceWord U V k₃) :
    ∑ c, (threePhaseCenterLaw P k₁ k₂ k₃).pmf c * threePhaseWrongCost P δ s₁ s₂ s₃ c ≤
      threePhasePackingBound P k₁ k₂ k₃ δ := by
  by_cases ht : s₁ ∈ jointTypicalSet P k₁ δ ∧ s₂ ∈ jointTypicalSet P k₂ δ ∧ s₃ ∈ jointTypicalSet P k₃ δ
  · have hU := (mem_jointTypicalSet.mp ht.2.2).1
    have hV := (mem_jointTypicalSet.mp ht.2.2).2.1
    simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hU hV
    have hp₁ := firstCenterMatch_mean P δ s₁ s₂ ht.1
    have hp₂ := secondCenterMatch_mean P δ s₁ s₂ ht.2.1
    obtain ⟨he₁,he₂⟩ := thirdPhase_marginal_match P s₃
    simp only [threePhaseWrongCost, ite_eq_left ht, mul_add, Finset.sum_add_distrib, threePhaseCenterLaw,threePhasePackingBound]
    refine add_le_add ?_ ?_
    · change (∑ c : ThreePhaseCenter U V k₁ k₂ k₃,
        (threePhaseCenterLaw P k₁ k₂ k₃).pmf c *
          @ite ℝ (firstCenterMatch P δ c.1 s₁.1 s₂.1 ∧ c.2.1 = s₃.1) (Classical.propDecidable _) 1 0) ≤ _
      unfold threePhaseCenterLaw
      rw [prod_independent_match_mass ((iidDist P.fst k₁).prod (iidDist P.snd k₂)) (jointIidDist P k₃)
        (fun a => firstCenterMatch P δ a s₁.1 s₂.1) (fun z => z.1 = s₃.1), he₁]
      rw [show -(k₁*(shannonEntropy P.fst-δ))-k₂*(mutualInfo P-3*δ)-k₃*(shannonEntropy P.fst-δ) =
          (-(k₁*(shannonEntropy P.fst-δ))-k₂*(mutualInfo P-3*δ)) + (-(k₃*(shannonEntropy P.fst-δ))) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul hp₁ hU.2 ((iidDist P.fst _).nonneg _) (by positivity)
    · change (∑ c : ThreePhaseCenter U V k₁ k₂ k₃,
        (threePhaseCenterLaw P k₁ k₂ k₃).pmf c *
          @ite ℝ (secondCenterMatch P δ c.1 s₁.2 s₂.2 ∧ c.2.2 = s₃.2) (Classical.propDecidable _) 1 0) ≤ _
      unfold threePhaseCenterLaw
      rw [prod_independent_match_mass ((iidDist P.fst k₁).prod (iidDist P.snd k₂)) (jointIidDist P k₃)
        (fun a => secondCenterMatch P δ a s₁.2 s₂.2) (fun z => z.2 = s₃.2), he₂]
      rw [show -(k₁*(mutualInfo P-3*δ))-k₂*(shannonEntropy P.snd-δ)-k₃*(shannonEntropy P.snd-δ) =
          (-(k₂*(shannonEntropy P.snd-δ))-k₁*(mutualInfo P-3*δ)) + (-(k₃*(shannonEntropy P.snd-δ))) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul hp₂ hV.2 ((iidDist P.snd _).nonneg _) (by positivity)
  · rw [threePhasePackingBound]
    simpa only [threePhaseWrongCost, ite_eq_right ht, mul_zero, Finset.sum_const_zero] using
      (show 0 ≤ (2 : ℝ)^(-(k₁*(shannonEntropy P.fst-δ))-k₂*(mutualInfo P-3*δ)-k₃*(shannonEntropy P.fst-δ)) +
        (2 : ℝ)^(-(k₁*(mutualInfo P-3*δ))-k₂*(shannonEntropy P.snd-δ)-k₃*(shannonEntropy P.snd-δ)) by positivity)


end Packing

section Code

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable {k₁ k₂ n₁ n₂ M₀ M₁ M₂ : ℕ} [NeZero M₀]

private noncomputable def selectUniqueCenter (accept : Fin M₀ → Prop) : Fin M₀ :=
  if h : ∃! a, accept a then h.choose else ⟨0,Nat.pos_of_ne_zero (NeZero.ne M₀)⟩

private theorem selectUniqueCenter_eq (accept : Fin M₀ → Prop) (m : Fin M₀)
    (hm : accept m) (hn : ∀ m' ≠ m, ¬ accept m') : selectUniqueCenter accept = m := by
  have h : ∃! a, accept a := ⟨m,hm,fun a ha => by by_contra hne; exact hn a hne ha⟩
  unfold selectUniqueCenter
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).2 _ hm |>.symm

private noncomputable def twoPhaseCommonPrivateCode
    (P : ProbDist (U × V)) (δ : ℝ) (W : BroadcastChannel X Y₁ Y₂)
    (enc₁ : (Fin k₁ → U × V) → Fin n₁ → X) (enc₂ : (Fin k₂ → U × V) → Fin n₂ → X)
    (d₁₁ : (Fin n₁ → Y₁) → Fin k₁ → U) (d₁₂ : (Fin n₁ → Y₂) → Fin k₁ → V)
    (d₂₁ : (Fin n₂ → Y₁) → Fin k₂ → U) (d₂₂ : (Fin n₂ → Y₂) → Fin k₂ → V)
    (bin₁ : (Fin k₂ → V) → (Fin k₂ → U) → Fin M₁)
    (bin₂ : (Fin k₁ → U) → (Fin k₁ → V) → Fin M₂)
    (word₁ : (Fin k₂ → V) → Fin M₁ → Fin k₂ → U)
    (word₂ : (Fin k₁ → U) → Fin M₂ → Fin k₁ → V)
    (C : Fin M₀ → TwoPhaseCenter U V k₁ k₂) :
    CommonPrivateCode W (n₁+n₂) M₀ M₁ M₂ where
  encode m :=
    let a := C m.1
    Fin.append (enc₁ (zipEquiv U V k₁ (a.1,word₂ a.1 m.2.2)))
      (enc₂ (zipEquiv U V k₂ (word₁ a.2 m.2.1,a.2)))
  decode₁ y :=
    let u₁ := d₁₁ (fun i => y (Fin.castAdd n₂ i))
    let u₂ := d₂₁ (fun i => y (Fin.natAdd n₁ i))
    let m := selectUniqueCenter (fun j => firstCenterMatch P δ (C j) u₁ u₂)
    (m,bin₁ (C m).2 u₂)
  decode₂ y :=
    let v₁ := d₁₂ (fun i => y (Fin.castAdd n₂ i))
    let v₂ := d₂₂ (fun i => y (Fin.natAdd n₁ i))
    let m := selectUniqueCenter (fun j => secondCenterMatch P δ (C j) v₁ v₂)
    (m,bin₂ (C m).1 v₁)

private theorem local_phase_cost_eq {S T Y : Type*} [Fintype Y]
    (G : Finset (S × T)) (p : Y → ℝ) (hp : ∑ y, p y = 1)
    (bad badDecode : Y → Prop) (u : S) {M : ℕ}
    (bin : T → Fin M) (word : Fin M → T) (m : Fin M) (e : S × T → ℝ)
    (hbad : ∀ y, bad y ↔ ¬ (bin (word m) = m ∧ (u,word m) ∈ G) ∨ badDecode y)
    (he : e (u,word m) = ∑ y, if badDecode y then p y else 0) :
    (∑ y, if bad y then p y else 0) = conditionalSelectionCost G e u bin word m := by
  by_cases h : bin (word m) = m ∧ (u,word m) ∈ G
  · have h' (y : Y) : bad y ↔ badDecode y := by simpa [h] using hbad y
    rw [conditionalSelectionCost, ite_eq_left h, he]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : badDecode y <;> simp [h' y, hy]
  · rw [conditionalSelectionCost, ite_eq_right h, ← hp]
    apply Finset.sum_congr rfl
    intro y _
    exact ite_eq_left ((hbad y).mpr (Or.inl h))

set_option maxHeartbeats 1400000 in
private theorem twoPhase_code_error_le
    (P : ProbDist (U × V)) (δ : ℝ) (W : BroadcastChannel X Y₁ Y₂)
    (enc₁ : (Fin k₁ → U × V) → Fin n₁ → X) (enc₂ : (Fin k₂ → U × V) → Fin n₂ → X)
    (d₁₁ : (Fin n₁ → Y₁) → Fin k₁ → U) (d₁₂ : (Fin n₁ → Y₂) → Fin k₁ → V)
    (d₂₁ : (Fin n₂ → Y₁) → Fin k₂ → U) (d₂₂ : (Fin n₂ → Y₂) → Fin k₂ → V)
    (bin₁ : (Fin k₂ → V) → (Fin k₂ → U) → Fin M₁)
    (bin₂ : (Fin k₁ → U) → (Fin k₁ → V) → Fin M₂)
    (word₁ : (Fin k₂ → V) → Fin M₁ → Fin k₂ → U)
    (word₂ : (Fin k₁ → U) → Fin M₂ → Fin k₁ → V)
    (C : Fin M₀ → TwoPhaseCenter U V k₁ k₂) (m : Fin M₀ × Fin M₁ × Fin M₂) :
    let a := C m.1
    let s₁ := (a.1,word₂ a.1 m.2.2)
    let s₂ := (word₁ a.2 m.2.1,a.2)
    (twoPhaseCommonPrivateCode P δ W enc₁ enc₂ d₁₁ d₁₂ d₂₁ d₂₂ bin₁ bin₂ word₁ word₂ C).errorAt m ≤
      conditionalSelectionCost (jointTypicalSet P k₁ δ) (jsccWordError W enc₁ d₁₁ d₁₂)
        a.1 (bin₂ a.1) (word₂ a.1) m.2.2 +
      conditionalSelectionCost (jointTypicalSet (P.map Prod.swap) k₂ δ)
        (fun z => jsccWordError W enc₂ d₂₁ d₂₂ z.swap) a.2 (bin₁ a.2) (word₁ a.2) m.2.1 +
      ∑ m' ∈ Finset.univ.erase m.1, wrongCenterCost P δ s₁ s₂ (C m') := by
  intro a s₁ s₂
  let code := twoPhaseCommonPrivateCode P δ W enc₁ enc₂ d₁₁ d₁₂ d₂₁ d₂₂ bin₁ bin₂ word₁ word₂ C
  let x₁ := enc₁ (zipEquiv U V k₁ s₁)
  let x₂ := enc₂ (zipEquiv U V k₂ s₂)
  let extra := ∑ m' ∈ Finset.univ.erase m.1, wrongCenterCost P δ s₁ s₂ (C m')
  let b₁ (y : Fin n₁ → Y₁ × Y₂) :=
    d₁₁ (fun i => (y i).1) ≠ s₁.1 ∨ d₁₂ (fun i => (y i).2) ≠ s₁.2
  let b₂ (y : Fin n₂ → Y₁ × Y₂) :=
    d₂₁ (fun i => (y i).1) ≠ s₂.1 ∨ d₂₂ (fun i => (y i).2) ≠ s₂.2
  let bad₁ (y : Fin n₁ → Y₁ × Y₂) :=
    ¬ (bin₂ a.1 s₁.2 = m.2.2 ∧ s₁ ∈ jointTypicalSet P k₁ δ) ∨ b₁ y
  let bad₂ (y : Fin n₂ → Y₁ × Y₂) :=
    ¬ (bin₁ a.2 s₂.1 = m.2.1 ∧ s₂.swap ∈ jointTypicalSet (P.map Prod.swap) k₂ δ) ∨ b₂ y
  have he : 0 ≤ extra := Finset.sum_nonneg (fun j _ => wrongCenterCost_nonneg P δ s₁ s₂ (C j))
  have hx : code.encode m = Fin.append x₁ x₂ := rfl
  have herror := concat_commonPrivate_errorAt_le W code m x₁ x₂ hx bad₁ bad₂ extra he
  refine (herror (fun y₁ y₂ hwrong hn₁ hn₂ => ?_)).trans_eq ?_
  · obtain ⟨hmsg₂,ht₁⟩ := not_not.mp (not_or.mp hn₁).1
    obtain ⟨hmsg₁,ht₂'⟩ := not_not.mp (not_or.mp hn₂).1
    have ht₂ : s₂ ∈ jointTypicalSet P k₂ δ :=
      (jointTypical_pair_swap_mem P k₂ δ s₂.1 s₂.2).mp ht₂'
    have hdec₁ := not_or.mp (not_or.mp hn₁).2
    have hdec₂ := not_or.mp (not_or.mp hn₂).2
    have h₁₁ := not_not.mp hdec₁.1
    have h₁₂ := not_not.mp hdec₁.2
    have h₂₁ := not_not.mp hdec₂.1
    have h₂₂ := not_not.mp hdec₂.2
    by_contra! hsmall
    have hno (j : Fin M₀) (hj : j ≠ m.1) :
        ¬ firstCenterMatch P δ (C j) s₁.1 s₂.1 ∧ ¬ secondCenterMatch P δ (C j) s₁.2 s₂.2 := by
      have hle : wrongCenterCost P δ s₁ s₂ (C j) ≤ extra :=
        Finset.single_le_sum (fun j' _ => wrongCenterCost_nonneg P δ s₁ s₂ (C j'))
          (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
      have heq : wrongCenterCost P δ s₁ s₂ (C j) =
          (if firstCenterMatch P δ (C j) s₁.1 s₂.1 then 1 else 0) +
            (if secondCenterMatch P δ (C j) s₁.2 s₂.2 then 1 else 0) := by simp [wrongCenterCost,ht₁,ht₂]
      rw [heq] at hle
      by_cases ha : firstCenterMatch P δ (C j) s₁.1 s₂.1 <;>
        by_cases hb : secondCenterMatch P δ (C j) s₁.2 s₂.2 <;>
        simp [ha,hb] at hle ⊢ <;> linarith
    have hcenter₁ : selectUniqueCenter (fun j => firstCenterMatch P δ (C j) s₁.1 s₂.1) = m.1 :=
      selectUniqueCenter_eq _ _ ⟨rfl,ht₂⟩ (fun j hj => (hno j hj).1)
    have hcenter₂ : selectUniqueCenter (fun j => secondCenterMatch P δ (C j) s₁.2 s₂.2) = m.1 :=
      selectUniqueCenter_eq _ _ ⟨rfl,ht₁⟩ (fun j hj => (hno j hj).2)
    apply hwrong
    constructor
    · simp only [code, twoPhaseCommonPrivateCode, Fin.append_left, Fin.append_right,
        h₁₁, h₂₁, hcenter₁]
      exact Prod.ext rfl hmsg₁
    · simp only [code, twoPhaseCommonPrivateCode, Fin.append_left, Fin.append_right,
        h₁₂, h₂₂, hcenter₂]
      exact Prod.ext rfl hmsg₂
  · have e₁ : jsccWordError W enc₁ d₁₁ d₁₂ s₁ =
        ∑ y, @ite ℝ (b₁ y) (Classical.propDecidable _) ((W.power n₁).trans x₁ y) 0 := by
      unfold jsccWordError
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : b₁ y
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    have e₂ : jsccWordError W enc₂ d₂₁ d₂₂ s₂ =
        ∑ y, @ite ℝ (b₂ y) (Classical.propDecidable _) ((W.power n₂).trans x₂ y) 0 := by
      unfold jsccWordError
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : b₂ y
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    have he₁ : (∑ y, @ite ℝ (bad₁ y) (Classical.propDecidable _) ((W.power n₁).trans x₁ y) 0) =
        conditionalSelectionCost (jointTypicalSet P k₁ δ) (jsccWordError W enc₁ d₁₁ d₁₂)
          a.1 (bin₂ a.1) (word₂ a.1) m.2.2 :=
      local_phase_cost_eq _ _ ((W.power n₁).sum_one x₁) bad₁ b₁ _ _ _ _ _ (fun _ => Iff.rfl) e₁
    have he₂ : (∑ y, @ite ℝ (bad₂ y) (Classical.propDecidable _) ((W.power n₂).trans x₂ y) 0) =
        conditionalSelectionCost (jointTypicalSet (P.map Prod.swap) k₂ δ)
          (fun z => jsccWordError W enc₂ d₂₁ d₂₂ z.swap) a.2 (bin₁ a.2) (word₁ a.2) m.2.1 :=
      local_phase_cost_eq _ _ ((W.power n₂).sum_one x₂) bad₂ b₂ _ _ _ _ _ (fun _ => Iff.rfl) e₂
    rw [he₁,he₂]

private theorem mean_split_phase_losses {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (Q : ProbDist B) (C₁ : A → Fin M₂ → ℝ) (C₂ : B → Fin M₁ → ℝ)
    [NeZero M₁] [NeZero M₂] :
    (∑ j : Fin M₁ × Fin M₂, ∑ a : A × B, (P.prod Q).pmf a * (C₁ a.1 j.2 + C₂ a.2 j.1)) /
        (Fintype.card (Fin M₁ × Fin M₂) : ℝ) =
      (∑ a, P.pmf a * ((∑ j, C₁ a j) / (M₂ : ℝ))) +
        (∑ b, Q.pmf b * ((∑ j, C₂ b j) / (M₁ : ℝ))) := by
  have h₁ (j : Fin M₂) :
      (∑ a : A × B, (P.prod Q).pmf a * C₁ a.1 j) = ∑ a, P.pmf a * C₁ a j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [ProbDist.prod]
    have he (b : B) : P.pmf a * Q.pmf b * C₁ a j = (P.pmf a * C₁ a j) * Q.pmf b := by ring
    simp only [he, ← Finset.mul_sum, Q.sum_one, mul_one]
  have h₂ (j : Fin M₁) :
      (∑ a : A × B, (P.prod Q).pmf a * C₂ a.2 j) = ∑ b, Q.pmf b * C₂ b j := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [ProbDist.prod, mul_assoc, ← Finset.sum_mul, P.sum_one, one_mul]
  simp only [mul_add, Finset.sum_add_distrib, h₁, h₂, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [Fintype.sum_prod_type_right (fun j : Fin M₁ × Fin M₂ => ∑ a, P.pmf a * C₁ a j.2),
    Fintype.sum_prod_type (fun j : Fin M₁ × Fin M₂ => ∑ b, Q.pmf b * C₂ b j.1)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j a => P.pmf a * C₁ a j),
    Finset.sum_comm (f := fun j b => Q.pmf b * C₂ b j)]
  simp only [← Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne M₁), Nat.cast_ne_zero.mpr (NeZero.ne M₂)]

set_option maxHeartbeats 1600000 in
/-- The finite two-phase common/private code, with actual joint block error
and the two typical-set, conditional hashing and wrong-message terms. -/
theorem exists_twoPhase_code [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    [NeZero M₁] [NeZero M₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (δ : ℝ)
    (enc₁ : (Fin k₁ → U × V) → Fin n₁ → X) (enc₂ : (Fin k₂ → U × V) → Fin n₂ → X)
    (d₁₁ : (Fin n₁ → Y₁) → Fin k₁ → U) (d₁₂ : (Fin n₁ → Y₂) → Fin k₁ → V)
    (d₂₁ : (Fin n₂ → Y₁) → Fin k₂ → U) (d₂₂ : (Fin n₂ → Y₂) → Fin k₂ → V) :
    ∃ C : CommonPrivateCode W (n₁+n₂) M₀ M₁ M₂,
      C.averageError ≤
        (bcJsccError P W k₁ n₁ enc₁ d₁₁ d₁₂ +
          2 * (1 - ∑ z ∈ jointTypicalSet P k₁ δ, (jointIidDist P k₁).pmf z) +
          (1/2)*Real.sqrt (((M₂ : ℝ)-1) *
            (2 : ℝ)^(-(k₁*(shannonEntropy P - shannonEntropy P.fst - 2*δ))))) +
        (bcJsccError P W k₂ n₂ enc₂ d₂₁ d₂₂ +
          2 * (1 - ∑ z ∈ jointTypicalSet P k₂ δ, (jointIidDist P k₂).pmf z) +
          (1/2)*Real.sqrt (((M₁ : ℝ)-1) *
            (2 : ℝ)^(-(k₂*(shannonEntropy P - shannonEntropy P.snd - 2*δ))))) +
        ((M₀ : ℝ)-1)*twoPhasePackingBound P k₁ k₂ δ := by
  obtain ⟨bin₂,word₂,hfirst⟩ := select_first_phase_jscc_words (M := M₂) P W δ enc₁ d₁₁ d₁₂
  obtain ⟨bin₁,word₁,hsecond⟩ := select_second_phase_jscc_words (M := M₁) P W δ enc₂ d₂₁ d₂₂
  let Q₁ := iidDist P.fst k₁
  let Q₂ := iidDist P.snd k₂
  let Q := Q₁.prod Q₂
  let c₁ (u : Fin k₁ → U) := conditionalSelectionCost (jointTypicalSet P k₁ δ)
    (jsccWordError W enc₁ d₁₁ d₁₂) u (bin₂ u) (word₂ u)
  let c₂ (v : Fin k₂ → V) := conditionalSelectionCost (jointTypicalSet (P.map Prod.swap) k₂ δ)
    (fun z => jsccWordError W enc₂ d₂₁ d₂₂ z.swap) v (bin₁ v) (word₁ v)
  let loss (a : TwoPhaseCenter U V k₁ k₂) (j : Fin M₁ × Fin M₂) := c₁ a.1 j.2 + c₂ a.2 j.1
  let hit (a a' : TwoPhaseCenter U V k₁ k₂) (j : Fin M₁ × Fin M₂) :=
    wrongCenterCost P δ (a.1,word₂ a.1 j.2) (word₁ a.2 j.1,a.2) a'
  obtain ⟨C,hC⟩ := exists_cloud_book_packing (M := M₀) Q loss hit (twoPhasePackingBound P k₁ k₂ δ)
    (fun a j => wrongCenterCost_mean P δ (a.1,word₂ a.1 j.2) (word₁ a.2 j.1,a.2))
  refine ⟨twoPhaseCommonPrivateCode P δ W enc₁ enc₂ d₁₁ d₁₂ d₂₁ d₂₂ bin₁ bin₂ word₁ word₂ C,?_⟩
  have hcode := twoPhase_code_error_le P δ W enc₁ enc₂ d₁₁ d₁₂ d₂₁ d₂₂ bin₁ bin₂ word₁ word₂ C
  have hs := mean_split_phase_losses Q₁ Q₂ c₁ c₂
  change (∑ j, ∑ a, Q.pmf a * loss a j) / (Fintype.card (Fin M₁ × Fin M₂) : ℝ) = _ at hs
  rw [hs] at hC
  have hh := hC.trans (add_le_add (add_le_add hfirst hsecond) (le_refl _))
  refine le_trans ?_ hh
  unfold CommonPrivateCode.averageError
  rw [Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun m _ =>
    Finset.sum_le_sum (fun j _ => ?_))) (by positivity)
  exact hcode (m,j)

end Code

section FullPairBlock

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable {k₁ k₂ k₃ n₁ n₂ n₃ M₀ M₁ M₂ : ℕ} [NeZero M₀]

private noncomputable def threePhaseCommonPrivateCode
    (P : ProbDist (U × V)) (δ : ℝ) (W : BroadcastChannel X Y₁ Y₂)
    (enc₁ : (Fin k₁ → U × V) → Fin n₁ → X) (enc₂ : (Fin k₂ → U × V) → Fin n₂ → X)
    (enc₃ : (Fin k₃ → U × V) → Fin n₃ → X)
    (d₁₁ : (Fin n₁ → Y₁) → Fin k₁ → U) (d₁₂ : (Fin n₁ → Y₂) → Fin k₁ → V)
    (d₂₁ : (Fin n₂ → Y₁) → Fin k₂ → U) (d₂₂ : (Fin n₂ → Y₂) → Fin k₂ → V)
    (d₃₁ : (Fin n₃ → Y₁) → Fin k₃ → U) (d₃₂ : (Fin n₃ → Y₂) → Fin k₃ → V)
    (bin₁ : (Fin k₂ → V) → (Fin k₂ → U) → Fin M₁)
    (bin₂ : (Fin k₁ → U) → (Fin k₁ → V) → Fin M₂)
    (word₁ : (Fin k₂ → V) → Fin M₁ → Fin k₂ → U)
    (word₂ : (Fin k₁ → U) → Fin M₂ → Fin k₁ → V)
    (C : Fin M₀ → ThreePhaseCenter U V k₁ k₂ k₃) :
    CommonPrivateCode W (n₁+n₂+n₃) M₀ M₁ M₂ where
  encode m :=
    let a := C m.1
    Fin.append (Fin.append (enc₁ (zipEquiv U V k₁ (a.1.1,word₂ a.1.1 m.2.2)))
      (enc₂ (zipEquiv U V k₂ (word₁ a.1.2 m.2.1,a.1.2)))) (enc₃ (zipEquiv U V k₃ a.2))
  decode₁ y :=
    let u₁ := d₁₁ (fun i => y (Fin.castAdd n₃ (Fin.castAdd n₂ i)))
    let u₂ := d₂₁ (fun i => y (Fin.castAdd n₃ (Fin.natAdd n₁ i)))
    let u₃ := d₃₁ (fun i => y (Fin.natAdd (n₁+n₂) i))
    let m := selectUniqueCenter (fun j => firstThreePhaseMatch P δ (C j) u₁ u₂ u₃)
    (m,bin₁ (C m).1.2 u₂)
  decode₂ y :=
    let v₁ := d₁₂ (fun i => y (Fin.castAdd n₃ (Fin.castAdd n₂ i)))
    let v₂ := d₂₂ (fun i => y (Fin.castAdd n₃ (Fin.natAdd n₁ i)))
    let v₃ := d₃₂ (fun i => y (Fin.natAdd (n₁+n₂) i))
    let m := selectUniqueCenter (fun j => secondThreePhaseMatch P δ (C j) v₁ v₂ v₃)
    (m,bin₂ (C m).1.1 v₁)

private theorem two_phase_union_mass (W : BroadcastChannel X Y₁ Y₂)
    (x₁ : Fin n₁ → X) (x₂ : Fin n₂ → X) (bad₁ : (Fin n₁ → Y₁ × Y₂) → Prop) (bad₂ : (Fin n₂ → Y₁ × Y₂) → Prop) :
    (∑ y : Fin (n₁+n₂) → Y₁ × Y₂,
      if bad₁ (fun i => y (Fin.castAdd n₂ i)) ∨ bad₂ (fun i => y (Fin.natAdd n₁ i)) then
        (W.power (n₁+n₂)).trans (Fin.append x₁ x₂) y else 0) ≤
    (∑ y, if bad₁ y then (W.power n₁).trans x₁ y else 0) + (∑ y, if bad₂ y then (W.power n₂).trans x₂ y else 0) := by
  let p₁ := (W.power n₁).trans x₁
  let p₂ := (W.power n₂).trans x₂
  let e₁ y := if bad₁ y then p₁ y else 0
  let e₂ y := if bad₂ y then p₂ y else 0
  rw [← (Fin.appendEquiv (α := Y₁ × Y₂) n₁ n₂).sum_comp, Fintype.sum_prod_type]
  have htrans (y₁ : Fin n₁ → Y₁ × Y₂) (y₂ : Fin n₂ → Y₁ × Y₂) :
      (W.power (n₁+n₂)).trans (Fin.append x₁ x₂) (Fin.append y₁ y₂) = p₁ y₁ * p₂ y₂ := by
    change (∏ i, W.trans (Fin.append x₁ x₂ i) (Fin.append y₁ y₂ i)) = _
    rw [Fin.prod_univ_add]
    simp [DMC.power,p₁,p₂]
  calc
    _ ≤ ∑ y₁, ∑ y₂, (e₁ y₁ * p₂ y₂ + p₁ y₁ * e₂ y₂) := by
      refine Finset.sum_le_sum (fun y₁ _ => Finset.sum_le_sum (fun y₂ _ => ?_))
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right,htrans]
      have hpos : 0 ≤ p₁ y₁ * p₂ y₂ := mul_nonneg ((W.power n₁).nonneg _ _) ((W.power n₂).nonneg _ _)
      by_cases ha : bad₁ y₁ <;> by_cases hb : bad₂ y₂ <;> simp [e₁,e₂,ha,hb,hpos]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (show ∑ y, p₁ y = 1 from (W.power n₁).sum_one _),
        (show ∑ y, p₂ y = 1 from (W.power n₂).sum_one _), mul_one, one_mul, e₁,e₂]
      congr

private noncomputable def thirdPhaseTypicalFailure (P : ProbDist (U × V)) (δ : ℝ)
    (z : FirstSourceWord U V k₃) : ℝ :=
  if z ∈ jointTypicalSet P k₃ δ then 0 else 1

private theorem threePhase_code_error_le
    (P : ProbDist (U × V)) (δ : ℝ) (W : BroadcastChannel X Y₁ Y₂)
    (enc₁ : (Fin k₁ → U × V) → Fin n₁ → X) (enc₂ : (Fin k₂ → U × V) → Fin n₂ → X)
    (enc₃ : (Fin k₃ → U × V) → Fin n₃ → X)
    (d₁₁ : (Fin n₁ → Y₁) → Fin k₁ → U) (d₁₂ : (Fin n₁ → Y₂) → Fin k₁ → V)
    (d₂₁ : (Fin n₂ → Y₁) → Fin k₂ → U) (d₂₂ : (Fin n₂ → Y₂) → Fin k₂ → V)
    (d₃₁ : (Fin n₃ → Y₁) → Fin k₃ → U) (d₃₂ : (Fin n₃ → Y₂) → Fin k₃ → V)
    (bin₁ : (Fin k₂ → V) → (Fin k₂ → U) → Fin M₁)
    (bin₂ : (Fin k₁ → U) → (Fin k₁ → V) → Fin M₂)
    (word₁ : (Fin k₂ → V) → Fin M₁ → Fin k₂ → U)
    (word₂ : (Fin k₁ → U) → Fin M₂ → Fin k₁ → V)
    (C : Fin M₀ → ThreePhaseCenter U V k₁ k₂ k₃) (m : Fin M₀ × Fin M₁ × Fin M₂) :
    let a := C m.1
    let s₁ := (a.1.1,word₂ a.1.1 m.2.2)
    let s₂ := (word₁ a.1.2 m.2.1,a.1.2)
    let s₃ := a.2
    (threePhaseCommonPrivateCode P δ W enc₁ enc₂ enc₃ d₁₁ d₁₂ d₂₁ d₂₂ d₃₁ d₃₂ bin₁ bin₂ word₁ word₂ C).errorAt m ≤
      conditionalSelectionCost (jointTypicalSet P k₁ δ) (jsccWordError W enc₁ d₁₁ d₁₂)
        a.1.1 (bin₂ a.1.1) (word₂ a.1.1) m.2.2 +
      conditionalSelectionCost (jointTypicalSet (P.map Prod.swap) k₂ δ)
        (fun z => jsccWordError W enc₂ d₂₁ d₂₂ z.swap) a.1.2 (bin₁ a.1.2) (word₁ a.1.2) m.2.1 +
      (jsccWordError W enc₃ d₃₁ d₃₂ s₃ + thirdPhaseTypicalFailure P δ s₃) +
      ∑ m' ∈ Finset.univ.erase m.1, threePhaseWrongCost P δ s₁ s₂ s₃ (C m') := by
  intro a s₁ s₂ s₃
  let code := threePhaseCommonPrivateCode P δ W enc₁ enc₂ enc₃ d₁₁ d₁₂ d₂₁ d₂₂ d₃₁ d₃₂ bin₁ bin₂ word₁ word₂ C
  let x₁ := enc₁ (zipEquiv U V k₁ s₁)
  let x₂ := enc₂ (zipEquiv U V k₂ s₂)
  let x₃ := enc₃ (zipEquiv U V k₃ s₃)
  let extra := ∑ m' ∈ Finset.univ.erase m.1, threePhaseWrongCost P δ s₁ s₂ s₃ (C m')
  let b₁ (y : Fin n₁ → Y₁ × Y₂) := d₁₁ (fun i => (y i).1) ≠ s₁.1 ∨ d₁₂ (fun i => (y i).2) ≠ s₁.2
  let b₂ (y : Fin n₂ → Y₁ × Y₂) := d₂₁ (fun i => (y i).1) ≠ s₂.1 ∨ d₂₂ (fun i => (y i).2) ≠ s₂.2
  let b₃ (y : Fin n₃ → Y₁ × Y₂) := d₃₁ (fun i => (y i).1) ≠ s₃.1 ∨ d₃₂ (fun i => (y i).2) ≠ s₃.2
  let bad₁ (y : Fin n₁ → Y₁ × Y₂) := ¬ (bin₂ a.1.1 s₁.2 = m.2.2 ∧ s₁ ∈ jointTypicalSet P k₁ δ) ∨ b₁ y
  let bad₂ (y : Fin n₂ → Y₁ × Y₂) := ¬ (bin₁ a.1.2 s₂.1 = m.2.1 ∧
    s₂.swap ∈ jointTypicalSet (P.map Prod.swap) k₂ δ) ∨ b₂ y
  let bad₃ (y : Fin n₃ → Y₁ × Y₂) := ¬ s₃ ∈ jointTypicalSet P k₃ δ ∨ b₃ y
  let bad₁₂ (y : Fin (n₁+n₂) → Y₁ × Y₂) :=
    bad₁ (fun i => y (Fin.castAdd n₂ i)) ∨ bad₂ (fun i => y (Fin.natAdd n₁ i))
  have he : 0 ≤ extra := Finset.sum_nonneg (fun j _ => threePhaseWrongCost_nonneg P δ s₁ s₂ s₃ (C j))
  have hx : code.encode m = Fin.append (Fin.append x₁ x₂) x₃ := rfl
  have herror := concat_commonPrivate_errorAt_le W code m _ _ hx bad₁₂ bad₃ extra he
  refine (herror (fun y₁₂ y₃ hwrong hn₁₂ hn₃ => ?_)).trans ?_
  · obtain ⟨hn₁,hn₂⟩ := not_or.mp hn₁₂
    obtain ⟨hmsg₂,ht₁⟩ := not_not.mp (not_or.mp hn₁).1
    obtain ⟨hmsg₁,ht₂'⟩ := not_not.mp (not_or.mp hn₂).1
    have ht₂ : s₂ ∈ jointTypicalSet P k₂ δ := (jointTypical_pair_swap_mem P k₂ δ s₂.1 s₂.2).mp ht₂'
    have ht₃ := not_not.mp (not_or.mp hn₃).1
    have hdec₁ := not_or.mp (not_or.mp hn₁).2
    have hdec₂ := not_or.mp (not_or.mp hn₂).2
    have hdec₃ := not_or.mp (not_or.mp hn₃).2
    have h₁₁ := not_not.mp hdec₁.1
    have h₁₂ := not_not.mp hdec₁.2
    have h₂₁ := not_not.mp hdec₂.1
    have h₂₂ := not_not.mp hdec₂.2
    have h₃₁ := not_not.mp hdec₃.1
    have h₃₂ := not_not.mp hdec₃.2
    by_contra! hsmall
    have hno (j : Fin M₀) (hj : j ≠ m.1) :
        ¬ firstThreePhaseMatch P δ (C j) s₁.1 s₂.1 s₃.1 ∧ ¬ secondThreePhaseMatch P δ (C j) s₁.2 s₂.2 s₃.2 := by
      have hle : threePhaseWrongCost P δ s₁ s₂ s₃ (C j) ≤ extra :=
        Finset.single_le_sum (fun j' _ => threePhaseWrongCost_nonneg P δ s₁ s₂ s₃ (C j'))
          (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
      have heq : threePhaseWrongCost P δ s₁ s₂ s₃ (C j) =
          (if firstThreePhaseMatch P δ (C j) s₁.1 s₂.1 s₃.1 then 1 else 0) +
            (if secondThreePhaseMatch P δ (C j) s₁.2 s₂.2 s₃.2 then 1 else 0) := by
        rw [threePhaseWrongCost,ite_eq_left ⟨ht₁,ht₂,ht₃⟩]
      rw [heq] at hle
      by_cases ha : firstThreePhaseMatch P δ (C j) s₁.1 s₂.1 s₃.1
      · rw [ite_eq_left ha] at hle
        have hb : (0 : ℝ) ≤ if secondThreePhaseMatch P δ (C j) s₁.2 s₂.2 s₃.2 then 1 else 0 := by
          split_ifs <;> norm_num
        linarith only [hle,hb,hsmall]
      · refine ⟨ha,fun hb => ?_⟩
        rw [ite_eq_right ha,ite_eq_left hb] at hle
        linarith only [hle,hsmall]
    have hcenter₁ := selectUniqueCenter_eq (fun j => firstThreePhaseMatch P δ (C j) s₁.1 s₂.1 s₃.1)
      m.1 ⟨⟨rfl,ht₂⟩,rfl⟩ (fun j hj => (hno j hj).1)
    have hcenter₂ := selectUniqueCenter_eq (fun j => secondThreePhaseMatch P δ (C j) s₁.2 s₂.2 s₃.2)
      m.1 ⟨⟨rfl,ht₁⟩,rfl⟩ (fun j hj => (hno j hj).2)
    apply hwrong
    constructor
    · simp only [code, threePhaseCommonPrivateCode, Fin.append_left, Fin.append_right, h₁₁,h₂₁,h₃₁,hcenter₁]
      exact Prod.ext rfl hmsg₁
    · simp only [code, threePhaseCommonPrivateCode, Fin.append_left, Fin.append_right, h₁₂,h₂₂,h₃₂,hcenter₂]
      exact Prod.ext rfl hmsg₂
  · have e₁ : jsccWordError W enc₁ d₁₁ d₁₂ s₁ =
        ∑ y, @ite ℝ (b₁ y) (Classical.propDecidable _) ((W.power n₁).trans x₁ y) 0 := by
      unfold jsccWordError
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : b₁ y
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    have e₂ : jsccWordError W enc₂ d₂₁ d₂₂ s₂ =
        ∑ y, @ite ℝ (b₂ y) (Classical.propDecidable _) ((W.power n₂).trans x₂ y) 0 := by
      unfold jsccWordError
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : b₂ y
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
    have he₁ : (∑ y, @ite ℝ (bad₁ y) (Classical.propDecidable _) ((W.power n₁).trans x₁ y) 0) =
        conditionalSelectionCost (jointTypicalSet P k₁ δ) (jsccWordError W enc₁ d₁₁ d₁₂)
          a.1.1 (bin₂ a.1.1) (word₂ a.1.1) m.2.2 :=
      local_phase_cost_eq _ _ ((W.power n₁).sum_one x₁) bad₁ b₁ _ _ _ _ _ (fun _ => Iff.rfl) e₁
    have he₂ : (∑ y, @ite ℝ (bad₂ y) (Classical.propDecidable _) ((W.power n₂).trans x₂ y) 0) =
        conditionalSelectionCost (jointTypicalSet (P.map Prod.swap) k₂ δ)
          (fun z => jsccWordError W enc₂ d₂₁ d₂₂ z.swap) a.1.2 (bin₁ a.1.2) (word₁ a.1.2) m.2.1 :=
      local_phase_cost_eq _ _ ((W.power n₂).sum_one x₂) bad₂ b₂ _ _ _ _ _ (fun _ => Iff.rfl) e₂
    have hb₁₂ := two_phase_union_mass W x₁ x₂ bad₁ bad₂
    rw [he₁,he₂] at hb₁₂
    have hb₃ : (∑ y, @ite ℝ (bad₃ y) (Classical.propDecidable _) ((W.power n₃).trans x₃ y) 0) ≤
        jsccWordError W enc₃ d₃₁ d₃₂ s₃ + thirdPhaseTypicalFailure P δ s₃ := by
      unfold thirdPhaseTypicalFailure
      by_cases ht : s₃ ∈ jointTypicalSet P k₃ δ
      · rw [ite_eq_left ht,add_zero,jsccWordError]
        refine Finset.sum_le_sum (fun y _ => ?_)
        by_cases h : b₃ y
        · have h' : bad₃ y := Or.inr h
          rw [ite_eq_left h',ite_eq_left h]
        · have h' : ¬ bad₃ y := not_or.mpr ⟨not_not.mpr ht,h⟩
          rw [ite_eq_right h',ite_eq_right h]
      · have h' (y : Fin n₃ → Y₁ × Y₂) : bad₃ y := Or.inl ht
        simp_rw [ite_eq_left (h' _)]
        rw [(W.power n₃).sum_one,ite_eq_right ht]
        exact le_add_of_nonneg_left (Finset.sum_nonneg (fun y _ => by
          unfold jsccWordError at *
          split_ifs <;> first | exact (W.power n₃).nonneg _ _ | exact le_rfl))
    refine add_le_add_left (add_le_add ?_ hb₃) _
    refine le_trans ?_ hb₁₂
    apply le_of_eq
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : bad₁₂ y
    · rw [ite_eq_left hy,ite_eq_left (show bad₁ (fun i => y (Fin.castAdd n₂ i)) ∨
        bad₂ (fun i => y (Fin.natAdd n₁ i)) from hy)]
    · rw [ite_eq_right hy,ite_eq_right (show ¬ (bad₁ (fun i => y (Fin.castAdd n₂ i)) ∨
        bad₂ (fun i => y (Fin.natAdd n₁ i))) from hy)]

private theorem product_mean_add {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (Q : ProbDist B) (f : A → ℝ) (g : B → ℝ) :
    (∑ z : A × B, (P.prod Q).pmf z * (f z.1+g z.2)) = (∑ a, P.pmf a*f a) + (∑ b, Q.pmf b*g b) := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h₁ : (∑ z : A × B, (P.prod Q).pmf z * f z.1) = ∑ a, P.pmf a*f a := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [ProbDist.prod, mul_right_comm (P.pmf a), ← Finset.mul_sum, Q.sum_one,mul_one]
  have h₂ : (∑ z : A × B, (P.prod Q).pmf z * g z.2) = ∑ b, Q.pmf b*g b := by
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro b _
    simp only [ProbDist.prod,mul_assoc, ← Finset.sum_mul, P.sum_one,one_mul]
  rw [h₁,h₂]

set_option maxHeartbeats 6500000 in
/-- The three common-bearing blocks use one shared common-message index.
The last block transmits the actual independently sampled joint source word,
which multiplies each wrong-index packing term by its own marginal factor. -/
theorem exists_threePhase_code [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    [NeZero M₁] [NeZero M₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (δ : ℝ)
    (enc₁ : (Fin k₁ → U × V) → Fin n₁ → X) (enc₂ : (Fin k₂ → U × V) → Fin n₂ → X)
    (enc₃ : (Fin k₃ → U × V) → Fin n₃ → X)
    (d₁₁ : (Fin n₁ → Y₁) → Fin k₁ → U) (d₁₂ : (Fin n₁ → Y₂) → Fin k₁ → V)
    (d₂₁ : (Fin n₂ → Y₁) → Fin k₂ → U) (d₂₂ : (Fin n₂ → Y₂) → Fin k₂ → V)
    (d₃₁ : (Fin n₃ → Y₁) → Fin k₃ → U) (d₃₂ : (Fin n₃ → Y₂) → Fin k₃ → V) :
    ∃ C : CommonPrivateCode W (n₁+n₂+n₃) M₀ M₁ M₂,
      C.averageError ≤
        (bcJsccError P W k₁ n₁ enc₁ d₁₁ d₁₂ +
          2 * (1 - ∑ z ∈ jointTypicalSet P k₁ δ, (jointIidDist P k₁).pmf z) +
          (1/2)*Real.sqrt (((M₂ : ℝ)-1) *
            (2 : ℝ)^(-(k₁*(shannonEntropy P - shannonEntropy P.fst - 2*δ))))) +
        (bcJsccError P W k₂ n₂ enc₂ d₂₁ d₂₂ +
          2 * (1 - ∑ z ∈ jointTypicalSet P k₂ δ, (jointIidDist P k₂).pmf z) +
          (1/2)*Real.sqrt (((M₁ : ℝ)-1) *
            (2 : ℝ)^(-(k₂*(shannonEntropy P - shannonEntropy P.snd - 2*δ))))) +
        (bcJsccError P W k₃ n₃ enc₃ d₃₁ d₃₂ +
          (1 - ∑ z ∈ jointTypicalSet P k₃ δ, (jointIidDist P k₃).pmf z)) +
        ((M₀ : ℝ)-1)*threePhasePackingBound P k₁ k₂ k₃ δ := by
  obtain ⟨bin₂,word₂,hfirst⟩ := select_first_phase_jscc_words (M := M₂) P W δ enc₁ d₁₁ d₁₂
  obtain ⟨bin₁,word₁,hsecond⟩ := select_second_phase_jscc_words (M := M₁) P W δ enc₂ d₂₁ d₂₂
  let Q₁ := iidDist P.fst k₁
  let Q₂ := iidDist P.snd k₂
  let Q₃ := jointIidDist P k₃
  let Q := threePhaseCenterLaw P k₁ k₂ k₃
  let c₁ (u : Fin k₁ → U) := conditionalSelectionCost (jointTypicalSet P k₁ δ)
    (jsccWordError W enc₁ d₁₁ d₁₂) u (bin₂ u) (word₂ u)
  let c₂ (v : Fin k₂ → V) := conditionalSelectionCost (jointTypicalSet (P.map Prod.swap) k₂ δ)
    (fun z => jsccWordError W enc₂ d₂₁ d₂₂ z.swap) v (bin₁ v) (word₁ v)
  let c₃ (z : FirstSourceWord U V k₃) := jsccWordError W enc₃ d₃₁ d₃₂ z + thirdPhaseTypicalFailure P δ z
  let loss (a : ThreePhaseCenter U V k₁ k₂ k₃) (j : Fin M₁ × Fin M₂) := c₁ a.1.1 j.2+c₂ a.1.2 j.1+c₃ a.2
  let hit (a a' : ThreePhaseCenter U V k₁ k₂ k₃) (j : Fin M₁ × Fin M₂) :=
    threePhaseWrongCost P δ (a.1.1,word₂ a.1.1 j.2) (word₁ a.1.2 j.1,a.1.2) a.2 a'
  obtain ⟨C,hC⟩ := exists_cloud_book_packing (M := M₀) Q loss hit (threePhasePackingBound P k₁ k₂ k₃ δ)
    (fun a j => threePhaseWrongCost_mean P δ (a.1.1,word₂ a.1.1 j.2) (word₁ a.1.2 j.1,a.1.2) a.2)
  refine ⟨threePhaseCommonPrivateCode P δ W enc₁ enc₂ enc₃ d₁₁ d₁₂ d₂₁ d₂₂ d₃₁ d₃₂ bin₁ bin₂ word₁ word₂ C,?_⟩
  have hcode := threePhase_code_error_le P δ W enc₁ enc₂ enc₃ d₁₁ d₁₂ d₂₁ d₂₂ d₃₁ d₃₂ bin₁ bin₂ word₁ word₂ C
  have hs := mean_split_phase_losses Q₁ Q₂ c₁ c₂
  have hmean (j : Fin M₁ × Fin M₂) : (∑ a, Q.pmf a * loss a j) =
      (∑ a : TwoPhaseCenter U V k₁ k₂, (Q₁.prod Q₂).pmf a * (c₁ a.1 j.2 + c₂ a.2 j.1)) + ∑ z, Q₃.pmf z*c₃ z := by
    dsimp only [Q,threePhaseCenterLaw,loss]
    exact product_mean_add (Q₁.prod Q₂) Q₃ (fun a => c₁ a.1 j.2+c₂ a.2 j.1) c₃
  have hn : (Fintype.card (Fin M₁ × Fin M₂) : ℝ) ≠ 0 := by
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M₁)) (Nat.cast_ne_zero.mpr (NeZero.ne M₂))
  let J := Fin M₁ × Fin M₂
  let mJ : ℝ := Fintype.card J
  let L (j : J) := ∑ a : TwoPhaseCenter U V k₁ k₂, (Q₁.prod Q₂).pmf a * (c₁ a.1 j.2 + c₂ a.2 j.1)
  let T := ∑ z, Q₃.pmf z*c₃ z
  have hsum : (∑ j : J, ∑ a, Q.pmf a * loss a j) = (∑ j : J, L j) + mJ*T := by
    calc
      _ = ∑ j : J, (L j+T) := Finset.sum_congr rfl (fun j _ => hmean j)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hT : mJ*T/mJ = T := by field_simp [show mJ ≠ 0 from hn]
  rw [show (∑ j : J, ∑ a, Q.pmf a * loss a j)/mJ = (∑ j : J, L j)/mJ + T by
    rw [hsum,add_div,hT]] at hC
  rw [show (∑ j : J, L j)/mJ = _ from hs] at hC
  have htail : (∑ z, Q₃.pmf z * thirdPhaseTypicalFailure P δ z) =
      1 - ∑ z ∈ jointTypicalSet P k₃ δ, Q₃.pmf z := by
    unfold thirdPhaseTypicalFailure
    have he : (∑ z, if z ∈ jointTypicalSet P k₃ δ then Q₃.pmf z else 0) =
        ∑ z ∈ jointTypicalSet P k₃ δ, Q₃.pmf z := by
      rw [← Finset.sum_filter]
      simp
    calc
      _ = (∑ z, Q₃.pmf z) - ∑ z ∈ jointTypicalSet P k₃ δ, Q₃.pmf z := by
        rw [← he, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ jointTypicalSet P k₃ δ <;> simp [hz]
      _ = _ := congrArg (fun x : ℝ => x - _) Q₃.sum_one
  have hthird : ∑ z, Q₃.pmf z*c₃ z = bcJsccError P W k₃ n₃ enc₃ d₃₁ d₃₂ +
      (1 - ∑ z ∈ jointTypicalSet P k₃ δ, Q₃.pmf z) := by
    simp_rw [c₃,mul_add,Finset.sum_add_distrib,htail]
    exact congrArg (fun x => x + _) (jsccWordError_mean P W enc₃ d₃₁ d₃₂)
  rw [show T = _ from hthird] at hC
  have hh := hC.trans (add_le_add (add_le_add (add_le_add hfirst hsecond) (le_refl _)) (le_refl _))
  refine le_trans ?_ hh
  unfold CommonPrivateCode.averageError
  rw [Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun m _ =>
    Finset.sum_le_sum (fun j _ => ?_))) (by positivity)
  simpa only [loss,hit,c₁,c₂,c₃] using hcode (m,j)

end FullPairBlock

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
