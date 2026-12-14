import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.DistributedHashing
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.Channel

/-! Conditional source-word selection for the two-phase virtual channel code. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CorrelatedSourcesOverBc
open InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
  (condDist condDist_pmf_of_ne_zero)
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

section Single

variable {A : Type*} [Fintype A] {M : ℕ} [NeZero M]

private theorem uniform_finUnit_fst :
    (ProbDist.uniform : ProbDist (Fin M × Fin 1)).fst = ProbDist.uniform := by
  apply probDist_eq_of_pmf
  intro x
  simp [ProbDist.fst, ProbDist.uniform, Fintype.card_prod]

/-- Finite leftover hashing when only one source alphabet has a private
message index. -/
theorem single_hash_totalVariation_le (P : ProbDist A) (a : A → ℝ)
    (ha₀ : ∀ x, 0 ≤ a x) (haP : ∀ x, a x ≤ P.pmf x)
    (K : ℝ) (hK : 0 ≤ K) (ha : ∀ x, a x ≤ K) :
    ∃ f : A → Fin M, tvDistance (P.map f) ProbDist.uniform ≤
      1 - (∑ x, a x) + (1/2)*Real.sqrt (((M : ℝ)-1)*K) := by
  let Q := P.prod (ProbDist.uniform : ProbDist Unit)
  have he (x : A × Unit) : Q.pmf x = P.pmf x.1 := by simp [Q, ProbDist.prod, ProbDist.uniform]
  let b (x : A × Unit) := a x.1
  have hsum : ∑ x, a x ≤ 1 := (Finset.sum_le_sum (fun x _ => haP x)).trans_eq P.sum_one
  obtain ⟨f,g,h⟩ := distributed_hash_totalVariation_le (M₁ := M) (M₂ := 1) Q b
    (fun x => ha₀ x.1) (fun x => (haP x.1).trans_eq (he x).symm) K 1 K hK zero_le_one hK
    (fun x => by simpa [b] using ha x) (fun _ => hsum) (fun x => ha x.1)
  refine ⟨f,?_⟩
  have hmap : ((Q.map (fun x => (f x.1,g x.2))).map Prod.fst) = P.map f := by
    rw [map_comp_eq]
    change Q.map (f ∘ Prod.fst) = P.map f
    rw [← map_comp_eq, map_fst_eq_fst]
    congr 1
    apply probDist_eq_of_pmf
    intro x
    simp [Q, ProbDist.prod, ProbDist.fst, ProbDist.uniform]
  have htv := tvDistance_map_le Prod.fst (Q.map (fun x => (f x.1,g x.2)))
    (ProbDist.uniform : ProbDist (Fin M × Fin 1))
  rw [hmap, map_fst_eq_fst, uniform_finUnit_fst] at htv
  have hb : ∑ x, b x = ∑ x, a x := by simp [Fintype.sum_prod_type, b]
  simpa only [hb, Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero] using htv.trans h

end Single

private theorem pair_swap_pmf {U V : Type*} [Fintype U] [Fintype V]
    (P : ProbDist (U × V)) (u : U) (v : V) : (P.map Prod.swap).pmf (v,u) = P.pmf (u,v) := by
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (u,v)]
  · simp
  · intro z _ hz
    have he : z.swap ≠ (v,u) := fun h => hz (Prod.swap_injective h)
    simp [he]
  · simp

section Conditional

variable {U V : Type*} [Fintype U] [Fintype V] [Nonempty V]
variable {M : ℕ} [NeZero M]

private noncomputable def rowConditional (Q : ProbDist (U × V)) (u : U) : ProbDist V :=
  condDist (Q.map Prod.swap) u

omit [Nonempty V] in
private theorem rowConditional_mass (Q : ProbDist (U × V)) (u : U) (v : V) :
    Q.fst.pmf u * (rowConditional Q u).pmf v = Q.pmf (u,v) := by
  by_cases hu : Q.fst.pmf u = 0
  · rw [hu, zero_mul]
    have hv : Q.pmf (u,v) ≤ Q.fst.pmf u :=
      Finset.single_le_sum (fun v' _ => Q.nonneg (u,v')) (Finset.mem_univ v)
    exact ((hu ▸ hv).antisymm (Q.nonneg _)).symm
  · have hs : (Q.map Prod.swap).snd = Q.fst := snd_map_swap Q
    unfold rowConditional
    rw [condDist_pmf_of_ne_zero _ (hs ▸ hu), hs, pair_swap_pmf]
    field_simp

/-- The bad-event cost of a selected source word, including a mislabeled
index or a word outside the prescribed joint set. -/
noncomputable def conditionalSelectionCost (T : Finset (U × V)) (e : U × V → ℝ)
    (u : U) (bins : V → Fin M) (words : Fin M → V) (m : Fin M) : ℝ :=
  if bins (words m) = m ∧ (u,words m) ∈ T then e (u,words m) else 1

set_option maxHeartbeats 850000 in
/-- For each center, choose a binning and one source word for each private
index. The expected bad-event cost is bounded by the original cost, twice
the deleted mass, and the conditional hashing remainder. -/
theorem select_conditional_hash_words (Q : ProbDist (U × V)) (T : Finset (U × V))
    (e : U × V → ℝ) (he₀ : ∀ z, 0 ≤ e z) (he₁ : ∀ z, e z ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ u v, 0 < Q.fst.pmf u → (u,v) ∈ T → Q.pmf (u,v) ≤ Q.fst.pmf u * K) :
    ∃ (bins : U → V → Fin M) (words : U → Fin M → V),
      (∑ u, Q.fst.pmf u * ((∑ m, conditionalSelectionCost T e u (bins u) (words u) m) / (M : ℝ))) ≤
      (∑ z, Q.pmf z * e z) + 2 * (1 - ∑ z ∈ T, Q.pmf z) +
        (1/2)*Real.sqrt (((M : ℝ)-1)*K) := by
  let d := (1/2)*Real.sqrt (((M : ℝ)-1)*K)
  let R := rowConditional Q
  let a (u : U) (v : V) := if (u,v) ∈ T then (R u).pmf v else 0
  let c (u : U) (v : V) := if (u,v) ∈ T then e (u,v) else 1
  let f₀ : V → Fin M := fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
  let v₀ := Classical.arbitrary V
  have hsel (u : U) : ∃ (bins : V → Fin M) (words : Fin M → V),
      Q.fst.pmf u * ((∑ m, conditionalSelectionCost T e u bins words m) / (M : ℝ)) ≤
      Q.fst.pmf u * ((∑ v, (R u).pmf v * c u v) + (1 - ∑ v, a u v) + d) := by
    rcases eq_or_lt_of_le (Q.fst.nonneg u) with hu | hu
    · exact ⟨f₀,fun _ => v₀, by rw [← hu, zero_mul, zero_mul]⟩
    have ha₀ (v : V) : 0 ≤ a u v := by dsimp [a]; split_ifs <;> simp [(R u).nonneg v]
    have haR (v : V) : a u v ≤ (R u).pmf v := by dsimp [a]; split_ifs <;> simp [(R u).nonneg v]
    have haK (v : V) : a u v ≤ K := by
      dsimp only [a]
      split_ifs with hmem
      · have h := hbound u v hu hmem
        rw [← rowConditional_mass Q u v] at h
        exact le_of_mul_le_mul_left h hu
      · exact hK
    obtain ⟨b,hb⟩ := single_hash_totalVariation_le (M := M) (R u) (a u) ha₀ haR K hK haK
    have hc₀ (v : V) : 0 ≤ c u v := by dsimp [c]; split_ifs <;> simp [he₀ (u,v)]
    have hc₁ (v : V) : c u v ≤ 1 := by dsimp [c]; split_ifs <;> simp [he₁ (u,v)]
    obtain ⟨f,hf⟩ := selectForUniformLabels (R u) b (c u) hc₀ hc₁
    refine ⟨b,f, mul_le_mul_of_nonneg_left ?_ hu.le⟩
    have heq (m : Fin M) :
        conditionalSelectionCost T e u b f m = if b (f m) = m then c u (f m) else 1 := by
      by_cases h₁ : b (f m) = m <;> by_cases h₂ : (u,f m) ∈ T <;>
        simp [conditionalSelectionCost,c,h₁,h₂]
    simp_rw [heq]
    rw [Fintype.card_fin] at hf
    exact hf.trans (by dsimp only [d]; linarith only [hb])
  choose bins words hwords using hsel
  refine ⟨bins,words,(Finset.sum_le_sum (fun u _ => hwords u)).trans ?_⟩
  have haQ (u : U) (v : V) :
      Q.fst.pmf u * a u v = if (u,v) ∈ T then Q.pmf (u,v) else 0 := by
    dsimp only [a]
    rw [mul_ite, mul_zero, rowConditional_mass Q]
  have hcQ (u : U) (v : V) :
      Q.fst.pmf u * ((R u).pmf v * c u v) ≤
        Q.pmf (u,v) * e (u,v) + (if (u,v) ∈ T then 0 else Q.pmf (u,v)) := by
    rw [← mul_assoc, rowConditional_mass Q]
    by_cases h : (u,v) ∈ T
    · simp [c,h]
    · simp [c,h, mul_nonneg (Q.nonneg _) (he₀ _)]
  have hsumA : (∑ u, Q.fst.pmf u * (∑ v, a u v)) = ∑ z ∈ T, Q.pmf z := by
    simp only [Finset.mul_sum, haQ]
    rw [← Fintype.sum_prod_type (fun z : U × V => if z ∈ T then Q.pmf z else 0),
      ← Finset.sum_filter]
    simp
  have hsumC : (∑ u, Q.fst.pmf u * (∑ v, (R u).pmf v * c u v)) ≤
      (∑ z, Q.pmf z * e z) + (1 - ∑ z ∈ T, Q.pmf z) := by
    simp only [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hcQ u v))).trans_eq ?_
    rw [← Fintype.sum_prod_type
      (fun z : U × V => Q.pmf z * e z + (if z ∈ T then 0 else Q.pmf z))]
    have hz (z : U × V) : (if z ∈ T then 0 else Q.pmf z) =
        Q.pmf z - (if z ∈ T then Q.pmf z else 0) := by split_ifs <;> simp
    simp_rw [hz, Finset.sum_add_distrib, Finset.sum_sub_distrib, Q.sum_one, ← Finset.sum_filter]
    simp
  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsumA, Q.fst.sum_one, ← Finset.sum_mul, Q.fst.sum_one, one_mul]
  dsimp only [d]
  linarith only [hsumC]

omit [Nonempty V] in
/-- The retained joint-typical mass in a conditional row is bounded by the
marginal center mass times the conditional entropy exponent. -/
theorem iid_jointTypical_conditional_upper (P : ProbDist (U × V)) (k : ℕ) (δ : ℝ)
    {u : Fin k → U} {v : Fin k → V} (huv : (u,v) ∈ jointTypicalSet P k δ) :
    (jointIidDist P k).pmf (u,v) ≤ (iidDist P.fst k).pmf u *
      (2 : ℝ)^(-(k*(shannonEntropy P - shannonEntropy P.fst - 2*δ))) := by
  obtain ⟨hu,_,hpair⟩ := mem_jointTypicalSet.mp huv
  simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hpair
  calc
    _ ≤ (2 : ℝ)^(-(k*(shannonEntropy P - δ))) := hpair.2
    _ = (2 : ℝ)^(-(k*(shannonEntropy P.fst + δ))) *
        (2 : ℝ)^(-(k*(shannonEntropy P - shannonEntropy P.fst - 2*δ))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu.1 (by positivity)

/-- The conditional source-word construction for one phase, with the exact
iid bad-event terms used in the proof of Lemma 1(b). -/
theorem select_iid_conditional_words (P : ProbDist (U × V)) (k : ℕ) (δ : ℝ)
    (e : (Fin k → U) × (Fin k → V) → ℝ) (he₀ : ∀ x, 0 ≤ e x) (he₁ : ∀ x, e x ≤ 1) :
    ∃ (bins : (Fin k → U) → (Fin k → V) → Fin M) (words : (Fin k → U) → Fin M → Fin k → V),
      (∑ u, (iidDist P.fst k).pmf u * ((∑ m, conditionalSelectionCost (jointTypicalSet P k δ) e u (bins u) (words u) m) / (M : ℝ))) ≤
      (∑ z, (jointIidDist P k).pmf z * e z) +
        2 * (1 - ∑ z ∈ jointTypicalSet P k δ, (jointIidDist P k).pmf z) +
        (1/2)*Real.sqrt (((M : ℝ)-1) *
          (2 : ℝ)^(-(k*(shannonEntropy P - shannonEntropy P.fst - 2*δ)))) := by
  obtain ⟨bins,words,h⟩ := select_conditional_hash_words (M := M) (jointIidDist P k)
    (jointTypicalSet P k δ) e he₀ he₁
    ((2 : ℝ)^(-(k*(shannonEntropy P - shannonEntropy P.fst - 2*δ))))
    (by positivity)
    (fun u v _ huv => by rw [jointIidDist_fst]; exact iid_jointTypical_conditional_upper P k δ huv)
  exact ⟨bins,words,by simpa only [jointIidDist_fst] using h⟩

omit [Nonempty V] in
/-- False-message packing bound for one independent partner word. The center
word is fixed, and the test is the actual joint typicality test. -/
theorem iid_wrong_partner_mass_le (P : ProbDist (U × V)) (k : ℕ) (δ : ℝ)
    (u : Fin k → U) :
    ∑ v ∈ Finset.univ.filter (fun v => (u,v) ∈ jointTypicalSet P k δ), (iidDist P.snd k).pmf v ≤
      (2 : ℝ)^(-(k*(mutualInfo P - 3*δ))) := by
  let T := Finset.univ.filter (fun v => (u,v) ∈ jointTypicalSet P k δ)
  let Q := jointIidDist P k
  let L := (2 : ℝ)^(-(k*(mutualInfo P - 3*δ)))
  by_cases hu : u ∈ weakTypicalSet P.fst k δ
  · have hu' := hu
    simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    have hupos : 0 < (iidDist P.fst k).pmf u := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hu'.1
    apply (mul_le_mul_iff_of_pos_right hupos).mp
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ v ∈ T, L * Q.pmf (u,v) := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        obtain ⟨_,hv₁,hv₂⟩ := mem_jointTypicalSet.mp (Finset.mem_filter.mp hv).2
        simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        calc
          _ ≤ (2 : ℝ)^(-(k*(shannonEntropy P.snd - δ))) *
              (2 : ℝ)^(-(k*(shannonEntropy P.fst - δ))) :=
            mul_le_mul hv₁.2 hu'.2 ((iidDist P.fst k).nonneg u) (by positivity)
          _ = L * (2 : ℝ)^(-(k*(shannonEntropy P + δ))) := by
            dsimp only [L]
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
            unfold mutualInfo
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hv₂.1 (by positivity)
      _ ≤ L * (iidDist P.fst k).pmf u := by
        rw [← Finset.mul_sum, ← jointIidDist_fst]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (fun v => Q.nonneg (u,v)))
          (by positivity)
  · have he : T = ∅ := by
      ext v
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hu (mem_jointTypicalSet.mp h).1
    change (∑ v ∈ T, _) ≤ L
    rw [he, Finset.sum_empty]
    positivity

end Conditional

section Swap

variable {U V : Type*} [Fintype U] [Fintype V]

private theorem iidDist_pair_swap_pmf (P : ProbDist (U × V)) (k : ℕ)
    (u : Fin k → U) (v : Fin k → V) :
    (iidDist (P.map Prod.swap) k).pmf (fun i => (v i,u i)) =
      (iidDist P k).pmf (fun i => (u i,v i)) := by
  simp only [iidDist, pair_swap_pmf]

private theorem jointIidDist_pair_swap_pmf (P : ProbDist (U × V)) (k : ℕ)
    (u : Fin k → U) (v : Fin k → V) :
    (jointIidDist (P.map Prod.swap) k).pmf (v,u) = (jointIidDist P k).pmf (u,v) :=
  iidDist_pair_swap_pmf P k u v

theorem jointTypical_pair_swap_mem (P : ProbDist (U × V)) (k : ℕ) (δ : ℝ)
    (u : Fin k → U) (v : Fin k → V) :
    (v,u) ∈ jointTypicalSet (P.map Prod.swap) k δ ↔ (u,v) ∈ jointTypicalSet P k δ := by
  rw [mem_jointTypicalSet, mem_jointTypicalSet, fst_map_swap, snd_map_swap]
  have h : (fun i => (v i,u i)) ∈ weakTypicalSet (P.map Prod.swap) k δ ↔
      (fun i => (u i,v i)) ∈ weakTypicalSet P k δ := by
    simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and,
      shannonEntropy_swap, iidDist_pair_swap_pmf]
  rw [h]
  tauto

/-- The symmetric false-message packing inequality with the second partner
word fixed. -/
theorem iid_wrong_partner_mass_fst_le (P : ProbDist (U × V)) (k : ℕ) (δ : ℝ)
    (v : Fin k → V) :
    ∑ u ∈ Finset.univ.filter (fun u => (u,v) ∈ jointTypicalSet P k δ), (iidDist P.fst k).pmf u ≤
      (2 : ℝ)^(-(k*(mutualInfo P - 3*δ))) := by
  have h := iid_wrong_partner_mass_le (P.map Prod.swap) k δ v
  simp_rw [jointTypical_pair_swap_mem, snd_map_swap, mutualInfo_swap] at h
  exact h

end Swap

section Phase

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- The conditional joint decoder error for a particular pair of source words. -/
noncomputable def jsccWordError (W : BroadcastChannel X Y₁ Y₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) (z : (Fin k → U) × (Fin k → V)) : ℝ :=
  ∑ y : Fin n → Y₁ × Y₂,
    if dec₁ (fun i => (y i).1) ≠ z.1 ∨ dec₂ (fun i => (y i).2) ≠ z.2
    then (W.power n).trans (enc (zipEquiv U V k z)) y else 0

omit [Fintype U] [Fintype V] in
theorem jsccWordError_nonneg (W : BroadcastChannel X Y₁ Y₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) (z : (Fin k → U) × (Fin k → V)) :
    0 ≤ jsccWordError W enc dec₁ dec₂ z := by
  unfold jsccWordError
  refine Finset.sum_nonneg (fun y _ => ?_)
  split_ifs <;> simp [(W.power n).nonneg _ y]

omit [Fintype U] [Fintype V] in
theorem jsccWordError_le_one (W : BroadcastChannel X Y₁ Y₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) (z : (Fin k → U) × (Fin k → V)) :
    jsccWordError W enc dec₁ dec₂ z ≤ 1 := by
  unfold jsccWordError
  rw [← (W.power n).sum_one (enc (zipEquiv U V k z))]
  refine Finset.sum_le_sum (fun y _ => ?_)
  split_ifs <;> simp [(W.power n).nonneg _ y]

theorem jsccWordError_mean [DecidableEq U] [DecidableEq V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {k n : ℕ}
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) :
    ∑ z, (jointIidDist P k).pmf z * jsccWordError W enc dec₁ dec₂ z =
      bcJsccError P W k n enc dec₁ dec₂ := by
  unfold bcJsccError
  rw [← (zipEquiv U V k).sum_comp]
  refine Finset.sum_congr rfl (fun z _ => congrArg (fun x => (jointIidDist P k).pmf z * x) ?_)
  unfold jsccWordError
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases h : dec₁ (fun i => (y i).1) ≠ z.1 ∨ dec₂ (fun i => (y i).2) ≠ z.2 <;>
    simp only [zipEquiv, Equiv.coe_fn_mk, h, ite_true, ite_false]

/-- Conditional selection on the actual finite first-phase JSCC code, with
the true communication, binning and joint-typicality loss. -/
theorem select_first_phase_jscc_words [DecidableEq U] [DecidableEq V] [Nonempty V]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {k n M : ℕ} [NeZero M] (δ : ℝ)
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) :
    ∃ (bins : (Fin k → U) → (Fin k → V) → Fin M) (words : (Fin k → U) → Fin M → Fin k → V),
      (∑ u, (iidDist P.fst k).pmf u * ((∑ m, conditionalSelectionCost
        (jointTypicalSet P k δ) (jsccWordError W enc dec₁ dec₂) u (bins u) (words u) m) / (M : ℝ))) ≤
      bcJsccError P W k n enc dec₁ dec₂ +
        2 * (1 - ∑ z ∈ jointTypicalSet P k δ, (jointIidDist P k).pmf z) +
        (1/2)*Real.sqrt (((M : ℝ)-1) *
          (2 : ℝ)^(-(k*(shannonEntropy P - shannonEntropy P.fst - 2*δ)))) := by
  obtain ⟨bins,words,h⟩ := select_iid_conditional_words (M := M) P k δ
    (jsccWordError W enc dec₁ dec₂) (jsccWordError_nonneg W enc dec₁ dec₂)
    (jsccWordError_le_one W enc dec₁ dec₂)
  exact ⟨bins,words,by rwa [jsccWordError_mean] at h⟩

/-- Conditional selection on the actual second-phase JSCC code, conditioning
on the second source word and using receiver 1's private index. -/
theorem select_second_phase_jscc_words [DecidableEq U] [DecidableEq V] [Nonempty U]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) {k n M : ℕ} [NeZero M] (δ : ℝ)
    (enc : (Fin k → U × V) → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin k → U)
    (dec₂ : (Fin n → Y₂) → Fin k → V) :
    ∃ (bins : (Fin k → V) → (Fin k → U) → Fin M) (words : (Fin k → V) → Fin M → Fin k → U),
      (∑ v, (iidDist P.snd k).pmf v * ((∑ m, conditionalSelectionCost
        (jointTypicalSet (P.map Prod.swap) k δ)
          (fun z => jsccWordError W enc dec₁ dec₂ z.swap) v (bins v) (words v) m) / (M : ℝ))) ≤
      bcJsccError P W k n enc dec₁ dec₂ +
        2 * (1 - ∑ z ∈ jointTypicalSet P k δ, (jointIidDist P k).pmf z) +
        (1/2)*Real.sqrt (((M : ℝ)-1) *
          (2 : ℝ)^(-(k*(shannonEntropy P - shannonEntropy P.snd - 2*δ)))) := by
  let e := jsccWordError W enc dec₁ dec₂
  obtain ⟨bins,words,h⟩ := select_iid_conditional_words (M := M) (P.map Prod.swap) k δ
    (fun z => e z.swap) (fun z => jsccWordError_nonneg W enc dec₁ dec₂ z.swap)
      (fun z => jsccWordError_le_one W enc dec₁ dec₂ z.swap)
  have heq : (∑ z, (jointIidDist (P.map Prod.swap) k).pmf z * e z.swap) =
      bcJsccError P W k n enc dec₁ dec₂ := by
    rw [← jsccWordError_mean]
    exact Fintype.sum_equiv (Equiv.prodComm (Fin k → V) (Fin k → U)) _ _
      (fun z => by rcases z with ⟨v,u⟩; simp only [Equiv.prodComm_apply, Prod.swap, jointIidDist_pair_swap_pmf, e])
  have htail : (∑ z ∈ jointTypicalSet (P.map Prod.swap) k δ, (jointIidDist (P.map Prod.swap) k).pmf z) =
      ∑ z ∈ jointTypicalSet P k δ, (jointIidDist P k).pmf z := by
    have hl := Fintype.sum_equiv (Equiv.prodComm (Fin k → V) (Fin k → U))
      (fun z => if z ∈ jointTypicalSet (P.map Prod.swap) k δ then (jointIidDist (P.map Prod.swap) k).pmf z else 0)
      (fun z => if z ∈ jointTypicalSet P k δ then (jointIidDist P k).pmf z else 0)
      (fun z => by
        rcases z with ⟨v,u⟩
        simp only [Equiv.prodComm_apply, Prod.swap, jointIidDist_pair_swap_pmf, jointTypical_pair_swap_mem]
        by_cases h : (u,v) ∈ jointTypicalSet P k δ <;> simp [h])
    simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using hl
  exact ⟨bins,words,by simpa only [fst_map_swap, shannonEntropy_swap, heq, htail, e] using h⟩

end Phase

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
