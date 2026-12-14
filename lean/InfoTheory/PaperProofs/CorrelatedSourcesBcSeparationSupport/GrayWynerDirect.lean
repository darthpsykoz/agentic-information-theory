import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.OperationalSeparation
import InfoTheory.Bridge.RateDistortion

/-! Lossless Gray–Wyner source achievability from the finite covering lemma
and deterministic labels of the projected typical fibers. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

section Typical

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

private theorem iidDist_map_coordinates (P : ProbDist A) (f : A → B) (n : ℕ) :
    (iidDist P n).map (fun x i => f (x i)) = iidDist (P.map f) n := by
  apply probDist_eq_of_pmf
  intro y
  simp only [ProbDist.map, iidDist]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => f (x i)) = y
  · have hi : ∀ i, f (x i) = y i := congrFun h
    simp [hi]
  · have hi : ∃ i, f (x i) ≠ y i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := hi
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

private theorem jointIidDist_zip (P : ProbDist (A × B)) (n : ℕ) :
    (iidDist P n).map (zipEquiv A B n).symm = jointIidDist P n := by
  apply probDist_eq_of_pmf
  intro z
  let e := zipEquiv A B n
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e z)]
  · simp [e]
  · intro y _ hy
    exact ite_eq_right (fun hh => hy (e.symm_apply_eq.mp hh))
  · simp

private theorem jointIidDist_map_first (P : ProbDist (A × B)) (f : A → C) (n : ℕ) :
    (jointIidDist P n).map (fun x => (fun i => f (x.1 i), x.2)) =
      jointIidDist (P.map (fun z => (f z.1,z.2))) n := by
  rw [← jointIidDist_zip, ← jointIidDist_zip, ← iidDist_map_coordinates, map_comp_eq, map_comp_eq]
  rfl

private noncomputable def outsideMass (P : ProbDist A) (S : Finset A) : ℝ :=
  ∑ x, if x ∉ S then P.pmf x else 0

private theorem outsideMass_eq_one_sub (P : ProbDist A) (S : Finset A) :
    outsideMass P S = 1 - ∑ x ∈ S, P.pmf x := by
  have h : (∑ x : A, ((if x ∈ S then P.pmf x else 0) + (if x ∉ S then P.pmf x else 0))) =
      ∑ x : A, P.pmf x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ S <;> simp [h]
  have hS : (Finset.univ.filter fun x => x ∈ S) = S := by ext x; simp
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hS, P.sum_one] at h
  exact eq_sub_of_add_eq' h

private theorem outsideMass_pullback (P : ProbDist A) (f : A → B) (S : Finset B) :
    outsideMass P (Finset.univ.filter fun a => f a ∈ S) = outsideMass (P.map f) S := by
  have h := sum_pmf_mul_comp P f (fun x => if x ∉ S then (1 : ℝ) else 0)
  unfold outsideMass
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simpa only [mul_ite, mul_one, mul_zero] using h

private theorem outsideMass_inter_three [DecidableEq A] (P : ProbDist A) (S T V : Finset A) :
    outsideMass P (S ∩ T ∩ V) ≤ outsideMass P S + outsideMass P T + outsideMass P V := by
  unfold outsideMass
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp := P.nonneg a
  by_cases hs : a ∈ S <;> by_cases ht : a ∈ T <;> by_cases hv : a ∈ V <;>
    simp only [Finset.mem_inter,hs,ht,hv,not_true_eq_false,not_false_eq_true,
      and_true,and_false,ite_true,ite_false] <;> linarith

private theorem covering_gap_decay {R K δ : ℝ} (hK : 0 ≤ K) (hR : K < R) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      Real.exp (-((messageCount n R : ℝ) * (2 : ℝ)^(-((n : ℝ)*K)))) ≤ δ := by
  have hR₀ : 0 < R := hK.trans_lt hR
  have hd : 0 < (R-K) * Real.log 2 := mul_pos (sub_pos.mpr hR) (Real.log_pos (by norm_num))
  obtain ⟨N₁,hN₁⟩ := exists_nat_ge (1/R)
  obtain ⟨N₂,hN₂⟩ := exists_nat_ge (2 / (δ * ((R-K)*Real.log 2)))
  refine ⟨max N₁ N₂,fun n hn => ?_⟩
  have hn₁ : 1/R ≤ (n : ℝ) := hN₁.trans (by exact_mod_cast (le_max_left N₁ N₂).trans hn)
  have hn₂ : 2 / (δ * ((R-K)*Real.log 2)) ≤ (n : ℝ) :=
    hN₂.trans (by exact_mod_cast (le_max_right N₁ N₂).trans hn)
  have hbig := (div_le_iff₀ hR₀).mp hn₁
  have hpow : (2 : ℝ) ≤ (2 : ℝ)^((n : ℝ)*R) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hbig
  have hM : (1/2 : ℝ)*(2 : ℝ)^((n : ℝ)*R) ≤ (messageCount n R : ℝ) := by
    have hfloor := Nat.sub_one_lt_floor ((2 : ℝ)^((n : ℝ)*R))
    have hc : (⌊(2 : ℝ)^((n : ℝ)*R)⌋₊ : ℝ) ≤ messageCount n R := by
      exact_mod_cast (le_max_right 1 _)
    linarith
  have hlow : (1/2 : ℝ)*(2 : ℝ)^((n : ℝ)*(R-K)) ≤
      (messageCount n R : ℝ) * (2 : ℝ)^(-((n : ℝ)*K)) := by
    rw [show (n : ℝ)*(R-K) = n*R + -(n*K) by ring, Real.rpow_add (by norm_num), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have hlin : 1/δ ≤ (1/2 : ℝ)*((n : ℝ)*(R-K)*Real.log 2) := by
    have h := (div_le_iff₀ (mul_pos hδ hd)).mp hn₂
    apply (div_le_iff₀ hδ).mpr
    nlinarith only [h]
  have hlog : (n : ℝ)*(R-K)*Real.log 2 ≤ (2 : ℝ)^((n : ℝ)*(R-K)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Real.add_one_le_exp (Real.log 2*((n : ℝ)*(R-K)))]
  have ht := hlin.trans ((mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1/2)).trans hlow)
  rw [Real.exp_neg]
  have h := Real.add_one_le_exp ((messageCount n R : ℝ) * (2 : ℝ)^(-((n : ℝ)*K)))
  have hl : 1/δ ≤ Real.exp ((messageCount n R : ℝ) * (2 : ℝ)^(-((n : ℝ)*K))) := by linarith
  exact (inv_anti₀ (by positivity) hl).trans_eq (by simp)

private theorem exists_le_of_finite_expectation_le (P : ProbDist A) (cost : A → ℝ)
    {ε : ℝ} (h : ∑ a, P.pmf a * cost a ≤ ε) : ∃ a, cost a ≤ ε := by
  by_contra! hbad
  have hpos : ∃ a, 0 < P.pmf a := by
    by_contra! hzero
    have hz (a : A) : P.pmf a = 0 := (hzero a).antisymm (P.nonneg a)
    simpa [hz] using P.sum_one
  obtain ⟨a,ha⟩ := hpos
  have hsum : (∑ a, P.pmf a * ε) < ∑ a, P.pmf a * cost a :=
    Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hbad a).le (P.nonneg a))
      ⟨a,Finset.mem_univ a,mul_lt_mul_of_pos_left (hbad a) ha⟩
  rw [← Finset.sum_mul, P.sum_one, one_mul] at hsum
  exact (not_lt_of_ge h) hsum

private noncomputable def conditionalTypicalFiber (Q : ProbDist (A × B)) (n : ℕ) (δ : ℝ) (v : Fin n → B) :
    Finset (Fin n → A) :=
  Finset.univ.filter fun x => (x,v) ∈ jointTypicalSet Q n δ

private theorem conditionalTypicalFiber_card_le (Q : ProbDist (A × B)) (n : ℕ) (δ : ℝ)
    (v : Fin n → B) : ((conditionalTypicalFiber Q n δ v).card : ℝ) ≤
      (2 : ℝ)^((n : ℝ)*(condEntropy Q+2*δ)) := by
  let T := conditionalTypicalFiber Q n δ v
  change (T.card : ℝ) ≤ _
  by_cases he : T.Nonempty
  · obtain ⟨u,hu⟩ := he
    have hdef (x : Fin n → A) (hx : x ∈ T) : (x,v) ∈ jointTypicalSet Q n δ := (Finset.mem_filter.mp hx).2
    have hV := (mem_jointTypicalSet.mp (hdef u hu)).2.1
    have hV' : (iidDist Q.snd n).pmf v ≤ (2 : ℝ)^(-((n : ℝ)*(shannonEntropy Q.snd-δ))) := by
      simp only [weakTypicalSet,Finset.mem_filter,Finset.mem_univ,true_and] at hV
      exact hV.2
    have hcut : (T.card : ℝ)*(2 : ℝ)^(-((n : ℝ)*(shannonEntropy Q+δ))) ≤ (iidDist Q.snd n).pmf v := by
      calc
        _ = ∑ _x ∈ T, (2 : ℝ)^(-((n : ℝ)*(shannonEntropy Q+δ))) := by
          rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ ∑ x ∈ T, (jointIidDist Q n).pmf (x,v) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h := (mem_jointTypicalSet.mp (hdef x hx)).2.2
          simp only [weakTypicalSet,Finset.mem_filter,Finset.mem_univ,true_and] at h
          exact h.1
        _ ≤ ∑ x : Fin n → A, (jointIidDist Q n).pmf (x,v) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => (jointIidDist Q n).nonneg _)
        _ = _ := by rw [← jointIidDist_snd]; rfl
    have hpow : 0 < (2 : ℝ)^(-((n : ℝ)*(shannonEntropy Q+δ))) := by positivity
    calc
      _ ≤ (2 : ℝ)^(-((n : ℝ)*(shannonEntropy Q.snd-δ))) /
          (2 : ℝ)^(-((n : ℝ)*(shannonEntropy Q+δ))) :=
        (le_div_iff₀ hpow).mpr (hcut.trans hV')
      _ = _ := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),condEntropy]
        congr 1
        ring
  · simp only [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,Nat.cast_zero]
    positivity

private theorem jointTypicalSet_outside_small (P : ProbDist (A × B)) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, outsideMass (jointIidDist P n) (jointTypicalSet P n δ) ≤ ε := by
  obtain ⟨N,hN⟩ := joint_aep_prob_tendsto_one P hδ hε
  exact ⟨N,fun n hn => by rw [outsideMass_eq_one_sub]; linarith only [hN n hn]⟩

private noncomputable def fiberLabel (Q : ProbDist (A × B)) (n : ℕ) (δ R : ℝ)
    (v : Fin n → B) (h : (conditionalTypicalFiber Q n δ v).card ≤ messageCount n R) :
    conditionalTypicalFiber Q n δ v ↪ Fin (messageCount n R) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa only [Fintype.card_coe] using h))

private noncomputable def encodeFiber (Q : ProbDist (A × B)) (n : ℕ) (δ R : ℝ)
    (v : Fin n → B) (h : (conditionalTypicalFiber Q n δ v).card ≤ messageCount n R)
    (u : Fin n → A) : Fin (messageCount n R) :=
  if hu : u ∈ conditionalTypicalFiber Q n δ v then fiberLabel Q n δ R v h ⟨u,hu⟩
  else ⟨0,Nat.zero_lt_one.trans_le (le_max_left _ _)⟩

private noncomputable def decodeFiber [Nonempty A] (Q : ProbDist (A × B)) (n : ℕ) (δ R : ℝ)
    (v : Fin n → B) (h : (conditionalTypicalFiber Q n δ v).card ≤ messageCount n R)
    (j : Fin (messageCount n R)) : Fin n → A :=
  if hj : ∃ u : conditionalTypicalFiber Q n δ v, fiberLabel Q n δ R v h u = j then hj.choose.val
  else fun _ => Classical.arbitrary A

private theorem decodeFiber_encodeFiber [Nonempty A] (Q : ProbDist (A × B)) (n : ℕ) (δ R : ℝ)
    (v : Fin n → B) (h : (conditionalTypicalFiber Q n δ v).card ≤ messageCount n R)
    (u : Fin n → A) (hu : (u,v) ∈ jointTypicalSet Q n δ) :
    decodeFiber Q n δ R v h (encodeFiber Q n δ R v h u) = u := by
  have hm : u ∈ conditionalTypicalFiber Q n δ v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
  rw [encodeFiber,dite_eq_left hm]
  have he : ∃ u' : conditionalTypicalFiber Q n δ v,
      fiberLabel Q n δ R v h u' = fiberLabel Q n δ R v h ⟨u,hm⟩ := ⟨⟨u,hm⟩,rfl⟩
  rw [decodeFiber,dite_eq_left he]
  exact congrArg Subtype.val ((fiberLabel Q n δ R v h).injective he.choose_spec)

private theorem conditionalTypicalFiber_card_messageCount
    (Q : ProbDist (A × B)) (n : ℕ) {δ R : ℝ} (hr : condEntropy Q + 2*δ ≤ R) (v : Fin n → B) :
    (conditionalTypicalFiber Q n δ v).card ≤ messageCount n R := by
  apply le_trans (Nat.le_floor ?_) (le_max_right _ _)
  exact (conditionalTypicalFiber_card_le Q n δ v).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)))

end Typical

private noncomputable def uncoveredSourceMass {S A : Type*} [Fintype S] [Fintype A]
    (P : ProbDist S) {n M : ℕ} (T : Finset ((Fin n → S) × (Fin n → A)))
    (book : Fin M → Fin n → A) : ℝ :=
  ∑ x : Fin n → S, (iidDist P n).pmf x *
    (if ∀ m : Fin M, (x, book m) ∉ T then (1 : ℝ) else 0)

private theorem choose_grayWyner_codebook {S A : Type*} [Fintype S] [Fintype A]
    (P : ProbDist S) (Q : ProbDist (S × A)) (hP : Q.fst = P)
    (n M : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (T : Finset ((Fin n → S) × (Fin n → A)))
    (hT : T ⊆ jointTypicalSet Q n δ) :
    ∃ book : Fin M → Fin n → A, uncoveredSourceMass P T book ≤
      outsideMass (jointIidDist Q n) T +
        Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (mutualInfo Q + 3 * δ))))) := by
  apply exists_le_of_finite_expectation_le (codebookDist Q.snd n M) (uncoveredSourceMass P T)
  subst P
  rw [outsideMass_eq_one_sub]
  exact covering_lemma_subset Q n M hδ T hT

section Source

variable {U V A : Type*} [Fintype U] [Fintype V] [Fintype A]
variable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]

set_option maxHeartbeats 1200000 in
/-- The direct lossless Gray–Wyner theorem at a single auxiliary and strict
rate inequalities, with joint block reconstruction error. -/
theorem grayWynerBlockAchievable_of_lt (P : ProbDist (U × V))
    (Q : ProbDist ((U × V) × A)) (hP : Q.fst = P) (r : Rates)
    (h₀ : mutualInfo Q < r 0)
    (h₁ : condEntropy (Q.map (fun z => (z.1.1,z.2))) < r 1)
    (h₂ : condEntropy (Q.map (fun z => (z.1.2,z.2))) < r 2) :
    IsGrayWynerBlockAchievable P r := by
  let Q₁ := Q.map (fun z => (z.1.1,z.2))
  let Q₂ := Q.map (fun z => (z.1.2,z.2))
  let δ := min ((r 0 - mutualInfo Q) / 4)
    (min ((r 1 - condEntropy Q₁) / 4) ((r 2 - condEntropy Q₂) / 4))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min
    (by dsimp only [Q₁,Q₂]; linarith) (by dsimp only [Q₁,Q₂]; linarith))
  have hr₀ : mutualInfo Q + 3*δ < r 0 := by
    have hd : δ ≤ (r 0 - mutualInfo Q) / 4 := min_le_left _ _
    linarith
  have hr₁ : condEntropy Q₁ + 2*δ ≤ r 1 := by
    have hd : δ ≤ (r 1 - condEntropy Q₁) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr₂ : condEntropy Q₂ + 2*δ ≤ r 2 := by
    have hd : δ ≤ (r 2 - condEntropy Q₂) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨?_,fun ε hε => ?_⟩
  · intro i
    fin_cases i
    · exact (mutualInfo_nonneg _).trans h₀.le
    · exact (condEntropy_nonneg _).trans h₁.le
    · exact (condEntropy_nonneg _).trans h₂.le
  let η := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨N₀,hN₀⟩ := jointTypicalSet_outside_small Q hδ hη
  obtain ⟨N₁,hN₁⟩ := jointTypicalSet_outside_small Q₁ hδ hη
  obtain ⟨N₂,hN₂⟩ := jointTypicalSet_outside_small Q₂ hδ hη
  obtain ⟨N₃,hN₃⟩ := covering_gap_decay
    (add_nonneg (mutualInfo_nonneg Q) (by positivity : 0 ≤ 3*δ)) hr₀ hη
  refine ⟨max N₀ (max N₁ (max N₂ N₃)),fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let T₀ := jointTypicalSet Q n δ
  let f₁ (x : (Fin n → U × V) × (Fin n → A)) : (Fin n → U) × (Fin n → A) :=
    (fun i => (x.1 i).1,x.2)
  let f₂ (x : (Fin n → U × V) × (Fin n → A)) : (Fin n → V) × (Fin n → A) :=
    (fun i => (x.1 i).2,x.2)
  let T₁ := Finset.univ.filter (fun x => f₁ x ∈ jointTypicalSet Q₁ n δ)
  let T₂ := Finset.univ.filter (fun x => f₂ x ∈ jointTypicalSet Q₂ n δ)
  let T := T₀ ∩ T₁ ∩ T₂
  have hT : T ⊆ jointTypicalSet Q n δ :=
    fun _ h => (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1
  have ht₁ : outsideMass (jointIidDist Q n) T₁ ≤ η := by
    have hmap : (jointIidDist Q n).map f₁ = jointIidDist Q₁ n :=
      jointIidDist_map_first Q (Prod.fst : U × V → U) n
    calc
      outsideMass (jointIidDist Q n) T₁ = outsideMass ((jointIidDist Q n).map f₁)
          (jointTypicalSet Q₁ n δ) := by
        refine (congrArg (outsideMass (jointIidDist Q n)) ?_).trans
          (outsideMass_pullback (jointIidDist Q n) f₁ (jointTypicalSet Q₁ n δ))
        ext x
        simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and]
      _ ≤ η := hmap ▸ hN₁ n hn1
  have ht₂ : outsideMass (jointIidDist Q n) T₂ ≤ η := by
    have hmap : (jointIidDist Q n).map f₂ = jointIidDist Q₂ n :=
      jointIidDist_map_first Q (Prod.snd : U × V → V) n
    calc
      outsideMass (jointIidDist Q n) T₂ = outsideMass ((jointIidDist Q n).map f₂)
          (jointTypicalSet Q₂ n δ) := by
        refine (congrArg (outsideMass (jointIidDist Q n)) ?_).trans
          (outsideMass_pullback (jointIidDist Q n) f₂ (jointTypicalSet Q₂ n δ))
        ext x
        simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and]
      _ ≤ η := hmap ▸ hN₂ n hn2
  have hsmall : outsideMass (jointIidDist Q n) T ≤ 3 * η := by
    calc
      outsideMass (jointIidDist Q n) T ≤ outsideMass (jointIidDist Q n) T₀ +
          outsideMass (jointIidDist Q n) T₁ + outsideMass (jointIidDist Q n) T₂ := by
        simpa only [T] using outsideMass_inter_three (jointIidDist Q n) T₀ T₁ T₂
      _ ≤ η + η + η := add_le_add (add_le_add (hN₀ n hn0) ht₁) ht₂
      _ = 3 * η := by ring
  let M₀ := messageCount n (r 0)
  let M₁ := messageCount n (r 1)
  let M₂ := messageCount n (r 2)
  obtain ⟨book,hbook⟩ := choose_grayWyner_codebook P Q hP n M₀ hδ.le T hT
  have hdecay : Real.exp (-((M₀ : ℝ) * (2 : ℝ)^(-((n : ℝ)*(mutualInfo Q+3*δ))))) ≤ η :=
    hN₃ n hn3
  have hbookε : uncoveredSourceMass P T book ≤ ε := by
    have h := hbook.trans (add_le_add hsmall hdecay)
    have hη₄ : 3 * η + η = ε := by dsimp only [η]; ring
    exact h.trans_eq hη₄
  let enc₀ (x : Fin n → U × V) : Fin M₀ :=
    if h : ∃ m : Fin M₀, (x,book m) ∈ T then h.choose
    else ⟨0,Nat.zero_lt_one.trans_le (le_max_left _ _)⟩
  let hF₁ (v : Fin n → A) := conditionalTypicalFiber_card_messageCount Q₁ n hr₁ v
  let hF₂ (v : Fin n → A) := conditionalTypicalFiber_card_messageCount Q₂ n hr₂ v
  let S : GrayWynerCode U V n M₀ M₁ M₂ :=
    ⟨fun x =>
      let v := book (enc₀ x)
      (enc₀ x,encodeFiber Q₁ n δ (r 1) v (hF₁ v) (fun i => (x i).1),
        encodeFiber Q₂ n δ (r 2) v (hF₂ v) (fun i => (x i).2)),
     fun p => decodeFiber Q₁ n δ (r 1) (book p.1) (hF₁ (book p.1)) p.2,
     fun p => decodeFiber Q₂ n δ (r 2) (book p.1) (hF₂ (book p.1)) p.2⟩
  refine ⟨S,?_⟩
  refine le_trans ?_ hbookε
  unfold GrayWynerCode.error uncoveredSourceMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : ∃ m : Fin M₀, (x,book m) ∈ T
  · have hmem : (x,book (enc₀ x)) ∈ T := by
      dsimp only [enc₀]
      rw [dite_eq_left hx]
      exact hx.choose_spec
    have hmem' := Finset.mem_inter.mp hmem
    have htyp₁ : f₁ (x,book (enc₀ x)) ∈ jointTypicalSet Q₁ n δ :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hmem'.1).2).2
    have htyp₂ : f₂ (x,book (enc₀ x)) ∈ jointTypicalSet Q₂ n δ :=
      (Finset.mem_filter.mp hmem'.2).2
    have h₁ : S.decode₁ ((S.encode x).1,(S.encode x).2.1) = fun i => (x i).1 :=
      decodeFiber_encodeFiber Q₁ n δ (r 1) _ _ _ htyp₁
    have h₂ : S.decode₂ ((S.encode x).1,(S.encode x).2.2) = fun i => (x i).2 :=
      decodeFiber_encodeFiber Q₂ n δ (r 2) _ _ _ htyp₂
    rw [ite_eq_left ⟨h₁,h₂⟩,mul_zero]
    split_ifs
    · simpa only [mul_one] using (iidDist P n).nonneg x
    · simp only [mul_zero, le_refl]
  · have hn : ∀ m : Fin M₀, (x,book m) ∉ T := fun m hm => hx ⟨m,hm⟩
    rw [ite_eq_left hn,mul_one]
    split_ifs
    · simpa only [mul_zero] using (iidDist P n).nonneg x
    · simp only [iidDist, mul_one, le_refl]

/-- Block-error Gray–Wyner achievability, discharging the source coding premise
of Proposition 1. Positive coordinate slack is taken to zero in the closed
source rate region. -/
theorem elGamalKim2011GrayWynerDirect_verified (P : ProbDist (U × V)) :
    CitedElGamalKim2011GrayWynerDirect P := by
  intro r hr
  obtain ⟨m,Q,hP,h₀,h₁,h₂⟩ := hr
  let g (t : ℝ) : Rates := fun j => r j + t
  have hg : Continuous g := by
    apply continuous_pi
    exact fun j => continuous_const.add continuous_id
  have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact (le_rfl : (0 : ℝ) ≤ 0)
  have him := mem_closure_image hg.continuousAt hz
  have he : g 0 = r := by funext j; simp [g]
  rw [he] at him
  refine closure_mono ?_ him
  rintro _ ⟨t,ht,rfl⟩
  exact grayWynerBlockAchievable_of_lt P Q hP (g t)
    (h₀.trans_lt (lt_add_of_pos_right _ ht))
    (h₁.trans_lt (lt_add_of_pos_right _ ht))
    (h₂.trans_lt (lt_add_of_pos_right _ ht))

end Source

section Operational

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
variable [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]

/-- Proposition 1, including the operational comparison for zero-rate pipes,
with no coding theorem hypotheses. -/
theorem separation_operational_order_verified
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P) :
    trivialSeparationRatio P W ≤ separationRatio P W ∧
      separationRatio P W ≤ optimalBcTransmissionRatio P W :=
  separation_operational_order P W hH (elGamalKim2011GrayWynerDirect_verified P)

/-- Theorem 5(1) with its source coding premise proved. -/
theorem superposition_separation_order_verified
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (channel : CitedKornerMarton1977Achievability W)
    (channelSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    max (superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0)
      (superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0) ≤
      trivialSeparationRatio P W ∧ trivialSeparationRatio P W ≤ separationRatio P W ∧
      separationRatio P W ≤ optimalBcTransmissionRatio P W :=
  superposition_separation_order P W hH (elGamalKim2011GrayWynerDirect_verified P) channel channelSwap

/-- Theorem 5(3)'s additive stability sandwich with only the degraded-message
channel theorem as an explicit coding premise. -/
theorem operationalSeparationGap_sandwich_verified
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (channel : CitedKornerMarton1977Achievability W)
    (channelSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    let R := optimalBcTransmissionRatio P W
    let G := max (superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0)
      (superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0)
    let D := min (moreCapableDefect (marginalFst W) (marginalSnd W))
      (moreCapableDefect (marginalSnd W) (marginalFst W))
    0 ≤ R - separationRatio P W ∧
      R - separationRatio P W ≤ R - G ∧ R - G ≤ D / shannonEntropy P :=
  operationalSeparationGap_sandwich P W hH (elGamalKim2011GrayWynerDirect_verified P) channel channelSwap

/-- Theorem 5(2) in the first receiver order with the source proof discharged. -/
theorem operationalSeparation_eq_superpositionGamma_of_moreCapable_verified
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (hm : MoreCapable (marginalFst W) (marginalSnd W))
    (channel : CitedKornerMarton1977Achievability W)
    (channelSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    let G := superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0
    optimalBcTransmissionRatio P W = G ∧ separationRatio P W = G ∧ trivialSeparationRatio P W = G :=
  operationalSeparation_eq_superpositionGamma_of_moreCapable P W hH hm
    (elGamalKim2011GrayWynerDirect_verified P) channel channelSwap

/-- Theorem 5(2) in the second receiver order with the source proof discharged. -/
theorem operationalSeparation_eq_superpositionGamma_of_moreCapable_swap_verified
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (hm : MoreCapable (marginalSnd W) (marginalFst W))
    (channel : CitedKornerMarton1977Achievability W)
    (channelSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    let G := superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0
    optimalBcTransmissionRatio P W = G ∧ separationRatio P W = G ∧ trivialSeparationRatio P W = G :=
  operationalSeparation_eq_superpositionGamma_of_moreCapable_swap P W hH hm
    (elGamalKim2011GrayWynerDirect_verified P) channel channelSwap

end Operational

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
