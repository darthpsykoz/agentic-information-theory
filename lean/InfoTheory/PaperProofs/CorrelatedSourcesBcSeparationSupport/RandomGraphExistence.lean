import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RandomGraphLimit
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite Bernoulli sampling for the rectangle and degree estimates in Theorem 2. -/

open Filter InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private noncomputable def bernoulliCube (E : Type*) [Fintype E] {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : ProbDist (E → Bool) where
  pmf ω := ∏ e : E, (ProbDist.bernoulli p hp₀ hp₁).pmf (ω e)
  nonneg ω := Finset.prod_nonneg fun e _ => (ProbDist.bernoulli p hp₀ hp₁).nonneg (ω e)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp only [ProbDist.sum_one, Finset.prod_const_one]

private noncomputable def markedCount {E : Type*} (A : Finset E) (ω : E → Bool) : ℝ :=
  ∑ e ∈ A, if ω e then 1 else 0

private theorem markedCount_eq_card {E : Type*} (A : Finset E) (ω : E → Bool) :
    markedCount A ω = ((A.filter fun e => ω e).card : ℝ) := by
  classical
  unfold markedCount
  rw [Finset.sum_boole]

private theorem bernoulliCube_mgf {E : Type*} [Fintype E] (A : Finset E)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (z : ℝ) :
    (∑ ω : E → Bool, (bernoulliCube E hp₀ hp₁).pmf ω * Real.exp (z * markedCount A ω)) =
      (1 + p * (Real.exp z - 1)) ^ A.card := by
  classical
  let f (e : E) (b : Bool) : ℝ := if e ∈ A then (if b then 1 else 0) else 0
  have hMark (ω : E → Bool) : markedCount A ω = ∑ e, f e (ω e) := by
    unfold markedCount
    simp only [f, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hMark, Finset.mul_sum, Real.exp_sum]
  change (∑ ω : E → Bool, (∏ e, (ProbDist.bernoulli p hp₀ hp₁).pmf (ω e)) *
    ∏ e, Real.exp (z * f e (ω e))) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e b => (ProbDist.bernoulli p hp₀ hp₁).pmf b * Real.exp (z * f e b))]
  have hFactor (e : E) : (∑ b : Bool, (ProbDist.bernoulli p hp₀ hp₁).pmf b * Real.exp (z * f e b)) =
      if e ∈ A then 1 + p*(Real.exp z-1) else 1 := by
    by_cases he : e ∈ A
    · simp [f, he, ProbDist.bernoulli]
      ring
    · simp [f, he, ProbDist.bernoulli]
  simp_rw [hFactor]
  rw [← Finset.prod_filter]
  simp

private theorem bernoulliCube_exponential_tail {E : Type*} [Fintype E] (A : Finset E)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (z u : ℝ) :
    (∑ ω : E → Bool, if u ≤ z * markedCount A ω then (bernoulliCube E hp₀ hp₁).pmf ω else 0) ≤
      Real.exp ((A.card : ℝ) * p * (Real.exp z - 1) - u) := by
  classical
  let P := bernoulliCube E hp₀ hp₁
  have hbase : 0 ≤ 1 + p*(Real.exp z-1) := by
    nlinarith [Real.exp_pos z, mul_nonneg hp₀ (Real.exp_pos z).le]
  calc
    _ ≤ Real.exp (-u) * (∑ ω : E → Bool, P.pmf ω * Real.exp (z * markedCount A ω)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      change (if u ≤ z * markedCount A ω then P.pmf ω else 0) ≤ _
      split_ifs with h
      · exact le_mul_of_one_le_right (P.nonneg _) (Real.one_le_exp (by linarith))
      · exact mul_nonneg (P.nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-u) * (1 + p*(Real.exp z-1))^A.card := by
      rw [bernoulliCube_mgf]
    _ ≤ Real.exp (-u) * (Real.exp (p*(Real.exp z-1)))^A.card := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase (by simpa only [add_comm] using Real.add_one_le_exp (p*(Real.exp z-1))) _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

private theorem bernoulliCube_upper_degree {E : Type*} [Fintype E] (A : Finset E)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∑ ω : E → Bool, if 3 * ((A.card : ℝ) * p) ≤ markedCount A ω
      then (bernoulliCube E hp₀ hp₁).pmf ω else 0) ≤ Real.exp (-((A.card : ℝ) * p)) := by
  classical
  have h := bernoulliCube_exponential_tail A hp₀ hp₁ 1 (3 * ((A.card : ℝ) * p))
  simp only [one_mul] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hExp : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  have hm : 0 ≤ (A.card : ℝ)*p := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hExp hm]

private theorem bernoulliCube_lower_degree {E : Type*} [Fintype E] (A : Finset E)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∑ ω : E → Bool, if markedCount A ω ≤ (A.card : ℝ) * p / 4
      then (bernoulliCube E hp₀ hp₁).pmf ω else 0) ≤ Real.exp (-((A.card : ℝ) * p / 4)) := by
  classical
  have hExp : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact inv_le_comm₀ (Real.exp_pos _) (by norm_num) |>.mpr (by linarith [Real.add_one_le_exp 1])
  have h := bernoulliCube_exponential_tail A hp₀ hp₁ (-1) (-((A.card : ℝ) * p / 4))
  simp only [neg_mul,one_mul,neg_le_neg_iff] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hm : 0 ≤ (A.card : ℝ)*p := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hExp hm]

private theorem finite_bad_event_avoidance {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : ProbDist Ω) (bad : ι → Ω → Prop) (upper : ι → ℝ)
    (hbound : ∀ i, (∑ ω : Ω, if bad i ω then P.pmf ω else 0) ≤ upper i)
    (hclose : ∑ i, upper i < 1) : ∃ ω, ∀ i, ¬ bad i ω := by
  classical
  by_contra! h
  apply (not_lt_of_ge ?_) hclose
  calc
    1 = ∑ ω, P.pmf ω := P.sum_one.symm
    _ ≤ ∑ ω, ∑ i, if bad i ω then P.pmf ω else 0 := by
      refine Finset.sum_le_sum fun ω _ => ?_
      obtain ⟨i, hi⟩ := h ω
      have hi' := Finset.single_le_sum (f := fun j => if bad j ω then P.pmf ω else 0)
        (fun j _ => by split_ifs; exact P.nonneg ω; exact le_rfl) (Finset.mem_univ i)
      simpa [hi] using hi'
    _ ≤ ∑ i, upper i := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i _ => hbound i

noncomputable local instance (M : ℕ) : DecidableEq (Fin M × Fin M) := Classical.decEq _

private noncomputable def rectangleThreshold (M s r : ℕ) (p : ℝ) : ℝ :=
  10 * max ((s : ℝ) * r * p) ((s : ℝ)+r) * log2 (M : ℝ)

private theorem log2_ge_one {M : ℕ} (hM : 2 ≤ M) : 1 ≤ log2 (M : ℝ) := by
  have h := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≤ M by exact_mod_cast hM)
  unfold log2
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by simpa using h)

private theorem log_le_log2 {M : ℕ} (hM : 2 ≤ M) : Real.log (M : ℝ) ≤ log2 (M : ℝ) := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast (show 1 ≤ M by omega))
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by nlinarith)

private theorem exp_neg_four_log {M : ℕ} (hM : 2 ≤ M) :
    Real.exp (-4 * Real.log (M : ℝ)) = ((M : ℝ)^4)⁻¹ := by
  have hpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [show -4 * Real.log (M : ℝ) = -((4 : ℕ) * Real.log (M : ℝ)) by norm_num,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]

private theorem bernoulliCube_rectangle_tail {M : ℕ} (hM : 2 ≤ M)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S T : Finset (Fin M)) :
    (∑ ω : Fin M × Fin M → Bool, if rectangleThreshold M S.card T.card p ≤ markedCount (S ×ˢ T) ω
      then (bernoulliCube (Fin M × Fin M) hp₀ hp₁).pmf ω else 0) ≤
      (((M : ℝ)^4)⁻¹) ^ (S.card + T.card) := by
  classical
  let a : ℝ := (S.card : ℝ) * T.card * p
  let b : ℝ := (S.card : ℝ) + T.card
  let K := rectangleThreshold M S.card T.card p
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hK₁ : 4 * a ≤ K := by
    have h := mul_le_mul_of_nonneg_right (le_max_left a b) (show 0 ≤ 10 * log2 (M : ℝ) by
      linarith [log2_ge_one hM])
    show 4 * a ≤ 10 * max a b * log2 (M : ℝ)
    nlinarith [mul_nonneg ha (show 0 ≤ log2 (M : ℝ) - 1 by linarith [log2_ge_one hM])]
  have hK₂ : 4 * (b * Real.log (M : ℝ)) ≤ K/2 := by
    have h := mul_le_mul_of_nonneg_right (le_max_right a b) (show 0 ≤ 5 * log2 (M : ℝ) by
      linarith [log2_ge_one hM])
    have h' := mul_le_mul_of_nonneg_left (log_le_log2 hM) hb
    have h'' := mul_nonneg hb (show 0 ≤ log2 (M : ℝ) by linarith [log2_ge_one hM])
    change _ ≤ (10 * max a b * log2 (M : ℝ))/2
    nlinarith only [h,h',h'']
  have hExp : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  have h := bernoulliCube_exponential_tail (S ×ˢ T) hp₀ hp₁ 1 K
  simp only [one_mul, Finset.card_product, Nat.cast_mul] at h
  refine h.trans ?_
  rw [← exp_neg_four_log hM, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  change a * (Real.exp 1 - 1) - K ≤ _
  push_cast
  change _ ≤ b * (-4 * Real.log (M : ℝ))
  nlinarith only [hK₁,hK₂,mul_le_mul_of_nonneg_left hExp ha]

private noncomputable def nonemptySubsetWeight {M : ℕ} (S : Finset (Fin M)) : ℝ :=
  if S.Nonempty then (((M : ℝ)^4)⁻¹)^S.card else 0

private theorem nonemptySubsetWeight_nonneg {M : ℕ} (S : Finset (Fin M)) :
    0 ≤ nonemptySubsetWeight S := by unfold nonemptySubsetWeight; split_ifs <;> positivity

private theorem nonemptySubsetWeight_sum {M : ℕ} (hM : 2 ≤ M) :
    (∑ S : Finset (Fin M), nonemptySubsetWeight S) ≤ 2 / (M : ℝ)^2 := by
  classical
  let m : ℝ := M
  let a := (m^4)⁻¹
  have hm : (2 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hM
  have hm₀ : 0 < m := by linarith
  have hMpow : 1 ≤ m^3 := by nlinarith [show 0 ≤ (m-1)*(m^2+m+1) by exact mul_nonneg (by linarith) (by positivity)]
  have ha : 0 ≤ m*a := by dsimp [a]; positivity
  have ha' : m*a = 1/m^3 := by dsimp [a]; field_simp
  have ha₁ : m*a ≤ 1 := by rw [ha']; exact (div_le_one (by positivity)).mpr hMpow
  have hset : (Finset.univ : Finset (Finset (Fin M))) = (Finset.univ : Finset (Fin M)).powerset := by
    ext S
    simp
  rw [hset]
  simp only [nonemptySubsetWeight, ← Finset.card_pos]
  change (∑ S ∈ (Finset.univ : Finset (Fin M)).powerset, (fun k : ℕ => if 0 < k then a^k else 0) S.card) ≤ _
  rw [Finset.sum_powerset_apply_card (fun k : ℕ => if 0 < k then a^k else 0)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ ∑ _k ∈ Finset.range (M+1), m*a := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hk
      · have ht : ((M.choose k : ℕ) : ℝ) ≤ m^k := by dsimp [m]; exact_mod_cast Nat.choose_le_pow M k
        calc
          _ ≤ (m^k)*a^k := mul_le_mul_of_nonneg_right ht (by dsimp [a]; positivity)
          _ = (m*a)^k := (mul_pow _ _ _).symm
          _ ≤ m*a := by
            exact (by simpa only [pow_one] using pow_le_pow_of_le_one ha ha₁ (show 1 ≤ k by omega))
      · simp [ha]
    _ = (m+1)*(m*a) := by simp [m]
    _ ≤ 2 / m^2 := by
      rw [ha']
      have h : (m+1)*(1/m^3) = (m+1)/(m^3) := by ring
      rw [h, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg m) (show 0 ≤ m-1 by linarith)]

private def vertexStar {M : ℕ} : Fin M ⊕ Fin M → Finset (Fin M × Fin M)
  | .inl u => {u} ×ˢ Finset.univ
  | .inr v => Finset.univ ×ˢ {v}

private theorem vertexStar_card {M : ℕ} (v : Fin M ⊕ Fin M) : (vertexStar v).card = M := by
  cases v <;> simp [vertexStar]

private def sampledEdges {M : ℕ} (ω : Fin M × Fin M → Bool) : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun e => ω e

private theorem markedCount_star_eq {M : ℕ} (v : Fin M ⊕ Fin M) (ω : Fin M × Fin M → Bool) :
    markedCount (vertexStar v) ω = (
      ((sampledEdges ω).filter fun e => Sum.elim (fun u => e.1 = u) (fun w => e.2 = w) v).card : ℝ) := by
  rw [markedCount_eq_card]
  congr 2
  cases v <;> ext e <;> rcases e with ⟨u,w⟩ <;>
    simp only [vertexStar, sampledEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, true_and, and_true, Sum.elim_inl, Sum.elim_inr] <;> grind

private theorem markedCount_rectangle_eq {M : ℕ} (S T : Finset (Fin M)) (ω : Fin M × Fin M → Bool) :
    markedCount (S ×ˢ T) ω = ((edgeRectangle (sampledEdges ω) S T).card : ℝ) := by
  rw [markedCount_eq_card]
  congr 2
  ext e
  simp [edgeRectangle, sampledEdges, and_comm]

/-- A specific independent Bernoulli graph outcome satisfying all degree and rectangle bounds.
The degree window by fixed positive factors suffices for the exact normalized entropy limits. -/
theorem exists_randomGraph_good_outcome {M : ℕ} (hM : 2 ≤ M) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hmean : 4 * Real.log (M : ℝ) ≤ (M : ℝ) * p / 4) :
    ∃ ω : Fin M × Fin M → Bool,
      (∀ v : Fin M ⊕ Fin M,
        (M : ℝ) * p / 4 ≤ markedCount (vertexStar v) ω ∧ markedCount (vertexStar v) ω ≤ 3*(M : ℝ)*p) ∧
      ∀ S T : Finset (Fin M), S.Nonempty → T.Nonempty →
        ((edgeRectangle (sampledEdges ω) S T).card : ℝ) ≤ rectangleThreshold M S.card T.card p := by
  classical
  let Ω := Fin M × Fin M → Bool
  let J := (Bool × (Fin M ⊕ Fin M)) ⊕ (Finset (Fin M) × Finset (Fin M))
  let P := bernoulliCube (Fin M × Fin M) hp₀ hp₁
  let μ := (M : ℝ)*p
  let a := (((M : ℝ)^4)⁻¹)
  let bad : J → Ω → Prop := Sum.elim
    (fun (b,v) ω => if b then 3*μ ≤ markedCount (vertexStar v) ω else markedCount (vertexStar v) ω ≤ μ/4)
    (fun (S,T) ω => S.Nonempty ∧ T.Nonempty ∧ rectangleThreshold M S.card T.card p ≤ markedCount (S ×ˢ T) ω)
  let upper : J → ℝ := Sum.elim (fun _ => a) (fun (S,T) => nonemptySubsetWeight S * nonemptySubsetWeight T)
  have hdegree : Real.exp (-(μ/4)) ≤ a := by
    dsimp only [a]
    rw [← exp_neg_four_log hM]
    exact Real.exp_le_exp.mpr (by linarith)
  have hb (j : J) : (∑ ω : Ω, if bad j ω then P.pmf ω else 0) ≤ upper j := by
    rcases j with ⟨b,v⟩ | ⟨S,T⟩
    · cases b
      · change (∑ ω : Ω, if markedCount (vertexStar v) ω ≤ μ/4 then P.pmf ω else 0) ≤ a
        have h := bernoulliCube_lower_degree (vertexStar v) hp₀ hp₁
        rw [vertexStar_card] at h
        exact h.trans hdegree
      · change (∑ ω : Ω, if 3*μ ≤ markedCount (vertexStar v) ω then P.pmf ω else 0) ≤ a
        have h := bernoulliCube_upper_degree (vertexStar v) hp₀ hp₁
        rw [vertexStar_card] at h
        have hμ : 0 ≤ μ := by dsimp [μ]; positivity
        exact h.trans ((Real.exp_le_exp.mpr (show -μ ≤ -(μ/4) by linarith)).trans hdegree)
    · simp only [bad, upper, Sum.elim_inr]
      by_cases hS : S.Nonempty
      · by_cases hT : T.Nonempty
        · simp only [hS,hT,true_and,nonemptySubsetWeight,ite_true,← pow_add]
          exact bernoulliCube_rectangle_tail hM hp₀ hp₁ S T
        · simp [hT, nonemptySubsetWeight]
      · simp [hS, nonemptySubsetWeight]
  have htotal : ∑ j, upper j < 1 := by
    have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hM₀ : (0 : ℝ) < M := by linarith
    have hbound := nonemptySubsetWeight_sum hM
    have hx : (∑ S : Finset (Fin M), nonemptySubsetWeight S) * (∑ T : Finset (Fin M), nonemptySubsetWeight T) ≤
        (2 / (M : ℝ)^2)^2 := by
      rw [pow_two]
      exact mul_le_mul hbound hbound (Finset.sum_nonneg fun _ _ => nonemptySubsetWeight_nonneg _)
        (by positivity)
    have hsum : (∑ j : J, upper j) = 4*(M : ℝ)*a +
        (∑ S : Finset (Fin M), nonemptySubsetWeight S) * (∑ T : Finset (Fin M), nonemptySubsetWeight T) := by
      rw [Fintype.sum_sum_type]
      simp only [upper, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      push_cast
      ring
    rw [hsum]
    have hfirst : 4*(M : ℝ)*a ≤ 1/2 := by
      dsimp [a]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h₁ : 8 ≤ (M : ℝ)^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hM' 3]
      nlinarith [mul_nonneg hM₀.le (show 0 ≤ (M : ℝ)^3-8 by linarith)]
    have hsecond : (2 / (M : ℝ)^2)^2 ≤ 1/4 := by
      have h₁ : 2 / (M : ℝ)^2 ≤ 1/2 := by
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans (by norm_num)
    linarith
  obtain ⟨ω,hω⟩ := finite_bad_event_avoidance P bad upper hb htotal
  refine ⟨ω,fun v => ?_,fun S T hS hT => ?_⟩
  · have hl := hω (.inl (false,v))
    have hu := hω (.inl (true,v))
    exact ⟨(lt_of_not_ge hl).le,by have h : markedCount (vertexStar v) ω < 3*μ := lt_of_not_ge hu; linarith⟩
  · have h := hω (.inr (S,T))
    change ¬ (S.Nonempty ∧ T.Nonempty ∧ _) at h
    rw [← markedCount_rectangle_eq]
    exact (lt_of_not_ge (fun hf => h ⟨hS,hT,hf⟩)).le

private noncomputable def degree {M : ℕ} (G : Finset (Fin M × Fin M)) (v : Fin M ⊕ Fin M) : ℕ :=
  (G.filter fun e => Sum.elim (fun u => e.1 = u) (fun w => e.2 = w) v).card

private theorem degree_left_eq {M : ℕ} (G : Finset (Fin M × Fin M)) (u : Fin M) :
    degree G (.inl u) = (G.filter fun e => e.1 = u).card := by
  unfold degree
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

private theorem degree_right_eq {M : ℕ} (G : Finset (Fin M × Fin M)) (v : Fin M) :
    degree G (.inr v) = (G.filter fun e => e.2 = v).card := by
  unfold degree
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

private theorem sum_left_degrees {M : ℕ} (G : Finset (Fin M × Fin M)) :
    (∑ u : Fin M, degree G (.inl u)) = G.card := by
  convert (Finset.card_eq_sum_card_fiberwise (s := G) (t := Finset.univ)
    (f := Prod.fst) (fun _ _ => Finset.mem_univ _)).symm using 2
  exact degree_left_eq _ _

private theorem rectangle_card_lt_degree_sum {M : ℕ} (G : Finset (Fin M × Fin M))
    (S T : Finset (Fin M)) :
    (edgeRectangle G S T).card ≤ ∑ u ∈ S, degree G (.inl u) := by
  have hmap : ∀ e ∈ edgeRectangle G S T, e.1 ∈ S := by
    intro e he
    exact ((Finset.mem_filter.mp he).2).1
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) hmap]
  apply Finset.sum_le_sum
  intro u _
  refine Finset.card_le_card ?_
  intro e he
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
    (Finset.mem_filter.mp he).2⟩

private theorem rectangle_card_lt_right_degree_sum {M : ℕ} (G : Finset (Fin M × Fin M))
    (S T : Finset (Fin M)) :
    (edgeRectangle G S T).card ≤ ∑ w ∈ T, degree G (.inr w) := by
  have hmap : ∀ e ∈ edgeRectangle G S T, e.2 ∈ T := by
    intro e he
    exact ((Finset.mem_filter.mp he).2).2
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) hmap]
  apply Finset.sum_le_sum
  intro w _
  refine Finset.card_le_card ?_
  intro e he
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
    (Finset.mem_filter.mp he).2⟩

private theorem fst_edgeSource_mass {M : ℕ} {G : Finset (Fin M × Fin M)} (hG : G.Nonempty) (u : Fin M) :
    (edgeSource G hG).fst.pmf u = (degree G (.inl u) : ℝ) / G.card := by
  classical
  let T := Finset.univ.filter (fun v : Fin M => (u,v) ∈ G)
  have hCard : T.card = (G.filter fun e => e.1 = u).card := by
    apply Finset.card_bij (fun v _ => (u,v))
    · intro v hv; simpa [T] using hv
    · intro _ _ _ _ h; simpa using h
    · rintro ⟨x,v⟩ h
      simp only [Finset.mem_filter] at h
      exact ⟨v, by simpa [T,h.2] using h.1, by simp [h.2]⟩
  have hs : (edgeSource G hG).fst.pmf u = ∑ _v ∈ T, 1/(G.card : ℝ) := by
    unfold T
    rw [Finset.sum_filter]
    simp only [ProbDist.fst, edgeSource]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> rfl
  rw [hs, Finset.sum_const, nsmul_eq_mul, hCard, mul_one_div, degree_left_eq]

private theorem snd_edgeSource_mass {M : ℕ} {G : Finset (Fin M × Fin M)} (hG : G.Nonempty) (v : Fin M) :
    (edgeSource G hG).snd.pmf v = (degree G (.inr v) : ℝ) / G.card := by
  classical
  let S := Finset.univ.filter (fun u : Fin M => (u,v) ∈ G)
  have hCard : S.card = (G.filter fun e => e.2 = v).card := by
    apply Finset.card_bij (fun u _ => (u,v))
    · intro u hu; simpa [S] using hu
    · intro _ _ _ _ h; simpa using h
    · rintro ⟨u,y⟩ h
      simp only [Finset.mem_filter] at h
      exact ⟨u, by simpa [S,h.2] using h.1, by simp [h.2]⟩
  have hs : (edgeSource G hG).snd.pmf v = ∑ _u ∈ S, 1/(G.card : ℝ) := by
    unfold S
    rw [Finset.sum_filter]
    simp only [ProbDist.snd, edgeSource]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> rfl
  rw [hs, Finset.sum_const, nsmul_eq_mul, hCard, mul_one_div, degree_right_eq]

private theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg (by norm_num))

private theorem log2_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x*y) = log2 x + log2 y := by simp [log2, Real.log_mul hx.ne' hy.ne', add_div]

private theorem log2_div_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x/y) = log2 x - log2 y := by simp [log2, Real.log_div hx.ne' hy.ne', sub_div]

private theorem log2_rpow_pos {x : ℝ} (hx : 0 < x) (t : ℝ) : log2 (x^t) = t*log2 x := by
  simp [log2,Real.log_rpow hx,mul_div_assoc]

private theorem log2_two : log2 2 = 1 := div_self (Real.log_pos (by norm_num)).ne'

private theorem entropy_ge_of_mass_le {A : Type*} [Fintype A] (P : ProbDist A)
    {b : ℝ} (h : ∀ a, P.pmf a ≤ b) : -log2 b ≤ shannonEntropy P := by
  rw [← mul_one (-log2 b), ← P.sum_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rcases eq_or_lt_of_le (P.nonneg a) with ha | ha
  · simp [negPLogP,← ha]
  · rw [negPLogP,ite_eq_right ha.not_ge]
    have hh := mul_le_mul_of_nonneg_right (log2_le_log2 ha (h a)) ha.le
    nlinarith only [hh]

private theorem entropy_of_near_regular {M : ℕ} (hM : 2 ≤ M) {G : Finset (Fin M × Fin M)}
    (hG : G.Nonempty) {p : ℝ} (hp : 0 < p)
    (hdeg : ∀ v, (M : ℝ)*p/4 ≤ degree G v ∧ (degree G v : ℝ) ≤ 3*(M : ℝ)*p) :
    |shannonEntropy (edgeSource G hG).fst - log2 (M : ℝ)| ≤ 4 ∧
    |shannonEntropy (edgeSource G hG).snd - log2 (M : ℝ)| ≤ 4 ∧
    |shannonEntropy (edgeSource G hG) - log2 ((M : ℝ)^2*p)| ≤ 2 := by
  classical
  let m : ℝ := M
  have hm : 0 < m := by dsimp [m]; positivity
  have h₀ : m^2*p/4 ≤ (G.card : ℝ) := calc
    _ = ∑ _u : Fin M, m*p/4 := by simp [m]; ring
    _ ≤ ∑ u : Fin M, (degree G (.inl u) : ℝ) := Finset.sum_le_sum fun u _ => (hdeg (.inl u)).1
    _ = _ := by rw [← Nat.cast_sum, sum_left_degrees]
  have h₁ : (G.card : ℝ) ≤ 3*(m^2*p) := calc
    _ = ∑ u : Fin M, (degree G (.inl u) : ℝ) := by rw [← Nat.cast_sum, sum_left_degrees]
    _ ≤ ∑ _u : Fin M, 3*m*p := Finset.sum_le_sum fun u _ => (hdeg (.inl u)).2
    _ = _ := by simp [m]; ring
  have he : 0 < (G.card : ℝ) := by exact_mod_cast hG.card_pos
  have hmass (v : Fin M ⊕ Fin M) : (degree G v : ℝ) / G.card ≤ 16/m := by
    apply (div_le_div_iff₀ he hm).mpr
    have h₂ := mul_le_mul_of_nonneg_right (hdeg v).2 hm.le
    have h₃ := mul_le_mul_of_nonneg_left h₀ (show (0 : ℝ) ≤ 16 by norm_num)
    nlinarith [mul_nonneg (sq_nonneg m) hp.le]
  have hl16 : log2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ)^(4 : ℝ) by norm_num, log2_rpow_pos (by norm_num), log2_two, mul_one]
  have hl4 : log2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^(2 : ℝ) by norm_num, log2_rpow_pos (by norm_num), log2_two, mul_one]
  have hlow (P : ProbDist (Fin M)) (hP : ∀ a, P.pmf a ≤ 16/m) :
      |shannonEntropy P - log2 (M : ℝ)| ≤ 4 := by
    let : Nonempty (Fin M) := ⟨⟨0,by omega⟩⟩
    have hlo := entropy_ge_of_mass_le P hP
    rw [log2_div_pos (by norm_num) hm, hl16] at hlo
    have hupp := shannonEntropy_le_log2_card P
    simp only [Fintype.card_fin] at hupp
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hlow _ (fun u => by rw [fst_edgeSource_mass]; exact hmass (.inl u)),
    hlow _ (fun v => by rw [snd_edgeSource_mass]; exact hmass (.inr v)),?_⟩
  have hMP : 0 < m^2*p := by positivity
  have hlo := log2_le_log2 (div_pos hMP (by norm_num)) h₀
  have hupper : (G.card : ℝ) ≤ 4*(m^2*p) := h₁.trans (by nlinarith only [hMP])
  have hhi := log2_le_log2 he hupper
  rw [log2_div_pos hMP (by norm_num), hl4] at hlo
  rw [log2_mul_pos (show (0 : ℝ) < 4 by norm_num) hMP, hl4] at hhi
  rw [shannonEntropy_edgeSource]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem log2_max_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (max x y) = max (log2 x) (log2 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (log2_le_log2 hx h)]
  · rw [max_eq_left h, max_eq_left (log2_le_log2 hy h)]

private theorem sampledGraph_profile {M : ℕ} (hM : 2 ≤ M) (t : ℝ)
    (G : Finset (Fin M × Fin M))
    (hdeg : ∀ v, (degree G v : ℝ) ≤ 3*(M : ℝ)*(M : ℝ)^(t-2))
    (hrect : ∀ S T : Finset (Fin M), S.Nonempty → T.Nonempty →
      ((edgeRectangle G S T).card : ℝ) ≤ rectangleThreshold M S.card T.card ((M : ℝ)^(t-2)))
    (S T : Finset (Fin M)) (hR : (edgeRectangle G S T).Nonempty) :
    log2 ((edgeRectangle G S T).card : ℝ) ≤
      densityProfile t (log2 (S.card : ℝ) / log2 (M : ℝ)) (log2 (T.card : ℝ) / log2 (M : ℝ)) *
        log2 (M : ℝ) + log2 (20 * log2 (M : ℝ)) := by
  obtain ⟨e,he⟩ := hR
  have hmem := (Finset.mem_filter.mp he).2
  have hS : S.Nonempty := ⟨e.1,hmem.1⟩
  have hT : T.Nonempty := ⟨e.2,hmem.2⟩
  let m : ℝ := M
  let s : ℝ := S.card
  let r : ℝ := T.card
  let D := log2 m
  let p := m^(t-2)
  let K := 20*D
  let a := log2 s / D
  let b := log2 r / D
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < M by omega)
  have hs : 0 < s := by dsimp [s]; exact_mod_cast hS.card_pos
  have hr : 0 < r := by dsimp [r]; exact_mod_cast hT.card_pos
  have hp : 0 < p := Real.rpow_pos_of_pos hm _
  have hD₁ : 1 ≤ D := log2_ge_one hM
  have hD : 0 < D := by linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hR₀ : (0 : ℝ) < (edgeRectangle G S T).card := by exact_mod_cast Finset.card_pos.mpr ⟨e,he⟩
  have hleft : ((edgeRectangle G S T).card : ℝ) ≤ K*(s*m*p) := calc
    _ ≤ ∑ u ∈ S, (degree G (.inl u) : ℝ) := by exact_mod_cast rectangle_card_lt_degree_sum G S T
    _ ≤ ∑ _u ∈ S, 3*m*p := Finset.sum_le_sum fun u _ => hdeg (.inl u)
    _ = 3*(s*m*p) := by simp [s]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
  have hright : ((edgeRectangle G S T).card : ℝ) ≤ K*(r*m*p) := calc
    _ ≤ ∑ w ∈ T, (degree G (.inr w) : ℝ) := by exact_mod_cast rectangle_card_lt_right_degree_sum G S T
    _ ≤ ∑ _w ∈ T, 3*m*p := Finset.sum_le_sum fun w _ => hdeg (.inr w)
    _ = 3*(r*m*p) := by simp [r]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
  have hbox : ((edgeRectangle G S T).card : ℝ) ≤ K * max (s*r*p) (max s r) := by
    have h := hrect S T hS hT
    change _ ≤ 10 * max (s*r*p) (s+r) * D at h
    have hSum : s+r ≤ 2*max s r := by linarith [le_max_left s r,le_max_right s r]
    have hmax : max (s*r*p) (s+r) ≤ 2 * max (s*r*p) (max s r) := by
      apply max_le
      · have hle := le_max_left (s*r*p) (max s r)
        have hpos : 0 ≤ max (s*r*p) (max s r) := (by positivity : 0 ≤ s*r*p).trans hle
        linarith
      · exact hSum.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    exact h.trans (by dsimp [K]; nlinarith only [mul_le_mul_of_nonneg_right hmax hD.le])
  have ha : a*D = log2 s := div_mul_cancel₀ _ hD.ne'
  have hb : b*D = log2 r := div_mul_cancel₀ _ hD.ne'
  have hlogp : log2 p = (t-2)*D := log2_rpow_pos hm _
  have hA : log2 (s*m*p) = (a+t-1)*D := by
    rw [log2_mul_pos (mul_pos hs hm) hp, log2_mul_pos hs hm, hlogp, ← ha]
    change a*D + D + (t-2)*D = _
    ring
  have hB : log2 (r*m*p) = (b+t-1)*D := by
    rw [log2_mul_pos (mul_pos hr hm) hp, log2_mul_pos hr hm, hlogp, ← hb]
    change b*D + D + (t-2)*D = _
    ring
  have hC : log2 (s*r*p) = (a+b+t-2)*D := by
    rw [log2_mul_pos (mul_pos hs hr) hp, log2_mul_pos hs hr, hlogp, ← ha, ← hb]
    ring
  have hbl := log2_le_log2 hR₀ hleft
  have hbr := log2_le_log2 hR₀ hright
  have hbox' := log2_le_log2 hR₀ hbox
  rw [log2_mul_pos hK (by positivity),hA,add_comm] at hbl
  rw [log2_mul_pos hK (by positivity),hB,add_comm] at hbr
  rw [log2_mul_pos hK (lt_of_lt_of_le (by positivity : 0 < s*r*p) (le_max_left _ _)),
    log2_max_pos (by positivity) (lt_of_lt_of_le hs (le_max_left _ _)), log2_max_pos hs hr, hC, ← ha, ← hb,
    ← max_mul_of_nonneg _ _ hD.le, ← max_mul_of_nonneg _ _ hD.le, add_comm] at hbox'
  have hc : max (a+b+t-2) (max a b) = max a (max b (a+b+t-2)) := by
    rw [max_comm _ (max a b), max_assoc]
  rw [hc] at hbox'
  change _ ≤ densityProfile t a b * D + log2 K
  unfold densityProfile
  rw [min_mul_of_nonneg _ _ hD.le, min_mul_of_nonneg _ _ hD.le, ← min_add_add_right, ← min_add_add_right]
  exact le_min hbl (le_min hbr hbox')

private theorem tendsto_normalized_of_error {ι : Type*} {l : Filter ι} {f d : ι → ℝ} {t C : ℝ}
    (hd : Tendsto d l atTop) (hf : ∀ᶠ n in l, |f n - t*d n| ≤ C) :
    Tendsto (fun n => f n / d n) l (𝓝 t) := by
  have hsmall := tendsto_const_nhds (x := C) |>.div_atTop hd
  have hlo : Tendsto (fun n => t - C/d n) l (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
  have hhi : Tendsto (fun n => t + C/d n) l (𝓝 t) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hd.eventually (eventually_gt_atTop (0 : ℝ)),hf] with n hn he
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith [(abs_le.mp he).1]
  · filter_upwards [hd.eventually (eventually_gt_atTop (0 : ℝ)),hf] with n hn he
    apply (div_le_iff₀ hn).mpr
    rw [add_mul,div_mul_cancel₀ _ hn.ne']
    linarith [(abs_le.mp he).2]

private theorem erdosRenyi_eventually_large_mean {t : ℝ} (ht : 1 < t) :
    ∀ᶠ n : ℕ in atTop, 4*Real.log (n+2 : ℕ) ≤ (n+2 : ℕ) * ((n+2 : ℕ) : ℝ)^(t-2) / 4 := by
  have h := (isLittleO_log_rpow_atTop (show 0 < t-1 by linarith)).bound
    (show (0 : ℝ) < 1/16 by norm_num)
  have hNat : Tendsto (fun n : ℕ => ((n+2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  filter_upwards [hNat.eventually h] with n hn
  let m : ℝ := (n+2 : ℕ)
  have hm : 1 < m := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm₀ : 0 < m := by linarith
  have hp : 0 ≤ m^(t-1) := Real.rpow_nonneg hm₀.le _
  have hpow : m * m^(t-2) = m^(t-1) := by
    calc
      _ = m^(1 : ℝ) * m^(t-2) := by rw [Real.rpow_one]
      _ = m^(t-1) := by rw [← Real.rpow_add hm₀]; congr 1; ring
  change ‖Real.log m‖ ≤ (1/16 : ℝ) * ‖m^(t-1)‖ at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hm.le), abs_of_nonneg hp] at hn
  change 4*Real.log m ≤ m * m^(t-2) / 4
  rw [hpow]
  linarith

private theorem good_degree_card_ge_two {M : ℕ} (hM : 2 ≤ M) (G : Finset (Fin M × Fin M))
    (hdeg : ∀ u : Fin M, 0 < degree G (.inl u)) : 2 ≤ G.card := by
  have h : M ≤ G.card := calc
    _ = ∑ _u : Fin M, (1 : ℕ) := by simp
    _ ≤ ∑ u : Fin M, degree G (.inl u) := Finset.sum_le_sum fun u _ => hdeg u
    _ = _ := sum_left_degrees G
  exact hM.trans h

set_option maxHeartbeats 1300000 in
/-- Theorem 2. A positive-probability outcome of the independent-edge Bernoulli
model is selected at every `M ≥ 2`. The two normalized marginal entropies tend
to one, the normalized joint entropy tends to `t`, and both operational ratios
tend to the printed equal-marginal curve. -/
theorem erdosRenyi_separation_sharp {t : ℝ} (ht : t ∈ Set.Ioo (1 : ℝ) 2) :
    ∃ G : (n : ℕ) → Finset (Fin (n+2) × Fin (n+2)), ∃ hG : ∀ n, (G n).Nonempty,
      (∀ n, 0 < ∏ e : Fin (n+2) × Fin (n+2),
        if e ∈ G n then ((n+2 : ℕ) : ℝ)^(t-2) else 1 - ((n+2 : ℕ) : ℝ)^(t-2)) ∧
      Tendsto (fun n => shannonEntropy (edgeSource (G n) (hG n)).fst / log2 (n+2 : ℕ)) atTop (𝓝 1) ∧
      Tendsto (fun n => shannonEntropy (edgeSource (G n) (hG n)).snd / log2 (n+2 : ℕ)) atTop (𝓝 1) ∧
      Tendsto (fun n => shannonEntropy (edgeSource (G n) (hG n)) / log2 (n+2 : ℕ)) atTop (𝓝 t) ∧
      (∀ n, optimalBcTransmissionRatio (edgeSource (G n) (hG n)) (graphChannel (G n)) = 1) ∧
      Tendsto (fun n => separationRatio (edgeSource (G n) (hG n)) (graphChannel (G n))) atTop
        (𝓝 (separationCurve t)) ∧
      Tendsto (fun n => trivialSeparationRatio (edgeSource (G n) (hG n)) (graphChannel (G n))) atTop
        (𝓝 (separationCurve t)) := by
  classical
  let M (n : ℕ) := n+2
  let D (n : ℕ) := log2 (M n : ℝ)
  let p (n : ℕ) := ((M n : ℝ) ^ (t-2))
  let big (n : ℕ) : Prop := 4*Real.log (M n : ℝ) ≤ (M n : ℝ)*p n / 4
  have hM (n : ℕ) : 2 ≤ M n := by dsimp [M]; omega
  have hM₁ (n : ℕ) : (1 : ℝ) < M n := by exact_mod_cast (show 1 < M n from hM n)
  have hM₀ (n : ℕ) : (0 : ℝ) < M n := by linarith [hM₁ n]
  have hp₀ (n : ℕ) : 0 < p n := Real.rpow_pos_of_pos (hM₀ n) _
  have hp₁ (n : ℕ) : p n < 1 := Real.rpow_lt_one_of_one_lt_of_neg (hM₁ n) (by linarith [ht.2])
  have hbig : ∀ᶠ n in atTop, big n := erdosRenyi_eventually_large_mean ht.1
  have hD : Tendsto D atTop atTop := by
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 2))).atTop_div_const h₂)
  have hFinite (n : ℕ) : ∃ g : Finset (Fin (M n) × Fin (M n)), 2 ≤ g.card ∧
      (big n → (∀ v, (M n : ℝ)*p n/4 ≤ degree g v ∧ (degree g v : ℝ) ≤ 3*(M n : ℝ)*p n) ∧
        ∀ S T, S.Nonempty → T.Nonempty → ((edgeRectangle g S T).card : ℝ) ≤ rectangleThreshold (M n) S.card T.card (p n)) := by
    by_cases h : big n
    · obtain ⟨ω,hdeg,hrect⟩ := exists_randomGraph_good_outcome (hM n) (hp₀ n).le (hp₁ n).le h
      let g := sampledEdges ω
      have hdeg' (v : Fin (M n) ⊕ Fin (M n)) : (M n : ℝ)*p n/4 ≤ degree g v ∧
          (degree g v : ℝ) ≤ 3*(M n : ℝ)*p n := by
        have hh := hdeg v
        rw [markedCount_star_eq] at hh
        exact hh
      have hcard : 2 ≤ g.card := by
        apply good_degree_card_ge_two (hM n)
        intro u
        have hh := (hdeg' (.inl u)).1
        exact_mod_cast (show 0 < (degree g (.inl u) : ℝ) from (by positivity : 0 < (M n : ℝ)*p n/4).trans_le hh)
      exact ⟨g,hcard,fun _ => ⟨hdeg',hrect⟩⟩
    · refine ⟨Finset.univ,?_,fun h' => False.elim (h h')⟩
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact (hM n).trans (Nat.le_mul_self _)
  choose G hcard hgood using hFinite
  have hG (n : ℕ) : (G n).Nonempty := Finset.card_pos.mp ((show 0 < 2 by omega).trans_le (hcard n))
  refine ⟨G,hG,?_,?_⟩
  · intro n
    apply Finset.prod_pos
    intro e _
    split_ifs
    · exact hp₀ n
    · exact sub_pos.mpr (hp₁ n)
  have hprofile : ∀ᶠ n in atTop, ∀ (S T : Finset (Fin (n+2))), (edgeRectangle (G n) S T).Nonempty →
      log2 ((edgeRectangle (G n) S T).card : ℝ) ≤
        densityProfile t (log2 (S.card : ℝ) / D n) (log2 (T.card : ℝ) / D n) * D n + log2 (20 * D n) := by
    filter_upwards [hbig] with n hn S T hR
    obtain ⟨hdeg,hrect⟩ := hgood n hn
    exact sampledGraph_profile (hM n) t (G n) (fun v => (hdeg v).2) hrect S T hR
  have hEnt : ∀ᶠ n in atTop,
      |shannonEntropy (edgeSource (G n) (hG n)).fst - D n| ≤ 4 ∧
      |shannonEntropy (edgeSource (G n) (hG n)).snd - D n| ≤ 4 ∧
      |shannonEntropy (edgeSource (G n) (hG n)) - t*D n| ≤ 2 := by
    filter_upwards [hbig] with n hn
    have h := entropy_of_near_regular (hM n) (hG n) (hp₀ n) (hgood n hn).1
    have he : ((M n : ℝ)^2)*p n = ((M n : ℝ)^t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hM₀ n)]
      congr 1
      push_cast
      ring
    have hlog : log2 (((M n : ℝ)^2)*p n) = t*D n := by
      rw [he, log2_rpow_pos (hM₀ n)]
    rw [hlog] at h
    exact h
  have hU := tendsto_normalized_of_error (t := 1) hD (by simpa only [one_mul] using hEnt.mono (fun _ h => h.1))
  have hV := tendsto_normalized_of_error (t := 1) hD (by simpa only [one_mul] using hEnt.mono (fun _ h => h.2.1))
  have hH := tendsto_normalized_of_error hD (hEnt.mono (fun _ h => h.2.2))
  exact ⟨hU,hV,hH,randomGraph_operational_limit ht G hcard hG hprofile hU hV hH⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
