import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricGraphLimit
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

noncomputable local instance (M₁ M₂ : ℕ) : DecidableEq (Fin M₁ × Fin M₂) := Classical.decEq _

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

private theorem bernoulliCube_rectangle_tail {M M₁ M₂ : ℕ} (hM : 2 ≤ M)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S : Finset (Fin M₁)) (T : Finset (Fin M₂)) :
    (∑ ω : Fin M₁ × Fin M₂ → Bool, if rectangleThreshold M S.card T.card p ≤ markedCount (S ×ˢ T) ω
      then (bernoulliCube (Fin M₁ × Fin M₂) hp₀ hp₁).pmf ω else 0) ≤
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

private noncomputable def nonemptySubsetWeight (M : ℕ) {N : ℕ} (S : Finset (Fin N)) : ℝ :=
  if S.Nonempty then (((M : ℝ)^4)⁻¹)^S.card else 0

private theorem nonemptySubsetWeight_nonneg (M : ℕ) {N : ℕ} (S : Finset (Fin N)) :
    0 ≤ nonemptySubsetWeight M S := by unfold nonemptySubsetWeight; split_ifs <;> positivity

private theorem nonemptySubsetWeight_sum {M N : ℕ} (hM : 2 ≤ M) (hN : N ≤ M) :
    (∑ S : Finset (Fin N), nonemptySubsetWeight M S) ≤ 2 / (M : ℝ)^2 := by
  classical
  let m : ℝ := M
  let a := (m^4)⁻¹
  have hm : (2 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hM
  have hm₀ : 0 < m := by linarith
  have hMpow : 1 ≤ m^3 := by nlinarith [show 0 ≤ (m-1)*(m^2+m+1) by exact mul_nonneg (by linarith) (by positivity)]
  have ha : 0 ≤ m*a := by dsimp [a]; positivity
  have ha' : m*a = 1/m^3 := by dsimp [a]; field_simp
  have ha₁ : m*a ≤ 1 := by rw [ha']; exact (div_le_one (by positivity)).mpr hMpow
  have hset : (Finset.univ : Finset (Finset (Fin N))) = (Finset.univ : Finset (Fin N)).powerset := by
    ext S
    simp
  rw [hset]
  simp only [nonemptySubsetWeight, ← Finset.card_pos]
  change (∑ S ∈ (Finset.univ : Finset (Fin N)).powerset, (fun k : ℕ => if 0 < k then a^k else 0) S.card) ≤ _
  rw [Finset.sum_powerset_apply_card (fun k : ℕ => if 0 < k then a^k else 0)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ ∑ _k ∈ Finset.range (N+1), m*a := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hk
      · have ht : ((N.choose k : ℕ) : ℝ) ≤ m^k := by
          dsimp [m]
          exact_mod_cast (Nat.choose_le_pow N k).trans (Nat.pow_le_pow_left hN k)
        calc
          _ ≤ (m^k)*a^k := mul_le_mul_of_nonneg_right ht (by dsimp [a]; positivity)
          _ = (m*a)^k := (mul_pow _ _ _).symm
          _ ≤ m*a := by
            exact (by simpa only [pow_one] using pow_le_pow_of_le_one ha ha₁ (show 1 ≤ k by omega))
      · simp [ha]
    _ = ((N : ℝ)+1)*(m*a) := by simp [m]
    _ ≤ (m+1)*(m*a) := mul_le_mul_of_nonneg_right (by dsimp [m]; exact_mod_cast Nat.add_le_add_right hN 1) ha
    _ ≤ 2 / m^2 := by
      rw [ha']
      have h : (m+1)*(1/m^3) = (m+1)/(m^3) := by ring
      rw [h, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg m) (show 0 ≤ m-1 by linarith)]

private def vertexStar {M₁ M₂ : ℕ} : Fin M₁ ⊕ Fin M₂ → Finset (Fin M₁ × Fin M₂)
  | .inl u => {u} ×ˢ Finset.univ
  | .inr v => Finset.univ ×ˢ {v}

private theorem vertexStar_card {M₁ M₂ : ℕ} (v : Fin M₁ ⊕ Fin M₂) :
    (vertexStar v).card = Sum.elim (fun _ => M₂) (fun _ => M₁) v := by
  cases v <;> simp [vertexStar]

private def sampledEdges {M₁ M₂ : ℕ} (ω : Fin M₁ × Fin M₂ → Bool) : Finset (Fin M₁ × Fin M₂) :=
  Finset.univ.filter fun e => ω e

private theorem markedCount_star_eq {M₁ M₂ : ℕ} (v : Fin M₁ ⊕ Fin M₂) (ω : Fin M₁ × Fin M₂ → Bool) :
    markedCount (vertexStar v) ω = (
      ((sampledEdges ω).filter fun e => Sum.elim (fun u => e.1 = u) (fun w => e.2 = w) v).card : ℝ) := by
  rw [markedCount_eq_card]
  congr 2
  cases v <;> ext e <;> rcases e with ⟨u,w⟩ <;>
    simp only [vertexStar, sampledEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, true_and, and_true, Sum.elim_inl, Sum.elim_inr] <;> grind

private theorem markedCount_rectangle_eq {M₁ M₂ : ℕ} (S : Finset (Fin M₁)) (T : Finset (Fin M₂)) (ω : Fin M₁ × Fin M₂ → Bool) :
    markedCount (S ×ˢ T) ω = ((edgeRectangle (sampledEdges ω) S T).card : ℝ) := by
  rw [markedCount_eq_card]
  congr 2
  ext e
  simp [edgeRectangle, sampledEdges, and_comm]

/-- A specific independent Bernoulli graph outcome satisfying all degree and rectangle bounds.
The degree window by fixed positive factors suffices for the exact normalized entropy limits. -/
private theorem exists_rectangular_bernoulli_outcome {M M₁ M₂ : ℕ} (hM : 2 ≤ M)
    (hM₁ : M₁ ≤ M) (hM₂ : M₂ ≤ M) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hmean : ∀ v : Fin M₁ ⊕ Fin M₂, 4 * Real.log (M : ℝ) ≤ (vertexStar v).card * p / 4) :
    ∃ ω : Fin M₁ × Fin M₂ → Bool,
      (∀ v : Fin M₁ ⊕ Fin M₂,
        ((vertexStar v).card : ℝ) * p / 4 ≤ markedCount (vertexStar v) ω ∧
          markedCount (vertexStar v) ω ≤ 3*((vertexStar v).card : ℝ)*p) ∧
      ∀ (S : Finset (Fin M₁)) (T : Finset (Fin M₂)), S.Nonempty → T.Nonempty →
        ((edgeRectangle (sampledEdges ω) S T).card : ℝ) ≤ rectangleThreshold M S.card T.card p := by
  classical
  let Ω := Fin M₁ × Fin M₂ → Bool
  let J := (Bool × (Fin M₁ ⊕ Fin M₂)) ⊕ (Finset (Fin M₁) × Finset (Fin M₂))
  let P := bernoulliCube (Fin M₁ × Fin M₂) hp₀ hp₁
  let μ (v : Fin M₁ ⊕ Fin M₂) := ((vertexStar v).card : ℝ)*p
  let a := (((M : ℝ)^4)⁻¹)
  let bad : J → Ω → Prop := Sum.elim
    (fun (b,v) ω => if b then 3*μ v ≤ markedCount (vertexStar v) ω else markedCount (vertexStar v) ω ≤ μ v/4)
    (fun (S,T) ω => S.Nonempty ∧ T.Nonempty ∧ rectangleThreshold M S.card T.card p ≤ markedCount (S ×ˢ T) ω)
  let upper : J → ℝ := Sum.elim (fun _ => a) (fun (S,T) => nonemptySubsetWeight M S * nonemptySubsetWeight M T)
  have hdegree (v : Fin M₁ ⊕ Fin M₂) : Real.exp (-(μ v/4)) ≤ a := by
    dsimp only [a]
    rw [← exp_neg_four_log hM]
    exact Real.exp_le_exp.mpr (by dsimp [μ]; linarith only [hmean v])
  have hb (j : J) : (∑ ω : Ω, if bad j ω then P.pmf ω else 0) ≤ upper j := by
    rcases j with ⟨b,v⟩ | ⟨S,T⟩
    · cases b
      · change (∑ ω : Ω, if markedCount (vertexStar v) ω ≤ μ v/4 then P.pmf ω else 0) ≤ a
        have h := bernoulliCube_lower_degree (vertexStar v) hp₀ hp₁
        exact h.trans (hdegree v)
      · change (∑ ω : Ω, if 3*μ v ≤ markedCount (vertexStar v) ω then P.pmf ω else 0) ≤ a
        have h := bernoulliCube_upper_degree (vertexStar v) hp₀ hp₁
        have hμ : 0 ≤ μ v := by dsimp [μ]; positivity
        exact h.trans ((Real.exp_le_exp.mpr (show -μ v ≤ -(μ v/4) by linarith)).trans (hdegree v))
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
    have hbound₁ := nonemptySubsetWeight_sum hM hM₁
    have hbound₂ := nonemptySubsetWeight_sum hM hM₂
    have hx : (∑ S : Finset (Fin M₁), nonemptySubsetWeight M S) * (∑ T : Finset (Fin M₂), nonemptySubsetWeight M T) ≤
        (2 / (M : ℝ)^2)^2 := by
      rw [pow_two]
      exact mul_le_mul hbound₁ hbound₂ (Finset.sum_nonneg fun _ _ => nonemptySubsetWeight_nonneg M _)
        (by positivity)
    have hsum : (∑ j : J, upper j) = 2*((M₁ : ℝ)+M₂)*a +
        (∑ S : Finset (Fin M₁), nonemptySubsetWeight M S) * (∑ T : Finset (Fin M₂), nonemptySubsetWeight M T) := by
      rw [Fintype.sum_sum_type]
      simp only [upper, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      push_cast
      ring
    rw [hsum]
    have hfirst : 2*((M₁ : ℝ)+M₂)*a ≤ 1/2 := by
      have h₁ : (M₁ : ℝ) ≤ M := by exact_mod_cast hM₁
      have h₂ : (M₂ : ℝ) ≤ M := by exact_mod_cast hM₂
      have h : 2*((M₁ : ℝ)+M₂)*a ≤ 4*(M : ℝ)*a := by
        apply mul_le_mul_of_nonneg_right (by linarith)
        dsimp [a]; positivity
      refine h.trans ?_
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
    exact ⟨(lt_of_not_ge hl).le,by have h : markedCount (vertexStar v) ω < 3*μ v := lt_of_not_ge hu; linarith⟩
  · have h := hω (.inr (S,T))
    change ¬ (S.Nonempty ∧ T.Nonempty ∧ _) at h
    rw [← markedCount_rectangle_eq]
    exact (lt_of_not_ge (fun hf => h ⟨hS,hT,hf⟩)).le

/-- A square instance of the rectangular Bernoulli graph estimate. -/
theorem exists_randomGraph_good_outcome {M : ℕ} (hM : 2 ≤ M) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hmean : 4 * Real.log (M : ℝ) ≤ (M : ℝ) * p / 4) :
    ∃ ω : Fin M × Fin M → Bool,
      (∀ v : Fin M ⊕ Fin M,
        (M : ℝ) * p / 4 ≤ markedCount (vertexStar v) ω ∧ markedCount (vertexStar v) ω ≤ 3*(M : ℝ)*p) ∧
      ∀ S T : Finset (Fin M), S.Nonempty → T.Nonempty →
        ((edgeRectangle (sampledEdges ω) S T).card : ℝ) ≤ rectangleThreshold M S.card T.card p := by
  have hcard (v : Fin M ⊕ Fin M) : (vertexStar v).card = M := by cases v <;> rw [vertexStar_card] <;> rfl
  simpa only [hcard] using exists_rectangular_bernoulli_outcome hM (le_refl M) (le_refl M) hp₀ hp₁
    (fun v => by simpa only [hcard] using hmean)

private noncomputable def degree {M₁ M₂ : ℕ} (G : Finset (Fin M₁ × Fin M₂)) (v : Fin M₁ ⊕ Fin M₂) : ℕ :=
  (G.filter fun e => Sum.elim (fun u => e.1 = u) (fun w => e.2 = w) v).card

private theorem degree_left_eq {M₁ M₂ : ℕ} (G : Finset (Fin M₁ × Fin M₂)) (u : Fin M₁) :
    degree G (.inl u) = (G.filter fun e => e.1 = u).card := by
  unfold degree
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

private theorem degree_right_eq {M₁ M₂ : ℕ} (G : Finset (Fin M₁ × Fin M₂)) (v : Fin M₂) :
    degree G (.inr v) = (G.filter fun e => e.2 = v).card := by
  unfold degree
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

private theorem sum_left_degrees {M₁ M₂ : ℕ} (G : Finset (Fin M₁ × Fin M₂)) :
    (∑ u : Fin M₁, degree G (.inl u)) = G.card := by
  convert (Finset.card_eq_sum_card_fiberwise (s := G) (t := Finset.univ)
    (f := Prod.fst) (fun _ _ => Finset.mem_univ _)).symm using 2
  exact degree_left_eq _ _

private theorem rectangle_card_lt_degree_sum {M₁ M₂ : ℕ} (G : Finset (Fin M₁ × Fin M₂))
    (S : Finset (Fin M₁)) (T : Finset (Fin M₂)) :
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

private theorem rectangle_card_lt_right_degree_sum {M₁ M₂ : ℕ} (G : Finset (Fin M₁ × Fin M₂))
    (S : Finset (Fin M₁)) (T : Finset (Fin M₂)) :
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

private theorem fst_edgeSource_mass {M₁ M₂ : ℕ} {G : Finset (Fin M₁ × Fin M₂)} (hG : G.Nonempty) (u : Fin M₁) :
    (edgeSource G hG).fst.pmf u = (degree G (.inl u) : ℝ) / G.card := by
  classical
  let T := Finset.univ.filter (fun v : Fin M₂ => (u,v) ∈ G)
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

private theorem snd_edgeSource_mass {M₁ M₂ : ℕ} {G : Finset (Fin M₁ × Fin M₂)} (hG : G.Nonempty) (v : Fin M₂) :
    (edgeSource G hG).snd.pmf v = (degree G (.inr v) : ℝ) / G.card := by
  classical
  let S := Finset.univ.filter (fun u : Fin M₁ => (u,v) ∈ G)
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

private theorem rectangular_entropy_of_near_regular {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) (hM₂ : 2 ≤ M₂)
    {G : Finset (Fin M₁ × Fin M₂)}
    (hG : G.Nonempty) {p : ℝ} (hp : 0 < p)
    (hdeg₁ : ∀ u, (M₂ : ℝ)*p/4 ≤ degree G (.inl u) ∧ (degree G (.inl u) : ℝ) ≤ 3*(M₂ : ℝ)*p)
    (hdeg₂ : ∀ v, (M₁ : ℝ)*p/4 ≤ degree G (.inr v) ∧ (degree G (.inr v) : ℝ) ≤ 3*(M₁ : ℝ)*p) :
    |shannonEntropy (edgeSource G hG).fst - log2 (M₁ : ℝ)| ≤ 4 ∧
    |shannonEntropy (edgeSource G hG).snd - log2 (M₂ : ℝ)| ≤ 4 ∧
    |shannonEntropy (edgeSource G hG) - log2 ((M₁ : ℝ)*M₂*p)| ≤ 2 := by
  classical
  let m₁ : ℝ := M₁
  let m₂ : ℝ := M₂
  have hm₁ : 0 < m₁ := by dsimp [m₁]; positivity
  have hm₂ : 0 < m₂ := by dsimp [m₂]; positivity
  have h₀ : m₁*m₂*p/4 ≤ (G.card : ℝ) := calc
    _ = ∑ _u : Fin M₁, m₂*p/4 := by simp [m₁,m₂]; ring
    _ ≤ ∑ u : Fin M₁, (degree G (.inl u) : ℝ) := Finset.sum_le_sum fun u _ => (hdeg₁ u).1
    _ = _ := by rw [← Nat.cast_sum, sum_left_degrees]
  have h₁ : (G.card : ℝ) ≤ 3*(m₁*m₂*p) := calc
    _ = ∑ u : Fin M₁, (degree G (.inl u) : ℝ) := by rw [← Nat.cast_sum, sum_left_degrees]
    _ ≤ ∑ _u : Fin M₁, 3*m₂*p := Finset.sum_le_sum fun u _ => (hdeg₁ u).2
    _ = _ := by simp [m₁,m₂]; ring
  have he : 0 < (G.card : ℝ) := by exact_mod_cast hG.card_pos
  have hmass {m m' d : ℝ} (hm : 0 < m) (hm' : 0 < m')
      (hprod : m*m'=m₁*m₂) (hd : d ≤ 3*m'*p) : d / G.card ≤ 16/m := by
    apply (div_le_div_iff₀ he hm).mpr
    have h₂ := mul_le_mul_of_nonneg_right hd hm.le
    have h₃ := mul_le_mul_of_nonneg_left h₀ (show (0 : ℝ) ≤ 16 by norm_num)
    have h₄ := congrArg (fun x => x*p) hprod
    nlinarith only [h₂,h₃,h₄,mul_nonneg (mul_nonneg hm₁.le hm₂.le) hp.le]
  have hl16 : log2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ)^(4 : ℝ) by norm_num, log2_rpow_pos (by norm_num), log2_two, mul_one]
  have hl4 : log2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^(2 : ℝ) by norm_num, log2_rpow_pos (by norm_num), log2_two, mul_one]
  have hlow {M : ℕ} (hM : 2 ≤ M) (hm : (0 : ℝ) < M) (P : ProbDist (Fin M))
      (hP : ∀ a, P.pmf a ≤ 16/(M : ℝ)) :
      |shannonEntropy P - log2 (M : ℝ)| ≤ 4 := by
    let : Nonempty (Fin M) := ⟨⟨0,by omega⟩⟩
    have hlo := entropy_ge_of_mass_le P hP
    rw [log2_div_pos (by norm_num) hm, hl16] at hlo
    have hupp := shannonEntropy_le_log2_card P
    simp only [Fintype.card_fin] at hupp
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hlow hM₁ hm₁ _ (fun u => by rw [fst_edgeSource_mass]; exact hmass hm₁ hm₂ rfl (hdeg₁ u).2),
    hlow hM₂ hm₂ _ (fun v => by rw [snd_edgeSource_mass]; exact hmass hm₂ hm₁ (mul_comm _ _) (hdeg₂ v).2),?_⟩
  have hMP : 0 < m₁*m₂*p := by positivity
  have hlo := log2_le_log2 (div_pos hMP (by norm_num)) h₀
  have hupper : (G.card : ℝ) ≤ 4*(m₁*m₂*p) := h₁.trans (by nlinarith only [hMP])
  have hhi := log2_le_log2 he hupper
  rw [log2_div_pos hMP (by norm_num), hl4] at hlo
  rw [log2_mul_pos (show (0 : ℝ) < 4 by norm_num) hMP, hl4] at hhi
  rw [shannonEntropy_edgeSource]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem entropy_of_near_regular {M : ℕ} (hM : 2 ≤ M) {G : Finset (Fin M × Fin M)}
    (hG : G.Nonempty) {p : ℝ} (hp : 0 < p)
    (hdeg : ∀ v, (M : ℝ)*p/4 ≤ degree G v ∧ (degree G v : ℝ) ≤ 3*(M : ℝ)*p) :
    |shannonEntropy (edgeSource G hG).fst - log2 (M : ℝ)| ≤ 4 ∧
    |shannonEntropy (edgeSource G hG).snd - log2 (M : ℝ)| ≤ 4 ∧
    |shannonEntropy (edgeSource G hG) - log2 ((M : ℝ)^2*p)| ≤ 2 := by
  simpa only [pow_two] using rectangular_entropy_of_near_regular hM hM hG hp
    (fun u => hdeg (.inl u)) (fun v => hdeg (.inr v))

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

private theorem rectangularGraph_profile {M M₁ M₂ : ℕ} (hM : 2 ≤ M) (h : LPEntropies)
    {L : ℝ} (hL : 0 < L) (G : Finset (Fin M₁ × Fin M₂))
    (hleft : ∀ u, (degree G (.inl u) : ℝ) ≤ 3*(2 : ℝ)^(h.b*L))
    (hright : ∀ v, (degree G (.inr v) : ℝ) ≤ 3*(2 : ℝ)^(h.a*L))
    (hrect : ∀ S T, S.Nonempty → T.Nonempty → ((edgeRectangle G S T).card : ℝ) ≤
      rectangleThreshold M S.card T.card ((2 : ℝ)^(-h.i*L)))
    (S : Finset (Fin M₁)) (T : Finset (Fin M₂)) (hR : (edgeRectangle G S T).Nonempty) :
    log2 ((edgeRectangle G S T).card : ℝ) ≤
      L*asymmetricEdgeProfile h.a h.b h.i (log2 (S.card : ℝ)/L) (log2 (T.card : ℝ)/L) +
        log2 (20*log2 (M : ℝ)) := by
  obtain ⟨e,he⟩ := hR
  have hm := (Finset.mem_filter.mp he).2
  have hS : S.Nonempty := ⟨e.1,hm.1⟩
  have hT : T.Nonempty := ⟨e.2,hm.2⟩
  let s : ℝ := S.card
  let r : ℝ := T.card
  let K := 20*log2 (M : ℝ)
  let p := (2 : ℝ)^(-h.i*L)
  let a := log2 s/L
  let b := log2 r/L
  have hs : 0 < s := by dsimp [s]; exact_mod_cast hS.card_pos
  have hr : 0 < r := by dsimp [r]; exact_mod_cast hT.card_pos
  have hp : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hlg : 1 ≤ log2 (M : ℝ) := log2_ge_one hM
  have hK3 : 3 ≤ K := by dsimp [K]; linarith
  have hK : 0 < K := by linarith
  have hR₀ : (0 : ℝ) < (edgeRectangle G S T).card := by exact_mod_cast Finset.card_pos.mpr ⟨e,he⟩
  have hl : ((edgeRectangle G S T).card : ℝ) ≤ K*(s*(2 : ℝ)^(h.b*L)) := calc
    _ ≤ ∑ u ∈ S, (degree G (.inl u) : ℝ) := by exact_mod_cast rectangle_card_lt_degree_sum G S T
    _ ≤ ∑ _u ∈ S, 3*(2 : ℝ)^(h.b*L) := Finset.sum_le_sum fun u _ => hleft u
    _ = 3*(s*(2 : ℝ)^(h.b*L)) := by simp [s]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK3 (by positivity)
  have hh : ((edgeRectangle G S T).card : ℝ) ≤ K*(r*(2 : ℝ)^(h.a*L)) := calc
    _ ≤ ∑ v ∈ T, (degree G (.inr v) : ℝ) := by exact_mod_cast rectangle_card_lt_right_degree_sum G S T
    _ ≤ ∑ _v ∈ T, 3*(2 : ℝ)^(h.a*L) := Finset.sum_le_sum fun v _ => hright v
    _ = 3*(r*(2 : ℝ)^(h.a*L)) := by simp [r]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK3 (by positivity)
  have hbox : ((edgeRectangle G S T).card : ℝ) ≤ K * max (s*r*p) (max s r) := by
    have hmax : max (s*r*p) (s+r) ≤ 2*max (s*r*p) (max s r) := by
      apply max_le
      · have hf := le_max_left (s*r*p) (max s r)
        have hnonneg : 0 ≤ s*r*p := by positivity
        linarith
      · have hsum : s+r ≤ 2*max s r := by linarith [le_max_left s r,le_max_right s r]
        exact hsum.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have ht := hrect S T hS hT
    change _ ≤ 10*max (s*r*p) (s+r)*log2 (M : ℝ) at ht
    exact ht.trans (by dsimp [K]; nlinarith only [mul_le_mul_of_nonneg_right hmax (show 0 ≤ log2 (M : ℝ) by linarith)])
  have ha : log2 s = L*a := by dsimp [a]; field_simp
  have hb : log2 r = L*b := by dsimp [b]; field_simp
  have hp' : log2 p = -h.i*L := by dsimp [p]; rw [log2_rpow_pos (by norm_num),log2_two,mul_one]
  have ha' : log2 (s*(2 : ℝ)^(h.b*L)) = L*(a+h.b) := by
    rw [log2_mul_pos hs (by positivity),log2_rpow_pos (by norm_num),log2_two,mul_one,ha]
    ring
  have hb' : log2 (r*(2 : ℝ)^(h.a*L)) = L*(b+h.a) := by
    rw [log2_mul_pos hr (by positivity),log2_rpow_pos (by norm_num),log2_two,mul_one,hb]
    ring
  have hc : log2 (s*r*p) = L*(a+b-h.i) := by
    rw [log2_mul_pos (mul_pos hs hr) hp,log2_mul_pos hs hr,ha,hb,hp']
    ring
  have hbl := log2_le_log2 hR₀ hl
  have hbr := log2_le_log2 hR₀ hh
  have hbx := log2_le_log2 hR₀ hbox
  rw [log2_mul_pos hK (mul_pos hs (Real.rpow_pos_of_pos (by norm_num) (h.b*L))),ha',add_comm] at hbl
  rw [log2_mul_pos hK (mul_pos hr (Real.rpow_pos_of_pos (by norm_num) (h.a*L))),hb',add_comm] at hbr
  rw [log2_mul_pos hK ((mul_pos (mul_pos hs hr) hp).trans_le (le_max_left _ _)),
    log2_max_pos (mul_pos (mul_pos hs hr) hp) (lt_of_lt_of_le hs (le_max_left _ _)),log2_max_pos hs hr,
    ha,hb,hc,← mul_max_of_nonneg _ _ hL.le,← mul_max_of_nonneg _ _ hL.le,add_comm] at hbx
  have hrotate : max (a+b-h.i) (max a b) = max a (max b (a+b-h.i)) := by
    rw [max_comm _ (max a b),max_assoc]
  rw [hrotate] at hbx
  change _ ≤ L*asymmetricEdgeProfile h.a h.b h.i a b + log2 K
  unfold asymmetricEdgeProfile
  rw [mul_min_of_nonneg _ _ hL.le,mul_min_of_nonneg _ _ hL.le,← min_add_add_right,← min_add_add_right]
  exact le_min hbl (le_min hbr hbx)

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

private theorem good_degree_card_ge_two {M N : ℕ} (hM : 2 ≤ M) (G : Finset (Fin M × Fin N))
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

/-- The exact left or right alphabet size in the asymmetric graph construction. -/
noncomputable def asymmetricAlphabet (x L : ℝ) : ℕ := ⌊(2 : ℝ)^(x*L)⌋₊

private theorem floor_pow_two_bounds {x : ℝ} (hx : 0 ≤ x) :
    (2 : ℝ)^x/2 ≤ (⌊(2 : ℝ)^x⌋₊ : ℝ) ∧ (⌊(2 : ℝ)^x⌋₊ : ℝ) ≤ (2 : ℝ)^x := by
  let p := (2 : ℝ)^x
  have h₀ : 1 ≤ p := Real.one_le_rpow (by norm_num) hx
  have hp : 0 ≤ p := by linarith
  have h₁ : (1 : ℝ) ≤ (⌊p⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor_iff hp).mpr (by exact h₀ : (1 : ℝ) ≤ p)
  refine ⟨?_,Nat.floor_le hp⟩
  by_cases h : p ≤ 2
  · linarith
  · have h' : p < (⌊p⌋₊ : ℝ)+1 := Nat.lt_floor_add_one p
    linarith

theorem asymmetricAlphabet_log_bounds {x L : ℝ} (hx : 0 ≤ x*L) :
    x*L-1 ≤ log2 (asymmetricAlphabet x L : ℝ) ∧ log2 (asymmetricAlphabet x L : ℝ) ≤ x*L := by
  obtain ⟨h₀,h₁⟩ := floor_pow_two_bounds hx
  have hp : 0 < (2 : ℝ)^(x*L) := Real.rpow_pos_of_pos (by norm_num) _
  have hlo := log2_le_log2 (show 0 < (2 : ℝ)^(x*L)/2 by positivity) h₀
  have hhi := log2_le_log2 ((show 0 < (2 : ℝ)^(x*L)/2 by positivity).trans_le h₀) h₁
  rw [log2_div_pos hp (by norm_num),log2_rpow_pos (by norm_num),log2_two,mul_one] at hlo
  rw [log2_rpow_pos (by norm_num), log2_two,mul_one] at hhi
  exact ⟨hlo,hhi⟩

set_option maxHeartbeats 1500000 in
/-- At any large scale satisfying the finite mean conditions, an independent
rectangular Bernoulli outcome has the displayed asymmetric density profile
and all three entropy coordinates within explicit constant errors. -/
theorem exists_asymmetric_graph_profile {h : LPEntropies} (hh : h.InOpenCone) {L : ℝ} (hL : 0 < L)
    (h₁ : 2 ≤ asymmetricAlphabet h.h₁ L) (h₂ : 2 ≤ asymmetricAlphabet h.h₂ L)
    (hmean₁ : 4*Real.log (max (asymmetricAlphabet h.h₁ L) (asymmetricAlphabet h.h₂ L) : ℕ) ≤
      (asymmetricAlphabet h.h₂ L : ℝ)*(2 : ℝ)^(-h.i*L)/4)
    (hmean₂ : 4*Real.log (max (asymmetricAlphabet h.h₁ L) (asymmetricAlphabet h.h₂ L) : ℕ) ≤
      (asymmetricAlphabet h.h₁ L : ℝ)*(2 : ℝ)^(-h.i*L)/4) :
    let M₁ := asymmetricAlphabet h.h₁ L
    let M₂ := asymmetricAlphabet h.h₂ L
    let p := (2 : ℝ)^(-h.i*L)
    let K := log2 (20*log2 (max M₁ M₂ : ℕ))
    ∃ G : Finset (Fin M₁ × Fin M₂), ∃ hc : 2 ≤ G.card,
      let P := edgeSource G (Finset.card_pos.mp ((by decide : 0 < 2).trans_le hc))
      (0 < ∏ e : Fin M₁ × Fin M₂, if e ∈ G then p else 1-p) ∧
      |shannonEntropy P.fst - h.h₁*L| ≤ 5 ∧ |shannonEntropy P.snd - h.h₂*L| ≤ 5 ∧
      |shannonEntropy P - h.h₁₂*L| ≤ 4 ∧
      ∀ S T, (edgeRectangle G S T).Nonempty →
        log2 ((edgeRectangle G S T).card : ℝ) ≤ L*asymmetricEdgeProfile h.a h.b h.i
          (log2 (S.card : ℝ)/L) (log2 (T.card : ℝ)/L) + K := by
  let M₁ := asymmetricAlphabet h.h₁ L
  let M₂ := asymmetricAlphabet h.h₂ L
  let M := max M₁ M₂
  let p := (2 : ℝ)^(-h.i*L)
  have hp₀ : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hp₁ : p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [mul_pos hh.2.2 hL])
  have hM : 2 ≤ M := h₁.trans (le_max_left _ _)
  have hstar (v : Fin M₁ ⊕ Fin M₂) : 4*Real.log (M : ℝ) ≤ ((vertexStar v).card : ℝ)*p/4 := by
    cases v with
    | inl u => simpa only [vertexStar_card, Sum.elim_inl] using hmean₁
    | inr w => simpa only [vertexStar_card, Sum.elim_inr] using hmean₂
  obtain ⟨ω,hω,hrect⟩ := exists_rectangular_bernoulli_outcome hM (le_max_left M₁ M₂)
    (le_max_right M₁ M₂) hp₀.le hp₁.le hstar
  let G := sampledEdges ω
  have hdeg₁ (u : Fin M₁) : (M₂ : ℝ)*p/4 ≤ degree G (.inl u) ∧
      (degree G (.inl u) : ℝ) ≤ 3*(M₂ : ℝ)*p := by
    have ht := hω (.inl u)
    rw [markedCount_star_eq,vertexStar_card] at ht
    exact ht
  have hdeg₂ (v : Fin M₂) : (M₁ : ℝ)*p/4 ≤ degree G (.inr v) ∧
      (degree G (.inr v) : ℝ) ≤ 3*(M₁ : ℝ)*p := by
    have ht := hω (.inr v)
    rw [markedCount_star_eq,vertexStar_card] at ht
    exact ht
  have hM₁p : (0 : ℝ) < M₁ := by exact_mod_cast (show 0 < M₁ by omega)
  have hM₂p : (0 : ℝ) < M₂ := by exact_mod_cast (show 0 < M₂ by omega)
  have hc : 2 ≤ G.card := by
    apply good_degree_card_ge_two h₁
    intro u
    have hpos : (0 : ℝ) < (M₂ : ℝ)*p/4 := by positivity
    exact_mod_cast hpos.trans_le (hdeg₁ u).1
  have hG : G.Nonempty := Finset.card_pos.mp ((by decide : 0 < 2).trans_le hc)
  obtain ⟨he₁,he₂,he₁₂⟩ := rectangular_entropy_of_near_regular h₁ h₂ hG hp₀ hdeg₁ hdeg₂
  have hL₁ := asymmetricAlphabet_log_bounds (mul_nonneg (h.h₁_pos hh).le hL.le)
  have hL₂ := asymmetricAlphabet_log_bounds (mul_nonneg (h.h₂_pos hh).le hL.le)
  have hpl : log2 p = -h.i*L := by dsimp [p]; rw [log2_rpow_pos (by norm_num),log2_two,mul_one]
  have he' : log2 ((M₁ : ℝ)*M₂*p) = log2 (M₁ : ℝ)+log2 (M₂ : ℝ)-h.i*L := by
    rw [log2_mul_pos (mul_pos hM₁p hM₂p) hp₀,log2_mul_pos hM₁p hM₂p,hpl]
    ring
  have hmeanP₁ : (M₂ : ℝ)*p ≤ (2 : ℝ)^(h.b*L) := by
    have hn := (floor_pow_two_bounds (mul_nonneg (h.h₂_pos hh).le hL.le)).2
    exact (mul_le_mul_of_nonneg_right hn hp₀.le).trans (by
      dsimp [p]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply le_of_eq
      congr 1
      unfold LPEntropies.i LPEntropies.b
      ring)
  have hmeanP₂ : (M₁ : ℝ)*p ≤ (2 : ℝ)^(h.a*L) := by
    have hn := (floor_pow_two_bounds (mul_nonneg (h.h₁_pos hh).le hL.le)).2
    exact (mul_le_mul_of_nonneg_right hn hp₀.le).trans (by
      dsimp [p]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply le_of_eq
      congr 1
      unfold LPEntropies.i LPEntropies.a
      ring)
  refine ⟨G,hc,Finset.prod_pos (fun e _ => by split_ifs <;> linarith),?_,?_,?_,?_⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp he₁).1,hL₁.1],by linarith [(abs_le.mp he₁).2,hL₁.2]⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp he₂).1,hL₂.1],by linarith [(abs_le.mp he₂).2,hL₂.2]⟩
  · rw [he'] at he₁₂
    exact abs_le.mpr ⟨
      by nlinarith [(abs_le.mp he₁₂).1,hL₁.1,hL₂.1,show h.i = h.h₁+h.h₂-h.h₁₂ from rfl],
      by nlinarith [(abs_le.mp he₁₂).2,hL₁.2,hL₂.2,show h.i = h.h₁+h.h₂-h.h₁₂ from rfl]⟩
  · exact rectangularGraph_profile hM h hL G
      (fun u => (hdeg₁ u).2.trans (by nlinarith only [hmeanP₁]))
      (fun v => (hdeg₂ v).2.trans (by nlinarith only [hmeanP₂])) hrect

private theorem tendsto_asymmetricAlphabet_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L : ℝ => asymmetricAlphabet x L) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  have hp : Tendsto (fun L : ℝ => (2 : ℝ)^(x*L)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp (tendsto_id.const_mul_atTop hx)
  refine tendsto_atTop_mono' atTop ?_ (hp.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  exact (floor_pow_two_bounds (mul_nonneg hx.le hL)).1

private theorem eventually_asymmetric_large_mean {h : LPEntropies} (hh : h.InOpenCone) :
    ∀ᶠ L : ℝ in atTop,
      4*Real.log (max (asymmetricAlphabet h.h₁ L) (asymmetricAlphabet h.h₂ L) : ℕ) ≤
        (asymmetricAlphabet h.h₂ L : ℝ)*(2 : ℝ)^(-h.i*L)/4 ∧
      4*Real.log (max (asymmetricAlphabet h.h₁ L) (asymmetricAlphabet h.h₂ L) : ℕ) ≤
        (asymmetricAlphabet h.h₁ L : ℝ)*(2 : ℝ)^(-h.i*L)/4 := by
  let C := max h.h₁ h.h₂ * Real.log 2
  have ht {x : ℝ} (hx : 0 < x) :
      Tendsto (fun L : ℝ => (2 : ℝ)^(x*L)/L) atTop atTop := by
    refine (tendsto_exp_mul_div_rpow_atTop 1 (x*Real.log 2)
      (mul_pos hx (Real.log_pos (by norm_num)))).congr ?_
    intro L
    rw [Real.rpow_one,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_asymmetricAlphabet_atTop (h.h₁_pos hh)).eventually (eventually_ge_atTop 2),
    (tendsto_asymmetricAlphabet_atTop (h.h₂_pos hh)).eventually (eventually_ge_atTop 2),
    (ht hh.2.1).eventually (eventually_ge_atTop (32*C)),
    (ht hh.1).eventually (eventually_ge_atTop (32*C))] with L hL hc₁ hc₂ hx₁ hx₂
  let M₁ := asymmetricAlphabet h.h₁ L
  let M₂ := asymmetricAlphabet h.h₂ L
  let p := (2 : ℝ)^(-h.i*L)
  have hp : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hM₁ : (0 : ℝ) < M₁ := by dsimp [M₁]; exact_mod_cast (show 0 < asymmetricAlphabet h.h₁ L from zero_lt_two.trans_le hc₁)
  have hM₂ : (0 : ℝ) < M₂ := by dsimp [M₂]; exact_mod_cast (show 0 < asymmetricAlphabet h.h₂ L from zero_lt_two.trans_le hc₂)
  obtain ⟨hl₁,hu₁⟩ := floor_pow_two_bounds (mul_nonneg (h.h₁_pos hh).le hL.le)
  obtain ⟨hl₂,hu₂⟩ := floor_pow_two_bounds (mul_nonneg (h.h₂_pos hh).le hL.le)
  have hu : Real.log (max M₁ M₂ : ℕ) ≤ C*L := by
    have ht₁ := Real.log_le_log hM₁ hu₁
    have ht₂ := Real.log_le_log hM₂ hu₂
    rw [Real.log_rpow (by norm_num)] at ht₁ ht₂
    have hC₁ : h.h₁*Real.log 2 ≤ C := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg (by norm_num))
    have hC₂ : h.h₂*Real.log 2 ≤ C := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg (by norm_num))
    rcases le_total M₁ M₂ with he | he
    · rw [max_eq_right he]
      nlinarith only [ht₂,mul_le_mul_of_nonneg_right hC₂ hL.le]
    · rw [max_eq_left he]
      nlinarith only [ht₁,mul_le_mul_of_nonneg_right hC₁ hL.le]
  have hlP₁ : (2 : ℝ)^(h.b*L)/2 ≤ (M₂ : ℝ)*p := by
    change (2 : ℝ)^(h.h₂*L)/2 ≤ (M₂ : ℝ) at hl₂
    have he : (2 : ℝ)^(h.h₂*L)*p = (2 : ℝ)^(h.b*L) := by
      dsimp [p]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      unfold LPEntropies.i LPEntropies.b
      ring
    nlinarith only [mul_le_mul_of_nonneg_right hl₂ hp.le,he]
  have hlP₂ : (2 : ℝ)^(h.a*L)/2 ≤ (M₁ : ℝ)*p := by
    change (2 : ℝ)^(h.h₁*L)/2 ≤ (M₁ : ℝ) at hl₁
    have he : (2 : ℝ)^(h.h₁*L)*p = (2 : ℝ)^(h.a*L) := by
      dsimp [p]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      unfold LPEntropies.i LPEntropies.a
      ring
    nlinarith only [mul_le_mul_of_nonneg_right hl₁ hp.le,he]
  exact ⟨by nlinarith only [hlP₁,hu,(le_div_iff₀ hL).mp hx₁],
    by nlinarith only [hlP₂,hu,(le_div_iff₀ hL).mp hx₂]⟩

private theorem asymmetricOverhead_bounds {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) (hM₂ : 2 ≤ M₂) :
    let M := max M₁ M₂
    let K := log2 (20*log2 (M : ℝ))
    0 ≤ asymmetricBucketingOverhead M M₁ M₂ K ∧
      asymmetricBucketingOverhead M M₁ M₂ K ≤ bucketingOverhead M K 0 := by
  let M := max M₁ M₂
  let D := log2 (M : ℝ)
  let K := log2 (20*D)
  let B := ⌈2*D⌉₊
  have hM : 2 ≤ M := hM₁.trans (le_max_left _ _)
  have hM₁' : (2 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
  have hM₂' : (2 : ℝ) ≤ M₂ := by exact_mod_cast hM₂
  have hM' : (0 : ℝ) ≤ M := by positivity
  have hD : 1 ≤ D := log2_ge_one hM
  have hK : 0 ≤ K := by
    exact div_nonneg (Real.log_nonneg (by linarith : 1 ≤ 20*D)) (Real.log_nonneg (by norm_num))
  have hlogB : 0 ≤ log2 ((B : ℝ)+1) :=
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])) (Real.log_nonneg (by norm_num))
  have hprod : (1 : ℝ) ≤ (M₁ : ℝ)*M₂ :=
    le_trans (by norm_num : (1 : ℝ) ≤ 2*2) (mul_le_mul hM₁' hM₂' (by norm_num) (by positivity))
  have hlogprod : 0 ≤ log2 ((M₁ : ℝ)*M₂) :=
    div_nonneg (Real.log_nonneg hprod) (Real.log_nonneg (by norm_num))
  have hp : log2 ((M₁ : ℝ)*M₂) ≤ 2*D := by
    rw [log2_mul_pos (by linarith : (0 : ℝ) < M₁) (by linarith : (0 : ℝ) < M₂)]
    have h₁ := log2_le_log2 (by linarith : (0 : ℝ) < M₁)
      (show (M₁ : ℝ) ≤ M by exact_mod_cast le_max_left M₁ M₂)
    have h₂ := log2_le_log2 (by linarith : (0 : ℝ) < M₂)
      (show (M₂ : ℝ) ≤ M by exact_mod_cast le_max_right M₁ M₂)
    linarith only [h₁,h₂]
  change 0 ≤ K+2*log2 ((B : ℝ)+1)+2*log2 ((M₁ : ℝ)*M₂)/M ∧
    K+2*log2 ((B : ℝ)+1)+2*log2 ((M₁ : ℝ)*M₂)/M ≤ K+2*log2 ((B : ℝ)+1)+4*D/M+2*0
  exact ⟨add_nonneg (add_nonneg hK (mul_nonneg (by norm_num) hlogB))
    (div_nonneg (mul_nonneg (by norm_num) hlogprod) hM'),
    by nlinarith only [div_le_div_of_nonneg_right (show 2*log2 ((M₁ : ℝ)*M₂) ≤ 4*D by linarith) hM']⟩

set_option maxHeartbeats 1900000 in
/-- Theorem 4(2). At each sufficiently large integer scale, the graph is a
positive-probability outcome for the exact floor sizes and edge probability.
The joint operational ratio is one, all three normalized entropies converge,
and the separated ratio has the printed LP limsup. -/
theorem erdosRenyi_asymmetric_separation_upper {h : LPEntropies} (hh : h.InOpenCone) :
    ∃ N : ℕ,
    let L (n : ℕ) : ℝ := (n+N+1 : ℕ)
    let M₁ (n : ℕ) := asymmetricAlphabet h.h₁ (L n)
    let M₂ (n : ℕ) := asymmetricAlphabet h.h₂ (L n)
    ∃ G : ∀ n, Finset (Fin (M₁ n) × Fin (M₂ n)), ∃ hc : ∀ n, 2 ≤ (G n).card,
    let P (n : ℕ) := edgeSource (G n) (Finset.card_pos.mp ((by decide : 0 < 2).trans_le (hc n)))
    let W (n : ℕ) := graphChannel (G n)
    (∀ n, 0 < ∏ e : Fin (M₁ n) × Fin (M₂ n),
      if e ∈ G n then (2 : ℝ)^(-h.i*L n) else 1-(2 : ℝ)^(-h.i*L n)) ∧
    (∀ n, optimalBcTransmissionRatio (P n) (W n) = 1) ∧
    Tendsto (fun n => shannonEntropy (P n).fst/L n) atTop (𝓝 h.h₁) ∧
    Tendsto (fun n => shannonEntropy (P n).snd/L n) atTop (𝓝 h.h₂) ∧
    Tendsto (fun n => shannonEntropy (P n)/L n) atTop (𝓝 h.h₁₂) ∧
    limsup (fun n => separationRatio (P n) (W n)) atTop ≤ hanLP h ∧ hanLP h = kappaLP h := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev := ((tendsto_asymmetricAlphabet_atTop (h.h₁_pos hh)).eventually (eventually_ge_atTop 2)).and
    (((tendsto_asymmetricAlphabet_atTop (h.h₂_pos hh)).eventually (eventually_ge_atTop 2)).and
      (eventually_asymmetric_large_mean hh))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hnat.eventually hev)
  let L (n : ℕ) : ℝ := (n+N+1 : ℕ)
  let M₁ (n : ℕ) := asymmetricAlphabet h.h₁ (L n)
  let M₂ (n : ℕ) := asymmetricAlphabet h.h₂ (L n)
  let M (n : ℕ) := max (M₁ n) (M₂ n)
  let K (n : ℕ) := log2 (20*log2 (M n : ℝ))
  let η (n : ℕ) := asymmetricBucketingOverhead (M n) (M₁ n) (M₂ n) (K n)
  have hL (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  have hLlim : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => by
    dsimp [L]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]) hnat
  have hgood (n : ℕ) := hN (n+N+1) (by omega)
  choose G hc hprob hent₁ hent₂ hent₁₂ hprof using fun n => exists_asymmetric_graph_profile hh (hL n)
    (hgood n).1 (hgood n).2.1 (hgood n).2.2.1 (hgood n).2.2.2
  let P (n : ℕ) := edgeSource (G n) (Finset.card_pos.mp ((by decide : 0 < 2).trans_le (hc n)))
  refine ⟨N,G,hc,hprob,fun n => optimalBcTransmissionRatio_graph (G n) (hc n),?_,?_,?_,?_,(asymmetricLp_equalization hh).symm⟩
  · exact tendsto_normalized_of_error hLlim (Eventually.of_forall hent₁)
  · exact tendsto_normalized_of_error hLlim (Eventually.of_forall hent₂)
  · exact tendsto_normalized_of_error hLlim (Eventually.of_forall hent₁₂)
  have hη (n : ℕ) : 0 ≤ η n := (asymmetricOverhead_bounds (hgood n).1 (hgood n).2.1).1
  have hMlim : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left (M₁ n) (M₂ n))
      ((tendsto_asymmetricAlphabet_atTop (h.h₁_pos hh)).comp hLlim)
  have hMlog : Tendsto (fun n => log2 (M n : ℝ)/L n) atTop (𝓝 (max h.h₁ h.h₂)) := by
    refine tendsto_normalized_of_error (C := 1) hLlim (Eventually.of_forall fun n => ?_)
    have h₁ := asymmetricAlphabet_log_bounds (mul_nonneg (h.h₁_pos hh).le (hL n).le)
    have h₂ := asymmetricAlphabet_log_bounds (mul_nonneg (h.h₂_pos hh).le (hL n).le)
    change |log2 (max (M₁ n) (M₂ n) : ℕ)-max h.h₁ h.h₂*L n| ≤ 1
    have h₁' : (0 : ℝ) < M₁ n := by exact_mod_cast zero_lt_two.trans_le (hgood n).1
    have h₂' : (0 : ℝ) < M₂ n := by exact_mod_cast zero_lt_two.trans_le (hgood n).2.1
    rw [Nat.cast_max,log2_max_pos h₁' h₂',max_mul_of_nonneg _ _ (hL n).le]
    have hl : max (h.h₁*L n) (h.h₂*L n)-1 ≤ max (log2 (M₁ n : ℝ)) (log2 (M₂ n : ℝ)) := by
      rw [← max_sub_sub_right]
      exact max_le_max h₁.1 h₂.1
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [max_le_max h₁.2 h₂.2]⟩
  have hηlim : Tendsto (fun n => η n/L n) atTop (𝓝 0) := by
    have hu := ((tendsto_randomGraph_bucketingOverhead 0).comp hMlim).mul hMlog
    have hu' : Tendsto (fun n => bucketingOverhead (M n) (K n) 0 / L n) atTop (𝓝 0) := by
      rw [zero_mul] at hu
      refine hu.congr fun n => ?_
      have hD : 1 ≤ log2 (M n : ℝ) := log2_ge_one ((hgood n).1.trans (le_max_left _ _))
      change bucketingOverhead (M n) (K n) 0 / log2 (M n : ℝ) * (log2 (M n : ℝ)/L n) = _
      field_simp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
      (Eventually.of_forall fun n => div_nonneg (hη n) (hL n).le)
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right
        (asymmetricOverhead_bounds (hgood n).1 (hgood n).2.1).2 (hL n).le)
  have herror : Tendsto
      (fun n => (|log2 ((G n).card : ℝ)-L n*h.h₁₂|+2*η n+3)/L n) atTop (𝓝 0) := by
    have hconst := tendsto_const_nhds (x := (7 : ℝ)) |>.div_atTop hLlim
    have hu := hconst.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hηlim)
    simp only [mul_zero,add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun n => div_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
        (mul_nonneg (by norm_num) (hη n))) (by norm_num)) (hL n).le) (Eventually.of_forall fun n => ?_)
    have ht := hent₁₂ n
    rw [show shannonEntropy (P n) = log2 ((G n).card : ℝ) from shannonEntropy_edgeSource _ _,
      mul_comm h.h₁₂] at ht
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [ht]) (hL n).le
  have hupper₁ (n : ℕ) : log2 (M₁ n : ℝ) ≤ h.h₁*L n :=
    (asymmetricAlphabet_log_bounds (mul_nonneg (h.h₁_pos hh).le (hL n).le)).2
  have hupper₂ (n : ℕ) : log2 (M₂ n : ℝ) ≤ h.h₂*L n :=
    (asymmetricAlphabet_log_bounds (mul_nonneg (h.h₂_pos hh).le (hL n).le)).2
  rw [← asymmetricLp_equalization hh]
  refine asymmetric_graph_operational_upper hh M₁ M₂ G hc L η hL hη
    (fun n => (hupper₁ n).trans_eq (mul_comm _ _)) (fun n => (hupper₂ n).trans_eq (mul_comm _ _)) ?_ herror
  intro n μ hμ
  have hMk : 2 ≤ M n := (hgood n).1.trans (le_max_left _ _)
  have hK : 0 ≤ K n :=
    div_nonneg (Real.log_nonneg (by linarith [log2_ge_one hMk] : 1 ≤ 20*log2 (M n : ℝ)))
      (Real.log_nonneg (by norm_num))
  simpa only [Fintype.card_fin] using asymmetric_graph_dyadic_dominance (G n) μ hμ h hh (M n)
    (by simpa only [Fintype.card_fin] using le_max_left (M₁ n) (M₂ n))
    (by simpa only [Fintype.card_fin] using le_max_right (M₁ n) (M₂ n)) hMk (L n) (K n) (hL n) hK
    (by simpa only [Fintype.card_fin] using hupper₁ n) (by simpa only [Fintype.card_fin] using hupper₂ n) (hprof n)

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
