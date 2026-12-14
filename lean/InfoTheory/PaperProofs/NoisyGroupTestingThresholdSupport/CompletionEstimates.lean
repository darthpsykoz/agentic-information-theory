import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.CompletionBackground
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.WeakEvidenceScore

/-! Finite probability bounds for the good background and its completion. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Chebyshev for real-valued event probabilities. -/
theorem completion_chebyshev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {W : Ω → ℝ} (hW : MemLp W 2 P) {a : ℝ} (ha : 0 < a) :
    P.real {x | a ≤ |W x - (∫ z, W z ∂P)|} ≤ variance W P / a^2 := by
  have h := meas_ge_le_variance_div_sq hW ha
  change (P _).toReal ≤ _
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg W P) (sq_nonneg a))] at h'

private theorem completion_integral_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hunit : ∀ x, g x ≤ 1) (bad : Set Ω) {b : ℝ} (hb : 0 ≤ b)
    (hgood : ∀ x ∉ bad, g x ≤ b) :
    (∫ x, g x ∂P) ≤ P.real bad + b := by
  have hs := (Set.to_countable bad).measurableSet
  rw [← integral_add_compl hs Integrable.of_finite]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∫ _x in bad, (1 : ℝ) ∂P :=
        setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
          hs (fun x _ => hunit x)
      _ = _ := by simp
  · calc
      _ ≤ ∫ _x in badᶜ, b ∂P :=
        setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
          hs.compl hgood
      _ = P.real badᶜ * b := by simp
      _ ≤ b := by
        have h : P.real badᶜ ≤ 1 := measureReal_le_one
        simpa using mul_le_mul_of_nonneg_right h hb

/-- The probability of the paper's all-strong receiver event at a fixed support. -/
noncomputable def allStrongProbability {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (pool : Test → Finset (Fin n)) (H S : Finset (Fin n))
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) : ℝ :=
  (Measure.infinitePi (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S)).real
    {y | ∀ i ∈ S \ H, t < deletionLogLikelihood p H pool S i (S ∩ H, y)}

theorem allStrongProbability_unit {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (pool : Test → Finset (Fin n)) (H S : Finset (Fin n))
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) :
    allStrongProbability pool H S p hp t ∈ Icc (0 : ℝ) 1 := by
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Given a good background, the probability after actual uniform completion
is bounded by the conditional Chebyshev term and the exponential score term. -/
theorem completion_allStrong_conditional_bound {n k : ℕ} (hk : k ≤ n)
    {Test : Type*} [Fintype Test] [DecidableEq Test] (pool : Test → Finset (Fin n))
    (H A J : Finset (Fin n)) (hJ : J ⊆ Hᶜ) (hAk : A.card ≤ k)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) (D : ℕ)
    (hD : ∀ i ∈ J, (incidentRows pool i).card ≤ D)
    {a : ℝ} (ha : 0 < a) :
    let X := weakEvidenceWeight pool (convexMinorant D (signedWalkSurvival p hp t))
    let T := (Finset.univ : Finset (Fin n)) \ A
    let F := ∑ i ∈ J, X i (fun v => decide (v ∈ A))
    a ≤ (((k-A.card : ℕ) : ℝ)/T.card)*F →
    (∫ S, allStrongProbability pool H S p hp t ∂completionGiven Finset.univ k A) ≤
      4/a + Real.exp (-(a/2)) := by
  classical
  intro X T F hlow
  let w (i : Fin n) := if i ∈ J then X i (fun v => decide (v ∈ A)) else 0
  let P := completionSample T (k-A.card)
  let W (S : Finset (Fin n)) := ∑ i ∈ T, w i * completionIndicator i S
  have hm : k-A.card ≤ T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_le_sub_right hk _
  letI := completionSample_probability T hm
  have hunit (i : Fin n) (hi : i ∈ T) : w i ∈ Icc (0 : ℝ) 1 := by
    by_cases h : i ∈ J
    · have hA : i ∉ A := (Finset.mem_sdiff.mp hi).2
      let u := ∑ j ∈ incidentRows pool i, rowAvoidance ((pool j).erase i)
        (fun v => decide (v ∈ A))
      have hu : u ≤ (incidentRows pool i).card := by
        calc
          _ ≤ ∑ _j ∈ incidentRows pool i, (1 : ℕ) :=
            Finset.sum_le_sum fun j _ => by unfold rowAvoidance; split_ifs <;> omega
          _ = _ := by simp
      let s := signedWalkSurvival p hp t
      obtain ⟨_, _, hf⟩ := convexMinorant_properties D s
        (fun v _ => (signedWalkSurvival_unit p hp t v).1)
        ((signedWalkSurvival_antitone p hp t).antitoneOn (Iic D))
      have hw : w i = convexMinorant D s u := by simp [w, h, X, weakEvidenceWeight, hA, s, u]
      rw [hw]
      obtain ⟨h₀,h₁⟩ := hf u (hu.trans (hD i h))
      exact ⟨(div_nonneg (signedWalkSurvival_unit p hp t u).1 (by positivity)).trans h₀,
        h₁.trans (signedWalkSurvival_unit p hp t u).2⟩
    · simp [w, h]
  have hwT : (∑ i ∈ T, w i) = F := by
    have hw (i : Fin n) (hi : i ∈ J \ T) : X i (fun v => decide (v ∈ A)) = 0 := by
      have hiA : i ∈ A := by simpa [T] using (Finset.mem_sdiff.mp hi).2
      simp [X, weakEvidenceWeight, hiA]
    simp only [w, ← Finset.sum_filter]
    have hfilter : T.filter (fun i => i ∈ J) = J ∩ T := by ext i; simp [and_comm]
    rw [hfilter]
    exact Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left (fun i hi => hw i (by simpa using hi))
      (fun _ _ => rfl)
  obtain ⟨hmean,hvar⟩ := completionSample_weight_stats T hm w hunit
  change (∫ x, W x ∂P) = _ at hmean
  change variance W P ≤ ∫ x, W x ∂P at hvar
  let m := ∫ x, W x ∂P
  have hma : a ≤ m := by
    change a ≤ ∫ x, W x ∂P
    rwa [hmean, hwT]
  have hmpos : 0 < m := ha.trans_le hma
  let bad := {x | W x < m/2}
  have hbad : P.real bad ≤ 4/a := by
    calc
      _ ≤ P.real {x | m/2 ≤ |W x - m|} := by
        apply measureReal_mono (h₂ := measure_ne_top _ _)
        intro x hx
        change m/2 ≤ |W x-m|
        exact (show m/2 ≤ -(W x-m) by change W x < m/2 at hx; linarith).trans (neg_le_abs _)
      _ ≤ variance W P / (m/2)^2 := completion_chebyshev (completion_memLp_two W) (by positivity)
      _ ≤ m/(m/2)^2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = 4/m := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) ha hma
  have hsum (B : Finset (Fin n)) : W B = ∑ i ∈ J ∩ ((B ∪ A) \ A), X i (fun v => decide (v ∈ A)) := by
    have hterm (i : Fin n) :
        w i * completionIndicator i B = if i ∈ J ∧ i ∈ B then X i (fun v => decide (v ∈ A)) else 0 := by
      by_cases hi : i ∈ J <;> by_cases hB : i ∈ B <;> simp [w, completionIndicator, hi, hB]
    simp_rw [W, hterm, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [T, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and,
      Finset.mem_inter]
    tauto
  rw [completionGiven_eq_map Finset.univ A (Finset.subset_univ _) hAk,
    integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have he (B : Finset (Fin n)) (hB : B ∉ bad) :
      allStrongProbability pool H (B ∪ A) p hp t ≤ Real.exp (-(a/2)) := by
    have hs := allStrong_probability_le_exp pool H (B ∪ A) A J Finset.subset_union_right
      hJ hp t D hD
    change allStrongProbability pool H (B ∪ A) p hp t ≤ _ at hs
    rw [← hsum B] at hs
    apply hs.trans
    apply Real.exp_le_exp.mpr
    change ¬ W B < m/2 at hB
    linarith [le_of_not_gt hB]
  exact (completion_integral_le (fun B => (allStrongProbability_unit pool H (B ∪ A) p hp t).2)
    bad (Real.exp_pos _).le he).trans (add_le_add hbad le_rfl)

/-- The finite bound obtained by the actual two-stage coupling and the good
background event in Lemma 5. -/
theorem uniform_allStrong_probability_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {Test : Type*} [Fintype Test] [DecidableEq Test] (pool : Test → Finset (Fin n))
    (H J : Finset (Fin n)) (hJ : J ⊆ Hᶜ)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) (D R : ℕ)
    (hD : ∀ i, (incidentRows pool i).card ≤ D) (hR : ∀ j, (pool j).card ≤ R)
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    let P := backgroundCubeMeasure (Fin n) ρ hρ
    let X := weakEvidenceWeight pool (convexMinorant D (signedWalkSurvival p hp t))
    let F := fun x => ∑ i ∈ J, X i x
    let μ := ∫ x, F x ∂P
    let b := ((k : ℝ) - n*ρ)/2
    let a := b*μ/(2*n)
    0 < b → 0 < μ →
    (∫ S, allStrongProbability pool H S p hp t ∂completionSample Finset.univ k) ≤
      (4*((1+D*R : ℕ) : ℝ)/μ + (n : ℝ)*ρ*(1-ρ)/b^2) +
        (4/a + Real.exp (-(a/2))) := by
  classical
  intro P X F μ b a hb hμ
  have ha : 0 < a := by dsimp [a]; positivity
  let G (S : Finset (Fin n)) := allStrongProbability pool H S p hp t
  let Bk := fun (x : Fin n → Bool) => completionGiven Finset.univ k (backgroundItems x)
  have havg :
      (∫ S, G S ∂completionSample Finset.univ k) = ∫ x, (∫ S, G S ∂Bk x) ∂P := by
    rw [← backgroundCube_completion_uniform (k := k) (by simpa using hk) hρ]
    rw [integral_finsetSum_measure (fun x _ => by
      letI := completionGiven_probability Finset.univ (k := k) (by simpa using hk) (backgroundItems x)
      exact Integrable.of_finite.smul_measure (measure_ne_top _ _)),
      integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun x _ => integral_smul_measure G _
  let badF := {x | F x < μ/2}
  let count (x : Fin n → Bool) : ℝ := (backgroundItems x).card
  let badN := {x | (k : ℝ)-b < count x}
  have hvar : variance F P ≤ ((1+D*R : ℕ) : ℝ)*μ := by
    let w := signedWalkSurvival p hp t
    obtain ⟨_, _, hminor⟩ := convexMinorant_properties D w
      (fun v _ => (signedWalkSurvival_unit p hp t v).1)
      ((signedWalkSurvival_antitone p hp t).antitoneOn (Iic D))
    have hf (v) (hv : v ≤ D) : convexMinorant D w v ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_nonneg (signedWalkSurvival_unit p hp t v).1 (by positivity)).trans (hminor v hv).1,
       (hminor v hv).2.trans (signedWalkSurvival_unit p hp t v).2⟩
    rw [backgroundCubeMeasure_variance, show μ = bernoulliCubeExpect (fun _ => ρ) F from
      backgroundCubeMeasure_integral ρ hρ F]
    exact weakEvidenceWeight_variance_bound pool J (convexMinorant D w) D R hD hR hf ρ hρ.1 hρ.2
  have hbadF : P.real badF ≤ 4*((1+D*R : ℕ) : ℝ)/μ := by
    calc
      _ ≤ P.real {x | μ/2 ≤ |F x-μ|} := by
        apply measureReal_mono (h₂ := measure_ne_top _ _)
        intro x hx
        change μ/2 ≤ |F x-μ|
        exact (show μ/2 ≤ -(F x-μ) by change F x < μ/2 at hx; linarith).trans (neg_le_abs _)
      _ ≤ variance F P/(μ/2)^2 := completion_chebyshev (completion_memLp_two F) (by positivity)
      _ ≤ (((1+D*R : ℕ) : ℝ)*μ)/(μ/2)^2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = _ := by field_simp; ring
  obtain ⟨hnmean,hnvar⟩ := backgroundCubeMeasure_count_stats (V := Fin n) ρ hρ
  have hm : (∫ x, count x ∂P) = (n : ℝ)*ρ := by simpa [P, count] using hnmean
  have hv : variance count P = (n : ℝ)*ρ*(1-ρ) := by simpa [P, count] using hnvar
  have hbadN : P.real badN ≤ (n : ℝ)*ρ*(1-ρ)/b^2 := by
    calc
      _ ≤ P.real {x | b ≤ |count x-(∫ v, count v ∂P)|} := by
        apply measureReal_mono (h₂ := measure_ne_top _ _)
        intro x hx
        rw [mem_setOf_eq, hm]
        apply le_abs.mpr
        left
        change (k : ℝ)-b < count x at hx
        dsimp [b] at *
        linarith
      _ ≤ variance count P/b^2 := completion_chebyshev (completion_memLp_two count) hb
      _ = _ := by rw [hv]
  have hunit (x : Fin n → Bool) : (∫ S, G S ∂Bk x) ≤ 1 := by
    letI := completionGiven_probability Finset.univ (k := k) (by simpa using hk) (backgroundItems x)
    calc
      _ ≤ ∫ _S, (1 : ℝ) ∂Bk x :=
        integral_mono Integrable.of_finite Integrable.of_finite
          (fun S => (allStrongProbability_unit pool H S p hp t).2)
      _ = _ := by simp
  have hgood (x : Fin n → Bool) (hx : x ∉ badF ∪ badN) :
      (∫ S, G S ∂Bk x) ≤ 4/a+Real.exp (-(a/2)) := by
    let A := backgroundItems x
    let T := (Finset.univ : Finset (Fin n)) \ A
    have hnA : (A.card : ℝ) ≤ (k : ℝ)-b := by
      exact le_of_not_gt (fun h => hx (Or.inr h))
    have hAk : A.card ≤ k := by exact_mod_cast (show (A.card : ℝ) ≤ k by linarith)
    have hTx : (0 : ℝ) < T.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (hAk.trans hk)]
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
      linarith
    have hTn : (T.card : ℝ) ≤ n := by
      exact_mod_cast (show T.card ≤ n by simpa using Finset.card_le_univ T)
    have hrem : b ≤ ((k-A.card : ℕ) : ℝ) := by rw [Nat.cast_sub hAk]; linarith
    have hb' : b/(n : ℝ) ≤ ((k-A.card : ℕ) : ℝ)/T.card := by
      exact (div_le_div_of_nonneg_left hb.le hTx hTn).trans
        (div_le_div_of_nonneg_right hrem hTx.le)
    have hxF : μ/2 ≤ F x := le_of_not_gt (fun h => hx (Or.inl h))
    have hbits : (fun v => decide (v ∈ A)) = x := by
      funext v
      cases he : x v <;> simp [A, backgroundItems, he]
    have hlow :
        a ≤ (((k-A.card : ℕ) : ℝ)/T.card) * ∑ i ∈ J, X i (fun v => decide (v ∈ A)) := by
      rw [hbits]
      change a ≤ _ * F x
      calc
        _ = (b/(n : ℝ))*(μ/2) := by dsimp [a]; ring
        _ ≤ _ := mul_le_mul hb' hxF (by positivity) (by positivity)
    exact completion_allStrong_conditional_bound hk pool H A J hJ hAk hp t D (fun i _ => hD i) ha hlow
  rw [havg]
  refine (completion_integral_le hunit (badF ∪ badN) (by positivity) hgood).trans ?_
  exact add_le_add ((measureReal_union_le badF badN).trans (add_le_add hbadF hbadN)) le_rfl

open Lean in
run_cmd do
  for decl in #[``completion_chebyshev, ``allStrongProbability, ``allStrongProbability_unit,
      ``completion_allStrong_conditional_bound, ``uniform_allStrong_probability_bound] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
