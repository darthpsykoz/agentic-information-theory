import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Advantage

/-! The score drift under independent conditional redraws. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

open InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

variable {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω] {n : ℕ}

/-- The Hamming distance between the two words of metric classes. -/
noncomputable def classHamming (s : X → Y → ℝ) (x z : Fin n → X) : ℝ :=
  ∑ i, classDisagreement s (x i) (z i)

/-- Conditional on the original words (x,y), each symbol of (Y') is
kept with probability `1 - t` and otherwise redrawn from `V`. -/
noncomputable def conditionalRedraw (V : DMC X Y) (t : ℝ) (x : Fin n → X)
    (y : Fin n → Y) (i : Fin n) (v : Y) : ℝ := by
  classical
  exact (if v = y i then 1 - t else 0) + t * V.trans (x i) v

private theorem conditionalRedraw_isLaw (V : DMC X Y) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (x : Fin n → X) (y : Fin n → Y) : IsLaw (conditionalRedraw V t x y) := by
  classical
  constructor
  · intro i v
    unfold conditionalRedraw
    exact add_nonneg (by split <;> linarith [ht.2]) (mul_nonneg ht.1 (V.nonneg _ _))
  · intro i
    simp [conditionalRedraw, Finset.sum_add_distrib, ← Finset.mul_sum, V.sum_one]

private theorem pmean_eval_coordinate {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (i : Fin n) (f : Y → ℝ) :
    pmean q (fun y => f (y i)) = ∑ v, q i v * f v := by
  classical
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [pmean_split i]
    simp only [Fin.insertNth_apply_same, ← Finset.sum_mul]
    change (∑ z : Fin n → Y, pmass (fun j => q (i.succAbove j)) z) *
      (∑ v, q i v * f v) = _
    rw [pmass_sum ⟨fun j => hq.1 (i.succAbove j), fun j => hq.2 (i.succAbove j)⟩, one_mul]

private theorem word_redraw_mean (V : DMC X Y) (s : X → Y → ℝ) {t : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) (x z : Fin n → X) (y : Fin n → Y) :
    pmean (conditionalRedraw V t x y) (wordAdvantage s x z) =
      (1 - t) * wordAdvantage s x z y +
        t * (∑ i, ∑ v, V.trans (x i) v * scoreDiff s (x i) (z i) v) := by
  classical
  have hscore : wordAdvantage s x z = fun y => ∑ i, scoreDiff s (x i) (z i) (y i) := by
    funext y
    simp [wordAdvantage, wordScore, scoreDiff, Finset.sum_sub_distrib]
  rw [hscore, pmean_sum]
  simp only [pmean_eval_coordinate (conditionalRedraw_isLaw V ht x y), conditionalRedraw]
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]

private theorem sum_prob_map_mul {A : Type*} [Fintype A] (P : ProbDist Ω)
    (f : Ω → A) (g : A → ℝ) :
    (∑ a, (P.map f).pmf a * g a) = ∑ ω, P.pmf ω * g (f ω) := by
  classical
  simp only [ProbDist.map, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The left-hand bound of Lemma 3. The only cancellation needed from the
shared uniform code marginal is equality of the `x` and `z` laws. -/
theorem lowerDrift (W : DMC X Y) (s : X → Y → ℝ) (cert : DriftCertificate W s)
    (P : ProbDist Ω) (x z : Ω → Fin n → X) (y : Ω → Fin n → Y)
    {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hxz : P.map x = P.map z)
    (hscore : 0 ≤ ∑ ω, P.pmf ω * wordAdvantage s (x ω) (z ω) (y ω)) :
    t * cert.margin * (∑ ω, P.pmf ω * classHamming s (x ω) (z ω)) ≤
      ∑ ω, P.pmf ω * pmean (conditionalRedraw cert.redrawChannel t (x ω) (y ω))
        (wordAdvantage s (x ω) (z ω)) := by
  classical
  let potentialSum (w : Fin n → X) := ∑ i, cert.potential (w i)
  have hc : (∑ ω, P.pmf ω * potentialSum (x ω)) =
      ∑ ω, P.pmf ω * potentialSum (z ω) := by
    rw [← sum_prob_map_mul P x potentialSum, ← sum_prob_map_mul P z potentialSum, hxz]
  have hpot (ω : Ω) :
      potentialSum (z ω) - potentialSum (x ω) + cert.margin * classHamming s (x ω) (z ω) ≤
      ∑ i, ∑ v, cert.redrawChannel.trans (x ω i) v * scoreDiff s (x ω i) (z ω i) v := by
    simpa only [potentialSum, classHamming, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => cert.drift (x ω i) (z ω i))
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun ω _ =>
    mul_le_mul_of_nonneg_left (hpot ω) (P.nonneg ω))
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_left_comm (P.pmf _) cert.margin, ← Finset.mul_sum] at htot
  have hnonneg := mul_nonneg (sub_nonneg.mpr ht.2) hscore
  simp_rw [word_redraw_mean cert.redrawChannel s ht, mul_add, Finset.sum_add_distrib,
    mul_left_comm (P.pmf _) (1 - t), mul_left_comm (P.pmf _) t, ← Finset.mul_sum]
  exact le_add_of_nonneg_of_le hnonneg (by
    have hd := mul_le_mul_of_nonneg_left htot ht.1
    rw [hc, sub_self, zero_add] at hd
    simpa only [mul_assoc] using hd)

private theorem word_redraw_law (W V : DMC X Y) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (x : Fin n → X) (v : Fin n → Y) :
    (∑ y, (W.power n).trans x y * pmass (conditionalRedraw V t x y) v) =
      ((redraw W V t ht).power n).trans x v := by
  classical
  change (∑ y : Fin n → Y,
    (∏ i, W.trans (x i) (y i)) * ∏ i, conditionalRedraw V t x y i (v i)) =
      ∏ i, (redraw W V t ht).trans (x i) (v i)
  simp_rw [← Finset.prod_mul_distrib, conditionalRedraw]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Y) =>
    W.trans (x i) b * ((if v i = b then 1 - t else 0) + t * V.trans (x i) (v i)))]
  apply Finset.prod_congr rfl
  intro i _
  dsimp [redraw]
  simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Finset.sum_mul, W.sum_one, one_mul]
  ring

private theorem word_redraw_total_mean (W V : DMC X Y) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (P : ProbDist Ω) (x : Ω → Fin n → X) (y : Ω → Fin n → Y)
    (hXY : P.mapPair x y = (W.power n).joint (P.map x))
    (f : (Fin n → X) → (Fin n → Y) → ℝ) :
    (∑ ω, P.pmf ω * pmean (conditionalRedraw V t (x ω) (y ω)) (f (x ω))) =
      ∑ u, (P.map x).pmf u * pmean (outLaw (redraw W V t ht) u) (f u) := by
  classical
  rw [← sum_prob_map_mul P (fun ω => (x ω, y ω))
    (fun uv => pmean (conditionalRedraw V t uv.1 uv.2) (f uv.1))]
  change (∑ uv, (P.mapPair x y).pmf uv *
    pmean (conditionalRedraw V t uv.1 uv.2) (f uv.1)) = _
  rw [hXY, Fintype.sum_prod_type]
  simp only [DMC.joint, mul_assoc, ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  unfold pmean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [← mul_assoc, ← Finset.sum_mul, word_redraw_law W V ht, power_trans_eq]

/-- Lemma 3. Equal input-word marginals cancel the potentials in the lower
bound. The original joint law and independent redraw yield the product law
needed for the upper bound. -/
theorem driftBounds [Nonempty X] [Nonempty Y]
    (W : DMC X Y) (s : X → Y → ℝ) (cert : DriftCertificate W s)
    (P : ProbDist Ω) (x z : Ω → Fin n → X) (y : Ω → Fin n → Y)
    {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hxz : P.map x = P.map z)
    (hXY : P.mapPair x y = (W.power n).joint (P.map x))
    (hscore : 0 ≤ ∑ ω, P.pmf ω * wordAdvantage s (x ω) (z ω) (y ω))
    (C : Finset (Fin n → X)) (hx : ∀ ω, x ω ∈ C) (hz : ∀ ω, z ω ∈ C)
    {p : ℝ} (hp : p < 1)
    (herror : ∀ u ∈ C, pprob (outLaw (redraw W cert.redrawChannel t ht) u)
      (scoreErrorEvent s C u) ≤ p) :
    let drift := ∑ ω, P.pmf ω * pmean (conditionalRedraw cert.redrawChannel t (x ω) (y ω))
      (wordAdvantage s (x ω) (z ω))
    t * cert.margin * (∑ ω, P.pmf ω * classHamming s (x ω) (z ω)) ≤ drift ∧
      drift ≤ scoreOscillation s * Real.sqrt ((n : ℝ) * p / (1 - p)) := by
  classical
  dsimp only
  refine ⟨lowerDrift W s cert P x z y ht hxz hscore, ?_⟩
  let g (u : Fin n → X) (v : Fin n → Y) :=
    if hu : u ∈ C then largestAdvantage s C hu v else 0
  let U := redraw W cert.redrawChannel t ht
  let upper := scoreOscillation s * Real.sqrt ((n : ℝ) * p / (1 - p))
  have h := word_redraw_total_mean W cert.redrawChannel ht P x y hXY g
  calc
    _ ≤ ∑ ω, P.pmf ω * pmean (conditionalRedraw cert.redrawChannel t (x ω) (y ω)) (g (x ω)) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left
        (pmean_mono (conditionalRedraw_isLaw _ ht _ _) fun v => by
          simpa [g, hx ω] using wordAdvantage_le_largest s C (hx ω) (hz ω) v)
        (P.nonneg ω)
    _ = ∑ u, (P.map x).pmf u * pmean (outLaw U u) (g u) := h
    _ ≤ ∑ u, (P.map x).pmf u * upper := by
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : u ∈ C
      · exact mul_le_mul_of_nonneg_left
          (by simpa only [g, dif_pos hu] using secondMomentAdvantage s C U hu hp (herror u hu))
          ((P.map x).nonneg u)
      · have hmass : (P.map x).pmf u = 0 := by
          unfold ProbDist.map
          simp only
          apply Finset.sum_eq_zero
          intro ω _
          have hne : x ω ≠ u := fun he => hu (he ▸ hx ω)
          simp [hne]
        simp [hmass]
    _ = upper := by rw [← Finset.sum_mul, (P.map x).sum_one, one_mul]

/-- The per-symbol disagreement bound in the proof of Theorem 2. The
original pessimistic-tie error bound is imposed on the expurgated code. -/
theorem finiteConverse_disagreement [Nonempty X] [Nonempty Y]
    (W : DMC X Y) (s : X → Y → ℝ) (cert : DriftCertificate W s)
    (P : ProbDist Ω) (x z : Ω → Fin n → X) (y : Ω → Fin n → Y)
    (hxz : P.map x = P.map z) (hXY : P.mapPair x y = (W.power n).joint (P.map x))
    (hscore : 0 ≤ ∑ ω, P.pmf ω * wordAdvantage s (x ω) (z ω) (y ω))
    (C : Finset (Fin n → X)) (hx : ∀ ω, x ω ∈ C) (hz : ∀ ω, z ω ∈ C)
    (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ ∧ τ ≤ √(n : ℝ)) (ε' : ℝ)
    (herror : ∀ u ∈ C, pprob (outLaw W u) (scoreErrorEvent s C u) ≤ ε') :
    let D := contiguityConstant cert.redrawChannel W
    let p := Real.exp (τ ^ 2 * D / 2) * Real.sqrt ε'
    p < 1 →
    (∑ ω, P.pmf ω * classHamming s (x ω) (z ω)) / (n : ℝ) ≤
      scoreOscillation s / (cert.margin * τ) * Real.sqrt (p / (1 - p)) := by
  classical
  dsimp only
  let D := contiguityConstant cert.redrawChannel W
  let p := Real.exp (τ ^ 2 * D / 2) * Real.sqrt ε'
  change p < 1 → _
  intro hp
  let t := τ / √(n : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hroot := Real.sqrt_pos.mpr hn'
  have ht : 0 ≤ t ∧ t ≤ 1 :=
    ⟨(div_pos hτ.1 hroot).le, (div_le_one hroot).mpr hτ.2⟩
  let U := redraw W cert.redrawChannel t ht
  have hU (u : Fin n → X) (hu : u ∈ C) :
      pprob (outLaw U u) (scoreErrorEvent s C u) ≤ p := by
    let A := Finset.univ.filter (scoreErrorEvent s C u)
    have he (K : DMC X Y) :
        ∑ v ∈ A, (K.power n).trans u v = pprob (outLaw K u) (scoreErrorEvent s C u) := by
      rw [Finset.sum_filter, outputSum_eq_pprob]
    have h := contiguity W cert.redrawChannel cert.supported hn τ hτ u A
      ((he W).trans_le (herror u hu))
    exact (he U).symm.trans_le (h.1.trans h.2)
  have h := driftBounds W s cert P x z y ht hxz hXY hscore C hx hz hp hU
  let E := ∑ ω, P.pmf ω * classHamming s (x ω) (z ω)
  have hbound : t * cert.margin * E ≤
      scoreOscillation s * Real.sqrt ((n : ℝ) * p / (1 - p)) := h.1.trans h.2
  have ht' : 0 < t := div_pos hτ.1 hroot
  have hc := cert.margin_pos
  have hdenom : (n : ℝ) * t * cert.margin = √(n : ℝ) * (cert.margin * τ) := by
    replace hroot := hroot.ne'
    dsimp [t]
    field_simp
    rw [Real.sq_sqrt hn'.le]
    ring
  rw [mul_div_assoc, Real.sqrt_mul hn'.le] at hbound
  calc
    E / (n : ℝ) = (t * cert.margin * E) / ((n : ℝ) * t * cert.margin) := by
      field_simp
    _ ≤ (scoreOscillation s * (√(n : ℝ) * Real.sqrt (p / (1 - p)))) /
        ((n : ℝ) * t * cert.margin) :=
      div_le_div_of_nonneg_right hbound (by positivity)
    _ = _ := by rw [hdenom]; field_simp <;> ring

end InfoTheory.PaperProofs.MismatchMultiletterLM
