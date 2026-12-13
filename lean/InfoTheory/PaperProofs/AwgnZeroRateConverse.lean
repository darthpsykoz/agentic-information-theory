import InfoTheory.PaperProofs.AwgnReliabilityFinite

/-!
# Shannon's zero-rate converse `E(R, P) ≤ P/4` on the frozen AWGN objects

For the frozen objects of `InfoTheory.Problems.AwgnReliabilityLowRate` (unit noise variance,
per-codeword power `∑ᵢ x(m)ᵢ² ≤ nP`, average error, `M = ⌈e^{nR}⌉`) we prove the non-asymptotic
bound, for every `(n, M)` code with `M ≥ 2`, `P ≥ 0` and every `a > 0`,

  `P_e ≥ (1/16) · exp(-(nP/4 + nP/(2(M-1)) + a·nP + 1/a))`     (`avgErrorProb_ge_sharp`),

and deduce Shannon's (1959) zero-rate upper bound on the reliability function

  `awgnReliability R P ≤ P/4`   for all `R > 0`, `P ≥ 0`      (`awgnReliability_le_quarter`).

This sharpens `InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnReliability_le_four_mul`
(`≤ 4P`) to the tight constant: `P/4 = E_ex(0⁺, P)` is the known zero-rate value.

## Proof route (no Gaussian tail function, no Neyman–Pearson)
1. *Sharp shift lemma* (`noise_mass_ge_sharp`).  Under `N(δ, I)` the log-likelihood ratio
   `L = ln dN(δ,I)/dN(0,I)` is affine with mean `‖δ‖²/2` and variance `‖δ‖²`
   (`variance_sum_pi`).  Chebyshev with deviation `c = a‖δ‖² + 1/a` (so `‖δ‖²/c² ≤ 1/4`)
   and the change of measure `dN(0,I) = e^{-L} dN(δ,I)` give: `N(δ,I)(B) ≥ ½` implies
   `N(0,I)(B) ≥ ¼ e^{-(‖δ‖²/2 + a‖δ‖² + 1/a)}`.
2. *Midpoint binary test* (`errorProb_pair_ge`).  The midpoint law of two codewords at squared
   distance `D` gives mass `≥ ½` to the decoding region of one of them or its complement; with
   `‖δ‖² = D/4` this yields `λ_m + λ_{m'} ≥ ¼ e^{-(D/8 + aD/4 + 1/a)}`, the optimal pairwise
   exponent `D/8` up to `o(n)`.
3. *Expurgation and Plotkin averaging* (`expurgate`, `exists_close_pair`).  At least
   `(M+1)/2` messages have `λ ≤ 2P_e`; among `K` of them some pair has
   `(K - 1) D ≤ 2KnP`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnZeroRateConverse

open InfoTheory InfoTheory.Problems.AwgnReliabilityLowRate InfoTheory.Known.GaussianChannel

/-- With unit variances the letter LLR `ln(φ(t - x)/φ(t))` is affine: `x t - x²/2`. -/
lemma letterLLR_eq (x t : ℝ) : awgnLetterLLR 1 1 x t = x * t - x ^ 2 / 2 := by
  rw [awgnLetterLLR_eq one_pos one_pos]
  simp only [div_one, Real.log_one, mul_zero, zero_sub]
  ring

lemma memLp_letterLLR (x : ℝ) :
    MemLp (awgnLetterLLR 1 1 x) 2 (gaussianReal x (1 : ℝ).toNNReal) := by
  have h : awgnLetterLLR 1 1 x = fun t => x * id t - x ^ 2 / 2 := by
    funext t; rw [letterLLR_eq]; rfl
  rw [h]
  exact ((memLp_id_gaussianReal 2).const_mul x).sub (memLp_const _)

lemma variance_letterLLR (x : ℝ) :
    Var[awgnLetterLLR 1 1 x; gaussianReal x (1 : ℝ).toNNReal] = x ^ 2 := by
  have h : awgnLetterLLR 1 1 x = fun t => x * t - x ^ 2 / 2 := by
    funext t; rw [letterLLR_eq]
  rw [h, variance_sub_const (by fun_prop), variance_const_mul, variance_fun_id_gaussianReal]
  simp

/-- Variance of the block LLR under its own law `N(δ, I)`: `‖δ‖²`. -/
lemma variance_blockLLR {n : ℕ} (δ : Fin n → ℝ) :
    Var[awgnBlockLLR 1 1 δ; awgnBlockLaw n 1 δ] = ∑ i, δ i ^ 2 := by
  have h : awgnBlockLLR 1 1 δ = ∑ i, fun ω : Fin n → ℝ => awgnLetterLLR 1 1 (δ i) (ω i) := by
    funext ω; simp [awgnBlockLLR]
  rw [h]
  unfold awgnBlockLaw memorylessLaw awgnLetterLaw
  rw [variance_sum_pi (μ := fun i => gaussianReal (δ i) (1 : ℝ).toNNReal)
    (X := fun i => awgnLetterLLR 1 1 (δ i)) (fun i => memLp_letterLLR (δ i))]
  exact Finset.sum_congr rfl (fun i _ => variance_letterLLR (δ i))

lemma memLp_blockLLR {n : ℕ} (δ : Fin n → ℝ) :
    MemLp (awgnBlockLLR 1 1 δ) 2 (awgnBlockLaw n 1 δ) := by
  have h : awgnBlockLLR 1 1 δ = ∑ i, fun ω : Fin n → ℝ => awgnLetterLLR 1 1 (δ i) (ω i) := by
    funext ω; simp [awgnBlockLLR]
  rw [h]
  refine memLp_finsetSum' _ (fun i _ => ?_)
  unfold awgnBlockLaw memorylessLaw awgnLetterLaw
  exact (memLp_letterLLR (δ i)).comp_measurePreserving
    (measurePreserving_eval (fun i => gaussianReal (δ i) (1 : ℝ).toNNReal) i)

lemma integral_blockLLR {n : ℕ} (δ : Fin n → ℝ) :
    ∫ y, awgnBlockLLR 1 1 δ y ∂awgnBlockLaw n 1 δ = (∑ i, δ i ^ 2) / 2 := by
  rw [integral_awgnBlockLLR one_pos one_pos, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [div_one, Real.log_one, mul_zero, zero_sub]
  ring

/-- `(a V + 1/a)² ≥ 4 V` for `a > 0`, `V ≥ 0` (AM–GM). -/
lemma four_mul_le_sq {a V : ℝ} (ha : 0 < a) (hV : 0 ≤ V) : 4 * V ≤ (a * V + 1 / a) ^ 2 := by
  have h1 : a * (1 / a) = 1 := by field_simp
  nlinarith [sq_nonneg (a * V - 1 / a)]

/-- **Sharp Gaussian shift lemma.**  If `N(δ, I)(B) ≥ ½`, then for every `a > 0`
    `N(0, I)(B) ≥ ¼ · exp(-(‖δ‖²/2 + a‖δ‖² + 1/a))`.
    Proof: Chebyshev for the (affine) log-likelihood ratio `L` under `N(δ, I)`, whose mean is
    `‖δ‖²/2` and variance `‖δ‖²`, then the change of measure `dN(0, I) = e^{-L} dN(δ, I)` on
    `B ∩ {L < ‖δ‖²/2 + c}`, `c = a‖δ‖² + 1/a`. -/
lemma noise_mass_ge_sharp {n : ℕ} (δ : Fin n → ℝ) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    (hs : 1 / 2 ≤ (awgnBlockLaw n 1 δ).real B) {a : ℝ} (ha : 0 < a) :
    (1 / 4) * Real.exp (-((∑ i, δ i ^ 2) / 2 + a * ∑ i, δ i ^ 2 + 1 / a)) ≤
      (awgnNoise n 1).real B := by
  set V := ∑ i, δ i ^ 2 with hVdef
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  set L := awgnBlockLLR 1 1 δ with hL
  set μ := awgnBlockLaw n 1 δ with hμ
  set c := a * V + 1 / a with hcdef
  have hc : 0 < c := by positivity
  set τ := V / 2 + c with hτ
  have hLm : Measurable L := measurable_awgnBlockLLR 1 1 δ
  -- Chebyshev
  have hcheb := meas_ge_le_variance_div_sq (memLp_blockLLR δ) hc
  rw [variance_blockLLR] at hcheb
  have hmean : μ[L] = V / 2 := integral_blockLLR δ
  rw [hmean] at hcheb
  have hV4 : V / c ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := four_mul_le_sq ha hV
    linarith
  set T := {y | τ ≤ L y} with hT
  have hTm : MeasurableSet T := measurableSet_le measurable_const hLm
  have hTsub : T ⊆ {y | c ≤ |L y - V / 2|} := by
    intro y hy
    simp only [hT, Set.mem_ofPred_eq] at hy
    simp only [Set.mem_ofPred_eq]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hTμ : μ.real T ≤ 1 / 4 := by
    have h1 : μ T ≤ ENNReal.ofReal (1 / 4) :=
      (measure_mono hTsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal hV4))
    rw [measureReal_def]
    exact (ENNReal.toReal_le_of_le_ofReal (by norm_num) h1)
  have hBT : 1 / 4 ≤ μ.real (B ∩ Tᶜ) := by
    have hcov : B ⊆ (B ∩ Tᶜ) ∪ T := by
      intro y hy
      by_cases hyT : y ∈ T
      · exact Or.inr hyT
      · exact Or.inl ⟨hy, hyT⟩
    have h1 := measureReal_mono hcov (μ := μ)
    have h2 := measureReal_union_le (μ := μ) (B ∩ Tᶜ) T
    linarith
  -- change of measure
  have hQ : awgnNoise n 1 = μ.withDensity (fun y => ENNReal.ofReal (Real.exp (-L y))) :=
    awgnRefLaw_eq_withDensity one_pos one_pos δ
  have hmeasBT : MeasurableSet (B ∩ Tᶜ) := hB.inter hTm.compl
  have hkey : ENNReal.ofReal (Real.exp (-τ)) * μ (B ∩ Tᶜ) ≤ awgnNoise n 1 B := by
    calc ENNReal.ofReal (Real.exp (-τ)) * μ (B ∩ Tᶜ)
        = ∫⁻ _ in B ∩ Tᶜ, ENNReal.ofReal (Real.exp (-τ)) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in B ∩ Tᶜ, ENNReal.ofReal (Real.exp (-L y)) ∂μ := by
          refine setLIntegral_mono hLm.neg.exp.ennreal_ofReal (fun y hy => ?_)
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hy2 : y ∉ T := hy.2
          simp only [hT, Set.mem_ofPred_eq, not_le] at hy2
          linarith
      _ = awgnNoise n 1 (B ∩ Tᶜ) := by rw [hQ, withDensity_apply _ hmeasBT]
      _ ≤ awgnNoise n 1 B := measure_mono Set.inter_subset_left
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hkey
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  have hτ' : -(V / 2 + a * V + 1 / a) = -τ := by rw [hτ, hcdef]; ring
  rw [hτ']
  have he : 0 < Real.exp (-τ) := Real.exp_pos _
  have : Real.exp (-τ) * (1 / 4) ≤ Real.exp (-τ) * μ.real (B ∩ Tᶜ) :=
    mul_le_mul_of_nonneg_left hBT he.le
  rw [measureReal_def] at this
  rw [measureReal_def]
  linarith

/-- Noise mass of a translated set: `N(d, I)(B) = N(0, I){z | d + z ∈ B}`. -/
lemma blockLaw_real_eq {n : ℕ} (d : Fin n → ℝ) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    (awgnBlockLaw n 1 d).real B = (awgnNoise n 1).real ((fun z => d + z) ⁻¹' B) := by
  rw [awgnBlockLaw_eq_map, measureReal_def, Measure.map_apply (measurable_const_add d) hB,
    measureReal_def]

/-- **Pairwise binary-test bound with the optimal exponent `D/8`.**  For two distinct messages
    at squared distance `D = ‖x(m') - x(m)‖²` and every `a > 0`,
    `λ_m + λ_{m'} ≥ ¼ exp(-(D/8 + aD/4 + 1/a))`.  The midpoint law `N((x(m)+x(m'))/2, I)` gives
    mass `≥ ½` either to the decoding region of `m'` or to its complement; apply
    `noise_mass_ge_sharp` with shift `±(x(m') - x(m))/2`. -/
lemma errorProb_pair_ge {n M : ℕ} (C : AwgnCode n M) {m m' : Fin M} (hmm : m ≠ m') {a : ℝ}
    (ha : 0 < a) :
    (1 / 4) * Real.exp (-((∑ i, (C.encoder m' i - C.encoder m i) ^ 2) / 8 +
        a * (∑ i, (C.encoder m' i - C.encoder m i) ^ 2) / 4 + 1 / a)) ≤
      (awgnErrorProb C 1 m).toReal + (awgnErrorProb C 1 m').toReal := by
  set D := ∑ i, (C.encoder m' i - C.encoder m i) ^ 2 with hD
  set δ : Fin n → ℝ := fun i => (C.encoder m' i - C.encoder m i) / 2 with hδ
  set w : Fin n → ℝ := fun i => (C.encoder m i + C.encoder m' i) / 2 with hw
  have hVδ : ∑ i, δ i ^ 2 = D / 4 := by
    rw [hD, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hδ]; ring
  have hVnδ : ∑ i, (-δ) i ^ 2 = D / 4 := by
    rw [← hVδ]; refine Finset.sum_congr rfl (fun i _ => ?_); simp
  have hexp : -((∑ i, δ i ^ 2) / 2 + a * ∑ i, δ i ^ 2 + 1 / a) =
      -(D / 8 + a * D / 4 + 1 / a) := by rw [hVδ]; ring
  have hexp' : -((∑ i, (-δ) i ^ 2) / 2 + a * ∑ i, (-δ) i ^ 2 + 1 / a) =
      -(D / 8 + a * D / 4 + 1 / a) := by rw [hVnδ]; ring
  set E : Set (Fin n → ℝ) := {z | C.decoder (w + z) = m'} with hE
  have hEm : MeasurableSet E :=
    (C.measurable_decoder.comp (measurable_const_add w)) (measurableSet_singleton m')
  set B1 : Set (Fin n → ℝ) := {z | C.decoder (C.encoder m + z) = m'} with hB1
  have hB1m : MeasurableSet B1 :=
    (C.measurable_decoder.comp (measurable_const_add (C.encoder m))) (measurableSet_singleton m')
  set B2 : Set (Fin n → ℝ) := {z | C.decoder (C.encoder m' + z) ≠ m'} with hB2
  have hB2m : MeasurableSet B2 :=
    ((C.measurable_decoder.comp (measurable_const_add (C.encoder m')))
      (measurableSet_singleton m')).compl
  have h1 : (awgnBlockLaw n 1 δ).real B1 = (awgnNoise n 1).real E := by
    rw [blockLaw_real_eq δ hB1m]
    congr 1
    ext z
    simp only [Set.mem_preimage, hB1, hE, Set.mem_ofPred_eq]
    have : C.encoder m + (δ + z) = w + z := by
      funext i; simp only [Pi.add_apply, hδ, hw]; ring
    rw [this]
  have h2 : (awgnBlockLaw n 1 (-δ)).real B2 = (awgnNoise n 1).real Eᶜ := by
    rw [blockLaw_real_eq (-δ) hB2m]
    congr 1
    ext z
    simp only [Set.mem_preimage, hB2, hE, Set.mem_ofPred_eq, Set.mem_compl_iff]
    have : C.encoder m' + (-δ + z) = w + z := by
      funext i; simp only [Pi.add_apply, Pi.neg_apply, hδ, hw]; ring
    rw [this]
  have hsum : (awgnNoise n 1).real E + (awgnNoise n 1).real Eᶜ = 1 := by
    rw [probReal_compl_eq_one_sub hEm]; ring
  have he0 : 0 ≤ (awgnErrorProb C 1 m).toReal := ENNReal.toReal_nonneg
  have he0' : 0 ≤ (awgnErrorProb C 1 m').toReal := ENNReal.toReal_nonneg
  by_cases hcase : 1 / 2 ≤ (awgnNoise n 1).real E
  · have hb := noise_mass_ge_sharp δ hB1m (by rw [h1]; exact hcase) ha
    rw [hexp] at hb
    have hsub : B1 ⊆ {z | C.decoder (C.encoder m + z) ≠ m} := by
      intro z hz
      simp only [hB1, Set.mem_ofPred_eq] at hz
      simp only [Set.mem_ofPred_eq, hz]
      exact Ne.symm hmm
    have hmono : (awgnNoise n 1).real B1 ≤ (awgnErrorProb C 1 m).toReal := by
      unfold awgnErrorProb
      exact measureReal_mono hsub
    linarith
  · have hc2 : 1 / 2 ≤ (awgnNoise n 1).real Eᶜ := by push Not at hcase; linarith
    have hb := noise_mass_ge_sharp (-δ) hB2m (by rw [h2]; exact hc2) ha
    rw [hexp'] at hb
    have hmono : (awgnNoise n 1).real B2 = (awgnErrorProb C 1 m').toReal := by
      unfold awgnErrorProb
      rfl
    linarith

/-- `∑_{i,j ∈ S} (a_i - a_j)² = 2|S| ∑ a_i² - 2(∑ a_i)² ≤ 2|S| ∑ a_i²`. -/
lemma sum_sum_sq_sub_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (a j - a i) ^ 2 ≤ 2 * (S.card : ℝ) * ∑ i ∈ S, a i ^ 2 := by
  have hin : ∀ i ∈ S, ∑ j ∈ S, (a j - a i) ^ 2 =
      ∑ j ∈ S, a j ^ 2 - 2 * a i * ∑ j ∈ S, a j + (S.card : ℝ) * a i ^ 2 := by
    intro i _
    have h : ∀ j ∈ S, (a j - a i) ^ 2 = a j ^ 2 - 2 * a i * a j + a i ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  nlinarith [sq_nonneg (∑ j ∈ S, a j)]

/-- **Plotkin averaging.**  Among `K = |S| ≥ 2` vectors of squared norm `≤ Q`, some two distinct
    ones are at squared distance `D` with `(K - 1) D ≤ 2 K Q`. -/
lemma exists_close_pair {n M : ℕ} (x : Fin M → Fin n → ℝ) {Q : ℝ}
    (hx : ∀ m, ∑ c, x m c ^ 2 ≤ Q) (S : Finset (Fin M)) (hS : 2 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      ((S.card : ℝ) - 1) * ∑ c, (x j c - x i c) ^ 2 ≤ 2 * (S.card : ℝ) * Q := by
  set K : ℝ := (S.card : ℝ) with hK
  have hK2 : (2 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hS
  set D : Fin M → Fin M → ℝ := fun i j => ∑ c, (x j c - x i c) ^ 2 with hDdef
  have htot : ∑ i ∈ S, ∑ j ∈ S, D i j ≤ 2 * K * (K * Q) := by
    have h1 : ∑ i ∈ S, ∑ j ∈ S, D i j = ∑ c, ∑ i ∈ S, ∑ j ∈ S, (x j c - x i c) ^ 2 := by
      simp only [hDdef]
      calc ∑ i ∈ S, ∑ j ∈ S, ∑ c, (x j c - x i c) ^ 2
          = ∑ i ∈ S, ∑ c, ∑ j ∈ S, (x j c - x i c) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ c, ∑ i ∈ S, ∑ j ∈ S, (x j c - x i c) ^ 2 := Finset.sum_comm
    have h2 : ∑ c, ∑ i ∈ S, ∑ j ∈ S, (x j c - x i c) ^ 2 ≤
        ∑ c, 2 * K * ∑ i ∈ S, x i c ^ 2 :=
      Finset.sum_le_sum (fun c _ => sum_sum_sq_sub_le S (fun m => x m c))
    have h3 : ∑ c, 2 * K * ∑ i ∈ S, x i c ^ 2 = 2 * K * ∑ i ∈ S, ∑ c, x i c ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    have h4 : ∑ i ∈ S, ∑ c, x i c ^ 2 ≤ K * Q := by
      have := Finset.sum_le_sum (s := S) (fun i _ => hx i)
      rw [Finset.sum_const, nsmul_eq_mul] at this
      exact this
    have hK0 : 0 ≤ 2 * K := by linarith
    rw [h1]
    calc _ ≤ _ := h2
      _ = _ := h3
      _ ≤ 2 * K * (K * Q) := mul_le_mul_of_nonneg_left h4 hK0
  by_contra hne
  push Not at hne
  have hdiag : ∀ i, D i i = 0 := by intro i; simp [hDdef]
  have hrow : ∀ i ∈ S, (K - 1) * (2 * K * Q) < (K - 1) * ∑ j ∈ S, D i j := by
    intro i hi
    rw [← Finset.add_sum_erase S _ hi, hdiag, zero_add, Finset.mul_sum]
    have hne' : (S.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
    have hcard : ((S.erase i).card : ℝ) = K - 1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (by omega), hK, Nat.cast_one]
    have hlt := Finset.sum_lt_sum_of_nonempty hne' (f := fun _ => 2 * K * Q)
      (g := fun j => (K - 1) * D i j)
      (fun j hj => by
        have := hne i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
        simpa [hDdef] using this)
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlt
    linarith
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hrow
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  rw [← hK] at hsum
  have hK1 : 0 < K - 1 := by linarith
  nlinarith

/-- **Expurgation.**  If `p` is the average of nonnegative `e₁, …, e_M`, then the set of `m`
    with `e_m ≤ 2p` has `2|S| ≥ M + 1`. -/
lemma expurgate {M : ℕ} (hM : 1 ≤ M) (e : Fin M → ℝ) (he : ∀ m, 0 ≤ e m) :
    M + 1 ≤ 2 * (Finset.univ.filter (fun m => e m ≤ 2 * ((1 / (M : ℝ)) * ∑ m, e m))).card := by
  set p := (1 / (M : ℝ)) * ∑ m, e m with hp
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMp : (M : ℝ) * p = ∑ m, e m := by rw [hp]; field_simp
  set S := Finset.univ.filter (fun m => e m ≤ 2 * p) with hS
  set Sc := Finset.univ.filter (fun m => ¬ e m ≤ 2 * p) with hSc
  have hcard : S.card + Sc.card = M := by
    rw [hS, hSc, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  rcases Sc.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.card_empty] at hcard
    omega
  · have hlt := Finset.sum_lt_sum_of_nonempty hne (f := fun _ => 2 * p) (g := e)
      (fun m hm => by
        simp only [hSc, Finset.mem_filter] at hm
        push Not at hm
        exact hm.2)
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hle : ∑ m ∈ Sc, e m ≤ ∑ m, e m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun m _ _ => he m)
    have hp0 : 0 ≤ p := by
      rw [hp]; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun m _ => he m))
    have hpp : 0 < p := by
      rcases hp0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hcpos : (0 : ℝ) < Sc.card := by exact_mod_cast hne.card_pos
        rw [← h] at hlt hMp
        nlinarith
    have h2 : (Sc.card : ℝ) * (2 * p) < (M : ℝ) * p := by linarith
    have h3 : (2 * Sc.card : ℝ) < M := by nlinarith
    have h4 : 2 * Sc.card < M := by exact_mod_cast h3
    omega

/-- **Non-asymptotic zero-rate converse.**  Every AWGN code with `M ≥ 2` messages and power
    `∑ᵢ x(m)ᵢ² ≤ nP` (`P ≥ 0`) has, for every `a > 0`,
    `P_e ≥ (1/16) · exp(-(nP/4 + nP/(2(M-1)) + a·nP + 1/a))`. -/
theorem avgErrorProb_ge_sharp {n M : ℕ} {P : ℝ} (hP : 0 ≤ P) (hM : 2 ≤ M) (C : AwgnCode n M)
    (hpow : C.SatisfiesPower P) {a : ℝ} (ha : 0 < a) :
    (1 / 16) * Real.exp (-((n : ℝ) * P / 4 + (n : ℝ) * P / (2 * ((M : ℝ) - 1)) +
        a * ((n : ℝ) * P) + 1 / a)) ≤ (awgnAvgErrorProb C 1).toReal := by
  rw [awgnAvgErrorProb_toReal]
  set e : Fin M → ℝ := fun m => (awgnErrorProb C 1 m).toReal with he
  have he0 : ∀ m, 0 ≤ e m := fun m => ENNReal.toReal_nonneg
  set p := (1 / (M : ℝ)) * ∑ m, e m with hp
  set S := Finset.univ.filter (fun m => e m ≤ 2 * p) with hS
  have hSc : M + 1 ≤ 2 * S.card := expurgate (by omega) e he0
  have hS2 : 2 ≤ S.card := by omega
  set nP := (n : ℝ) * P with hnP
  have hnP0 : 0 ≤ nP := mul_nonneg (Nat.cast_nonneg n) hP
  obtain ⟨i, hi, j, hj, hij, hD⟩ := exists_close_pair C.encoder hpow S hS2
  set D := ∑ c, (C.encoder j c - C.encoder i c) ^ 2 with hDdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun c _ => sq_nonneg _)
  set K : ℝ := (S.card : ℝ) with hK
  have hK2 : (2 : ℝ) ≤ K := by rw [hK]; exact_mod_cast hS2
  have hMK : (M : ℝ) + 1 ≤ 2 * K := by rw [hK]; exact_mod_cast hSc
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  -- distance bounds
  have hD4 : D ≤ 4 * nP := by nlinarith
  have hDfine : D / 8 ≤ nP / 4 + nP / (2 * ((M : ℝ) - 1)) := by
    have hK1 : 0 < K - 1 := by linarith
    -- (K-1) D ≤ 2 K nP  ⇒  D ≤ 2nP + 2nP/(K-1) ≤ 2nP + 4nP/(M-1)
    have h1 : D ≤ 2 * nP + 2 * nP / (K - 1) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hK1]
      nlinarith
    have h2 : 2 * nP / (K - 1) ≤ 4 * nP / ((M : ℝ) - 1) := by
      rw [div_le_div_iff₀ hK1 hM1]
      nlinarith
    have h3 : 4 * nP / ((M : ℝ) - 1) / 8 = nP / (2 * ((M : ℝ) - 1)) := by
      field_simp; ring
    have h4 : (2 * nP + 4 * nP / ((M : ℝ) - 1)) / 8 = nP / 4 + nP / (2 * ((M : ℝ) - 1)) := by
      rw [add_div, h3]; ring
    calc D / 8 ≤ (2 * nP + 4 * nP / ((M : ℝ) - 1)) / 8 := by
          apply div_le_div_of_nonneg_right _ (by norm_num); linarith
      _ = _ := h4
  have hexpo : -(nP / 4 + nP / (2 * ((M : ℝ) - 1)) + a * nP + 1 / a) ≤
      -(D / 8 + a * D / 4 + 1 / a) := by nlinarith
  -- pair bound
  have hpair := errorProb_pair_ge C hij ha
  rw [← hDdef] at hpair
  have hei : e i ≤ 2 * p := (Finset.mem_filter.mp hi).2
  have hej : e j ≤ 2 * p := (Finset.mem_filter.mp hj).2
  have hmono := Real.exp_le_exp.mpr hexpo
  have hfin : (1 / 4) * Real.exp (-(nP / 4 + nP / (2 * ((M : ℝ) - 1)) + a * nP + 1 / a)) ≤
      4 * p := by
    have : e i + e j ≤ 4 * p := by linarith
    simp only [he] at this
    nlinarith
  linarith

/-- The same bound for the frozen minimum error probability `awgnMinError`. -/
theorem awgnMinError_ge_sharp {n M : ℕ} {P : ℝ} (hP : 0 ≤ P) (hM : 2 ≤ M) {a : ℝ}
    (ha : 0 < a) :
    ENNReal.ofReal ((1 / 16) * Real.exp (-((n : ℝ) * P / 4 + (n : ℝ) * P / (2 * ((M : ℝ) - 1)) +
        a * ((n : ℝ) * P) + 1 / a))) ≤ awgnMinError n M P := by
  refine le_sInf ?_
  rintro e ⟨C, hpow, rfl⟩
  rw [ENNReal.ofReal_le_iff_le_toReal (awgnAvgErrorProb_ne_top (by omega) C 1)]
  exact avgErrorProb_ge_sharp hP hM C hpow ha

/-- **Shannon's zero-rate converse on the frozen objects**: for every rate `R > 0` and power
    `P ≥ 0`, `awgnReliability R P ≤ P/4`.  Since `P/4 = E_ex(0, P)`, the frozen reliability
    function never exceeds the zero-rate value of the expurgated exponent. -/
theorem awgnReliability_le_quarter {R P : ℝ} (hR : 0 < R) (hP : 0 ≤ P) :
    awgnReliability R P ≤ ENNReal.ofReal (P / 4) := by
  refine sSup_le ?_
  rintro e ⟨E, hE0, rfl, hE⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  push Not at hlt
  set ε := (E - P / 4) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set a := ε / (4 * P + 1) with ha
  have hapos : 0 < a := by rw [ha]; positivity
  have haP : a * P ≤ ε / 4 := by
    rw [ha, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set B := P / (2 * R) + 1 / a + Real.log 16 with hB
  obtain ⟨N₀, hN₀pos, hN₀⟩ := hE ε hεpos
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (4 * B / (3 * ε))
  set n := max N₀ n₁ with hn
  have hnN₀ : N₀ ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := le_trans hN₀pos hnN₀
  have hn₁' : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_right N₀ n₁
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set M := Nat.ceil (Real.exp ((n : ℝ) * R)) with hMdef
  have hM2 : 2 ≤ M := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn1 hR
  -- `M - 1 ≥ e^{nR} - 1 ≥ nR`
  have hMnR : (n : ℝ) * R ≤ (M : ℝ) - 1 := by
    have h1 := Real.add_one_le_exp ((n : ℝ) * R)
    have h2 : Real.exp ((n : ℝ) * R) ≤ (M : ℝ) := Nat.le_ceil _
    linarith
  have hnR : 0 < (n : ℝ) * R := mul_pos hnpos hR
  have hterm : (n : ℝ) * P / (2 * ((M : ℝ) - 1)) ≤ P / (2 * R) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have hup := hN₀ n hnN₀
  have hlow := awgnMinError_ge_sharp (n := n) (M := M) hP hM2 hapos
  have hcomb := hlow.trans hup
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hcomb
  set X := (n : ℝ) * P / 4 + (n : ℝ) * P / (2 * ((M : ℝ) - 1)) + a * ((n : ℝ) * P) + 1 / a
    with hX
  have h16 : Real.exp (Real.log 16) = 16 := Real.exp_log (by norm_num)
  have hkey : Real.exp (-X - Real.log 16) ≤ Real.exp (-(n : ℝ) * (E - ε)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log 16), h16]
    linarith
  rw [Real.exp_le_exp] at hkey
  -- `-X - ln 16 ≤ -n(P/4 + ε)`  ⇒  `(3/4) n ε ≤ B`
  have hEε : E - ε = P / 4 + ε := by rw [hε]; ring
  rw [hEε] at hkey
  have haPn : a * ((n : ℝ) * P) ≤ (n : ℝ) * (ε / 4) := by nlinarith
  have hfinal : 3 * ε * (n : ℝ) ≤ 4 * B := by
    rw [hB]; nlinarith
  have hcontra : 4 * B < 3 * ε * (n : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ε)).mp (lt_of_lt_of_le hn₁ hn₁')
    linarith
  linarith

run_cmd do
  for result in #[``letterLLR_eq, ``memLp_letterLLR, ``variance_letterLLR, ``variance_blockLLR,
      ``memLp_blockLLR, ``integral_blockLLR, ``four_mul_le_sq, ``noise_mass_ge_sharp,
      ``blockLaw_real_eq, ``errorProb_pair_ge, ``sum_sum_sq_sub_le, ``exists_close_pair,
      ``expurgate, ``avgErrorProb_ge_sharp, ``awgnMinError_ge_sharp,
      ``awgnReliability_le_quarter] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnZeroRateConverse
