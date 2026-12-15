import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.EntropyInitializationDpi

/-! The binary entropy secant of the extrinsic posterior and the full initialization chain. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private theorem binaryEntropy_secant {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    1 - t ≤ binaryEntropy ((1 + t) / 2) := by
  have h := Real.strictConcave_binEntropy.concaveOn.2
    (show (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
  simp only [smul_eq_mul, Real.binEntropy_one, mul_zero, add_zero] at h
  rw [show (1 - t) * (1 / 2) + t * 1 = (1 + t) / 2 by ring, one_div, Real.binEntropy_two_inv] at h
  rw [InfoTheory.Known.binaryEntropy_eq_binEntropy (by linarith) (by linarith),
    le_div_iff₀ (Real.log_pos (by norm_num))]
  exact h

private theorem binaryEntropy_ge_one_sub_abs_bias {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    1 - |1 - 2 * q| ≤ binaryEntropy q := by
  have ht : |1 - 2 * q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := binaryEntropy_secant (abs_nonneg (1-2*q)) ht
  by_cases hp : q ≤ 1 / 2
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2*q),
      show (1 + (1 - 2*q)) / 2 = 1 - q by ring, ← InfoTheory.Known.binaryEntropy_symm q] at h
    simpa only [abs_of_nonneg (by linarith : 0 ≤ 1 - 2*q)] using h
  · rw [abs_of_nonpos (by linarith : 1 - 2*q ≤ 0), show (1 + -(1 - 2*q)) / 2 = q by ring] at h
    simpa only [abs_of_nonpos (by linarith : 1 - 2*q ≤ 0)] using h

private theorem condEntropy_bool_posterior {U : Type*} [Fintype U] (P : ProbDist (Bool × U)) :
    condEntropy P = ∑ u : U, P.snd.pmf u * binaryEntropy (P.pmf (true,u) / P.snd.pmf u) := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  let a := P.pmf (false,u)
  let b := P.pmf (true,u)
  let s := P.snd.pmf u
  let q := b / s
  have ha : 0 ≤ a := P.nonneg (false,u)
  have hb : 0 ≤ b := P.nonneg (true,u)
  have hs : s = a + b := by simp [s, a, b, ProbDist.snd, add_comm]
  have hs₀ : 0 ≤ s := P.snd.nonneg u
  simp only [Fintype.sum_bool]
  change negPLogP b + negPLogP a - negPLogP s = s * binaryEntropy q
  by_cases hz : s = 0
  · have ha₀ : a = 0 := by linarith
    have hb₀ : b = 0 := by linarith
    simp [hz, ha₀, hb₀, negPLogP_zero]
  · have hsp : 0 < s := lt_of_le_of_ne hs₀ (Ne.symm hz)
    have hq₀ : 0 ≤ q := div_nonneg hb hs₀
    have hq₁ : q ≤ 1 := (div_le_one hsp).mpr (by linarith)
    have hb' : b = s * q := by dsimp [q]; field_simp [hz]
    have ha' : a = s * (1 - q) := by rw [mul_sub, mul_one, ← hb']; linarith
    rw [ha', hb', negPLogP_mul hs₀ (sub_nonneg.mpr hq₁), negPLogP_mul hs₀ hq₀, binaryEntropy]
    ring

/-- Evaluate the posterior bias as the normalized complement of twice the
posterior probability of the one bit, on each positive observation atom. -/
theorem extrinsicPosteriorBias_eq_one_sub_bit_posterior {m r k : ℕ} (W : DMC Bool (Fin k))
    (z : PuncturedOutput m k) (h : 0 < extrinsicOutputMass (r := r) W z) :
    extrinsicPosteriorBias (r := r) W z =
      1 - 2 * ((originBitOutputPairLaw (r := r) W).pmf (true,z) / extrinsicOutputMass (r := r) W z) := by
  simp only [originBitOutputPairLaw_pmf, ite_true]
  rw [extrinsicPosteriorBias_eq_bit_masses]
  field_simp [h.ne']
  have hs := extrinsicOutputMass_eq_bits (r := r) W z
  linarith

private theorem sum_mean_abs_posterior {m r k : ℕ} (W : DMC Bool (Fin k)) :
    jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|) =
      ∑ z : PuncturedOutput m k, extrinsicOutputMass (r := r) W z * |extrinsicPosteriorBias (r := r) W z| := by
  classical
  let T := extrinsicPosteriorBias (m := m) (r := r) W
  have h := (jointExpectation_ambient W (fun (a : JointState m r k) => |T (punctureOutput a.2)|)).trans
    (jointAtom_expectation_eq_punctured W fun _ z => |T z|)
  change jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|) = _ at h
  rw [h, sum_comm]
  exact sum_congr rfl fun z _ => (sum_mul ..).symm

/-- The third link of Lemma 6, using the exact binary-posterior entropy
secant and averaging over the actual punctured observation. -/
theorem origin_bit_mutualInfo_le_mean_abs {m r k : ℕ} (W : DMC Bool (Fin k)) :
    mutualInfo (originBitOutputPairLaw (m := m) (r := r) W) ≤
      jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|) := by
  classical
  let P := originBitOutputPairLaw (m := m) (r := r) W
  let s (z : PuncturedOutput m k) := P.snd.pmf z
  let q (z : PuncturedOutput m k) := P.pmf (true,z) / s z
  let T := extrinsicPosteriorBias (m := m) (r := r) W
  have hF : shannonEntropy P.fst = 1 := by
    rw [show P.fst = ProbDist.uniform from originBitOutputPairLaw_fst_uniform W,
      InfoTheory.Known.shannonEntropy_uniform, Fintype.card_bool, Nat.cast_ofNat]
    exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hCond : (∑ z, (s z - s z * |T z|)) ≤ condEntropy P := by
    rw [condEntropy_bool_posterior]
    apply sum_le_sum
    intro z _
    have hs : s z = extrinsicOutputMass (r := r) W z := originBitOutputPairLaw_snd_pmf W z
    have hs₀ : 0 ≤ s z := P.snd.nonneg z
    change s z - s z * |T z| ≤ s z * binaryEntropy (q z)
    by_cases hz : s z = 0
    · simp [hz]
    · have hp : 0 < s z := lt_of_le_of_ne hs₀ (Ne.symm hz)
      have hq₀ : 0 ≤ q z := div_nonneg (P.nonneg (true,z)) hs₀
      have hq₁ : q z ≤ 1 := (div_le_one hp).mpr (by
        have hsum : s z = P.pmf (false,z) + P.pmf (true,z) := by simp [s, ProbDist.snd, add_comm]
        linarith [P.nonneg (false,z)])
      have hb : T z = 1 - 2 * q z := by
        simpa only [T, q, hs, P] using extrinsicPosteriorBias_eq_one_sub_bit_posterior W z (by rwa [← hs])
      rw [← mul_one_sub, hb]
      exact mul_le_mul_of_nonneg_left (binaryEntropy_ge_one_sub_abs_bias hq₀ hq₁) hs₀
  rw [sum_sub_distrib] at hCond
  have hMass : (∑ z, s z) = 1 := P.snd.sum_one
  rw [hMass] at hCond
  have hE : jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|) =
      ∑ z, s z * |T z| := by
    rw [sum_mean_abs_posterior]
    simp only [s, P, originBitOutputPairLaw_snd_pmf, T]
  change mutualInfo P ≤ _
  rw [hE]
  unfold mutualInfo condEntropy at *
  linarith only [hF, hCond]

/-- The two possible numerical signs of the origin bit. -/
abbrev OriginSignAlphabet := {s : ℝ // s = 1 ∨ s = -1}

private noncomputable def bitSignEquiv : Bool ≃ OriginSignAlphabet := by
  classical
  refine ⟨fun b => if b then ⟨-1, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩, fun s => decide (s.val = -1), ?_, ?_⟩
  · intro b
    cases b <;> norm_num
  · intro s
    apply Subtype.ext
    rcases s.property with hs | hs <;> norm_num [hs]

noncomputable instance : Fintype OriginSignAlphabet := Fintype.ofEquiv Bool bitSignEquiv

/-- The joint law of the paper's numerical sign and its punctured output. -/
noncomputable def originSignOutputPairLaw {m r k : ℕ} (W : DMC Bool (Fin k)) :
    ProbDist (OriginSignAlphabet × PuncturedOutput m k) :=
  (originBitOutputPairLaw (r := r) W).map (bitSignEquiv.prodCongr (Equiv.refl (PuncturedOutput m k)))

/-- Encoding the origin bit as its numerical sign preserves mutual information. -/
theorem originSignOutputPairLaw_mutualInfo_eq {m r k : ℕ} (W : DMC Bool (Fin k)) :
    mutualInfo (originSignOutputPairLaw (m := m) (r := r) W) = mutualInfo (originBitOutputPairLaw (m := m) (r := r) W) := by
  let P := originBitOutputPairLaw (m := m) (r := r) W
  let Q := originSignOutputPairLaw (m := m) (r := r) W
  have hF : Q.fst = P.fst.map bitSignEquiv := by
    unfold Q originSignOutputPairLaw P
    rw [rm_marginal_fst_eq_map, rm_marginal_fst_eq_map (originBitOutputPairLaw (m := m) (r := r) W), map_comp_eq, map_comp_eq]
    rfl
  have hS : Q.snd = P.snd := by
    unfold Q originSignOutputPairLaw P
    rw [rm_marginal_snd_eq_map, rm_marginal_snd_eq_map (originBitOutputPairLaw (m := m) (r := r) W), map_comp_eq]
    rfl
  change mutualInfo Q = mutualInfo P
  rw [mutualInfo, hF, hS, shannonEntropy_map_equiv]
  unfold Q originSignOutputPairLaw
  rw [shannonEntropy_map_equiv]
  rfl

/-- Lemma 6, the complete entropy initialization chain on the actual code
and channel distributions. -/
theorem reed_muller_entropy_initialization {m r k : ℕ} (W : DMC Bool (Fin k)) (_hr : r ≤ m) :
    W.mutualInfo ProbDist.uniform - binomialRate m r ≤ mutualInfo (originOutputPairLaw (m := m) (r := r) W) ∧
      mutualInfo (originOutputPairLaw (m := m) (r := r) W) ≤ mutualInfo (originSignOutputPairLaw (m := m) (r := r) W) ∧
      mutualInfo (originSignOutputPairLaw (m := m) (r := r) W) ≤
        jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|) ∧
      jointExpectation (m := m) (r := r) W (fun a => |extrinsicJointPosterior W a|) ≤
        Real.sqrt (extrinsicPosteriorSecondMoment (m := m) (r := r) W) :=
  ⟨origin_output_mutualInfo_ge_info_sub_rate W, by rw [originSignOutputPairLaw_mutualInfo_eq]; exact origin_output_mutualInfo_le_bit W,
    by rw [originSignOutputPairLaw_mutualInfo_eq]; exact origin_bit_mutualInfo_le_mean_abs W, mean_abs_extrinsic_posterior_le_sqrt W⟩

/-- The positive rate gap supplies the starting second moment used in phase one. -/
theorem reed_muller_secondMoment_ge_gap_sq {m r k : ℕ} (W : DMC Bool (Fin k)) (hr : r ≤ m)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hGap : Δ ≤ W.mutualInfo ProbDist.uniform - binomialRate m r) :
    Δ ^ 2 ≤ extrinsicPosteriorSecondMoment (m := m) (r := r) W := by
  rcases reed_muller_entropy_initialization W hr with ⟨h₁, h₂, h₃, h₄⟩
  have h := hGap.trans (h₁.trans (h₂.trans (h₃.trans h₄)))
  have hS := pow_le_pow_left₀ hΔ h 2
  have ha : 0 ≤ extrinsicPosteriorSecondMoment (m := m) (r := r) W := by
    unfold extrinsicPosteriorSecondMoment jointExpectation
    exact sum_nonneg fun z _ => mul_nonneg (jointAtom_nonneg W z.val) (sq_nonneg _)
  simpa only [Real.sq_sqrt ha] using hS

run_cmd do
  for result in #[``extrinsicPosteriorBias_eq_one_sub_bit_posterior, ``origin_bit_mutualInfo_le_mean_abs,
      ``originSignOutputPairLaw_mutualInfo_eq, ``reed_muller_entropy_initialization,
      ``reed_muller_secondMoment_ge_gap_sq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
