import InfoTheory.Solutions.QuantumReverseShannonNonCatalyticSupport.ProductInputs

/-! The frozen convex roof on pure states. -/

open scoped BigOperators Matrix
open InfoTheory.Bridge
open InfoTheory.Problems.QuantumReverseShannonNonCatalytic

namespace InfoTheory.Solutions.QuantumReverseShannonNonCatalyticSupport

/-- Evaluate the quadratic form of a rank-one projector on the conjugate of a row vector. -/
private theorem projector_expectation {d : ℕ} (u w : Fin d → ℂ) :
    (w ⬝ᵥ (Matrix.of fun i j => u i * star (u j)) *ᵥ star w).re =
      ‖w ⬝ᵥ u‖ ^ 2 := by
  have hm : (Matrix.of fun i j => u i * star (u j)) *ᵥ star w = (star u ⬝ᵥ star w) • u := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change u i * star (u j) * star (w j) = (star (u j) * star (w j)) * u i
    ring
  rw [hm, dotProduct_smul, Matrix.star_dotProduct_star, smul_eq_mul, Complex.star_def,
    mul_comm ((starRingEnd ℂ) (w ⬝ᵥ u)), Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Every positive-weight component in a pure-state ensemble of a pure state
has the same projector. -/
theorem pureState_ensemble_component {d m : ℕ}
    (x : Fin d → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1)
    (P : ProbDist (Fin m)) (ψ : Fin m → Fin d → ℂ)
    (hψ : ∀ k, ∑ i, ‖ψ k i‖ ^ 2 = 1)
    (hensemble : (pureState x hx).mat = ∑ k, (P.pmf k : ℂ) • (pureState (ψ k) (hψ k)).mat)
    (k : Fin m) (hk : 0 < P.pmf k) :
    (pureState (ψ k) (hψ k)).mat = (pureState x hx).mat := by
  classical
  have horth (w : Fin d → ℂ) (hw : w ⬝ᵥ x = 0) : w ⬝ᵥ ψ k = 0 := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (w ⬝ᵥ M *ᵥ star w).re) hensemble
    change (w ⬝ᵥ (Matrix.of fun i j => x i * star (x j)) *ᵥ star w).re =
      (w ⬝ᵥ (∑ l, (P.pmf l : ℂ) • Matrix.of (fun i j => ψ l i * star (ψ l j))) *ᵥ star w).re at h
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, projector_expectation, hw,
      norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (P.nonneg l) (sq_nonneg ‖w ⬝ᵥ ψ l‖))).mp h.symm k (Finset.mem_univ _)
    have hn := (mul_eq_zero.mp hz).resolve_left hk.ne'
    exact norm_eq_zero.mp (by nlinarith)
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! hall
    simp [hall] at hx
  let c := ψ k j / x j
  have hc (i : Fin d) : ψ k i = c * x i := by
    have h := horth (Pi.single i (x j) - Pi.single j (x i)) (by
      rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm (x j), sub_self])
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, sub_eq_zero] at h
    dsimp [c]
    field_simp [hj]
    linear_combination h
  have hp : (pureState (ψ k) (hψ k)).mat =
      (c * star c) • (pureState x hx).mat := by
    ext i l
    change ψ k i * star (ψ k l) = (c * star c) * (x i * star (x l))
    rw [hc i, hc l, star_mul']
    ring
  have ht := congrArg Matrix.trace hp
  rw [Matrix.trace_smul, (pureState (ψ k) (hψ k)).trace_one, (pureState x hx).trace_one,
    smul_eq_mul, mul_one] at ht
  rw [hp, ← ht, one_smul]

/-- The convex roof agrees with reduced entropy on every bipartite pure state. -/
theorem formation_pureState {a b : ℕ} (ψ : Fin (a * b) → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    entanglementOfFormation (pureState ψ hψ).mat =
      matEntropy (@partialTraceB a b (pureState ψ hψ).mat) := by
  let H := matEntropy (@partialTraceB a b (pureState ψ hψ).mat)
  let vals : Set ℝ := {r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m))
    (φ : Fin m → Fin (a * b) → ℂ), (∀ k, ∑ i, ‖φ k i‖ ^ 2 = 1) ∧
    ((pureState ψ hψ).mat =
      ∑ k : Fin m, (P.pmf k : ℂ) • Matrix.of (fun i j => φ k i * star (φ k j))) ∧
    r = ∑ k : Fin m, P.pmf k *
      matEntropy (@partialTraceB a b (Matrix.of (fun i j => φ k i * star (φ k j))))}
  change sInf vals = H
  have hv : H ∈ vals := by
    let P : ProbDist (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    exact ⟨1, P, fun _ => ψ, fun _ => hψ, by simp [P, pureState], by simp [P, H, pureState]⟩
  have hall : ∀ r ∈ vals, r = H := by
    rintro r ⟨m, P, φ, hφ, hmat, rfl⟩
    calc
      _ = ∑ k : Fin m, P.pmf k * H := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 0 < P.pmf k
        · change P.pmf k * matEntropy (@partialTraceB a b (pureState (φ k) (hφ k)).mat) = _
          rw [pureState_ensemble_component ψ hψ P φ hφ hmat k hk]
        · simp [le_antisymm (le_of_not_gt hk) (P.nonneg k)]
      _ = H := by rw [← Finset.sum_mul, P.sum_one, one_mul]
  exact le_antisymm (csInf_le ⟨H, fun r hr => (hall r hr).ge⟩ hv)
    (le_csInf ⟨H, hv⟩ fun r hr => (hall r hr).ge)

private noncomputable def bellAmp (d : ℕ) (i : Fin (d * d)) : ℂ :=
  if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2
  then ((Real.sqrt (d : ℝ))⁻¹ : ℝ) else 0

private theorem bellAmp_normalized (d : ℕ) (hd : 0 < d) :
    ∑ i, ‖bellAmp d i‖ ^ 2 = 1 := by
  classical
  rw [← (finProdFinEquiv (m := d) (n := d)).sum_comp]
  simp only [bellAmp, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hcoeff : ‖(((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (d : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, if i = j then (d : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact hcoeff
      · simp
    _ = 1 := by simp [mul_inv_cancel₀ hd']

private noncomputable def bellInput (d : ℕ) (hd : 0 < d) : DensityMatrix (d * d) :=
  pureState (bellAmp d) (bellAmp_normalized d hd)

private theorem partialTraceB_bellInput (d : ℕ) (hd : 0 < d) :
    @partialTraceB d d (bellInput d hd).mat = (maxMixedState d hd).mat := by
  classical
  have hentry (i j : Fin d) : bellAmp d (finProdFinEquiv (i, j)) =
      if i = j then (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by simp [bellAmp]
  have hcoeff : (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
      star (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, inv_pow,
      Real.sq_sqrt (by positivity), one_div]
  ext i j
  rw [show (@partialTraceB d d (bellInput d hd).mat) i j =
      ∑ k : Fin d, bellAmp d (finProdFinEquiv (i, k)) *
        star (bellAmp d (finProdFinEquiv (j, k))) by
    simp only [partialTraceB, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he (u : Fin d) : finProdFinEquiv (u, k) =
        ⟨u.val * d + k.val, by
          calc
            u.val * d + k.val < u.val * d + d := Nat.add_lt_add_left k.isLt _
            _ = (u.val + 1) * d := by ring
            _ ≤ d * d := Nat.mul_le_mul_right d u.isLt⟩ := by
      apply Fin.ext
      simp only [finProdFinEquiv_apply_val]
      ring
    rw [he i, he j]
    rfl]
  by_cases hij : i = j
  · subst j
    simp_rw [hentry]
    rw [Finset.sum_eq_single i]
    · simpa only [ite_true, maxMixedState, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] using hcoeff
    · intro k _ hki
      simp [Ne.symm hki]
    · simp
  · simp only [maxMixedState, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst k
      simp [hentry, Ne.symm hij]
    · simp [hentry, hik]

private theorem formation_bellInput (d : ℕ) (hd : 0 < d) :
    entanglementOfFormation (bellInput d hd).mat = log2 d := by
  rw [show entanglementOfFormation (bellInput d hd).mat =
      matEntropy (@partialTraceB d d (bellInput d hd).mat) from
    formation_pureState (bellAmp d) (bellAmp_normalized d hd)]
  rw [partialTraceB_bellInput, matEntropy_eq_vonNeumannEntropy, vonNeumannEntropy_maxMixed]

private theorem powerApply_identity (n : ℕ) (ρ : Matrix (Fin (2 ^ n * 2 ^ n))
    (Fin (2 ^ n * 2 ^ n)) ℂ) :
    idTensorPowerApply (2 ^ n) (idQuantumChannel 2) n ρ = ρ := by
  change (∑ _ : Fin n → Fin 1,
    kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (kronPowerMat n (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))) * ρ *
    (kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (kronPowerMat n (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))))ᴴ) = ρ
  simp [InfoTheory.Known.Certificates.QuantumCapacitySingleLetter.kronPowerMat_one, kronMat_one]

/-- Every block of the qubit identity channel has exactly one bit of formation per use. -/
theorem blockEF_identity (n : ℕ) : blockEF (idQuantumChannel 2) n = (n : ℝ) := by
  let d := 2 ^ n
  have hd : 0 < d := by dsimp [d]; positivity
  have hlog : log2 (d : ℝ) = (n : ℝ) := by
    simp only [d, Nat.cast_pow, Nat.cast_ofNat, log2, Real.log_pow]
    exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hw : (n : ℝ) ∈ {e : ℝ | ∃ ρ : DensityMatrix (d * d),
      e = entanglementOfFormation (idTensorPowerApply d (idQuantumChannel 2) n ρ.mat)} := by
    refine ⟨bellInput d hd, ?_⟩
    rw [show idTensorPowerApply d (idQuantumChannel 2) n (bellInput d hd).mat =
      (bellInput d hd).mat from powerApply_identity n _]
    exact hlog.symm.trans (formation_bellInput d hd).symm
  unfold blockEF
  have hu : ∀ e ∈ {e : ℝ | ∃ ρ : DensityMatrix (d * d),
      e = entanglementOfFormation (idTensorPowerApply d (idQuantumChannel 2) n ρ.mat)},
      e ≤ (n : ℝ) := by
    rintro e ⟨ρ, rfl⟩
    exact (formation_le_log2 hd _).trans_eq hlog
  exact le_antisymm (csSup_le ⟨_, hw⟩ hu) (le_csSup ⟨n, hu⟩ hw)

/-- The qubit identity channel saturates both frozen entanglement costs at one bit. -/
theorem identity_cost_and_formation :
    channelEntanglementCost (idQuantumChannel 2) = 1 ∧
      channelEF (idQuantumChannel 2) = 1 := by
  constructor
  · unfold channelEntanglementCost
    have he : {r : ℝ | ∃ (n : ℕ), 0 < n ∧
        r = blockEF (idQuantumChannel 2) n / (n : ℝ)} = {1} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, blockEF_identity]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact div_self (by exact_mod_cast hn.ne')
      · rintro rfl
        exact ⟨1, Nat.one_pos, by norm_num⟩
    change sInf {r : ℝ | ∃ (n : ℕ), 0 < n ∧
        r = blockEF (idQuantumChannel 2) n / (n : ℝ)} = 1
    rw [he, csInf_singleton]
  · rw [← blockEF_one, blockEF_identity, Nat.cast_one]

run_cmd
  for decl in [``pureState_ensemble_component, ``formation_pureState, ``blockEF_identity,
      ``identity_cost_and_formation] do
    let extra := (← Lean.collectAxioms decl).filter
      (fun ax => ax ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl}: {extra}"

end InfoTheory.Solutions.QuantumReverseShannonNonCatalyticSupport
