import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.InverseMoment
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellMoments
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellSeries
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingBounds

/-! The binary constant-composition estimates on the actual output laws. -/

open InfoTheory InfoTheory.Bridge Real Finset Filter

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z] {n w : ℕ} {C : ℝ}

private theorem chi_nonneg (P Q : ProbDist Z) : 0 ≤ chiSqDivergence P Q :=
  sum_nonneg fun z _ => by split <;> first | exact le_rfl | exact div_nonneg (sq_nonneg _) (Q.nonneg z)

private theorem product_pos {P : ProbDist Z} (hp : ∀ z, 0 < P.pmf z) (x : Fin n → Z) :
    0 < (iidDist P n).pmf x := Finset.prod_pos (s := Finset.univ) fun i _ => hp (x i)

/-- Uniform finite estimates of Lemma 1(1), binary alphabet. -/
theorem binary_shell_l2 (Q₀ Q₁ : ProbDist Z) (h₀ : ∀ z, 0 < Q₀.pmf z)
    (hn : 0 < n) (hw : w ≤ n) (hc : (w : ℝ) ≤ C * √n)
    (hs : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1/2) :
    let N := iidDist Q₀ n
    let F := binaryShell Q₀ Q₁ hw
    let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) h₀ n (fun _ => w) hs) n
    let f := fun x => F.pmf x / N.pmf x
    let g := fun x => G.pmf x / N.pmf x
    let χ := chiSqDivergence Q₁ Q₀
    let d := nullNorm N (fun x => f x - g x)
    d^2 ≤ (4 * χ^2 * exp (4*χ*C^2)) * ((w:ℝ)/n)^2 ∧
    nullNorm N f + nullNorm N g ≤ 2 * √(exp (χ*C^2)) ∧
    finiteTV F.pmf G.pmf ≤ d / 2 := by
  intro N F G f g χ d
  have hχ := chi_nonneg Q₁ Q₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  rw [mul_pow, Real.sq_sqrt hn'.le] at hsq
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq
    (show w ≤ (univ : Finset (Fin n)).card by simpa)
  refine ⟨?_, ?_, finiteTV_le_half_l2_density F G N (product_pos h₀)⟩
  · unfold d nullNorm
    rw [Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (N.nonneg i) (sq_nonneg _))]
    exact (binaryShell_l2_identity Q₀ Q₁ h₀ hw hs S hS).trans_le (shellSeries_le hn S hS hχ hc)
  · rw [two_mul]
    apply add_le_add <;> apply Real.sqrt_le_sqrt
    · refine (binaryShell_secondMoment Q₀ Q₁ h₀ hw).trans_le ?_
      have hcard : 0 < ((binarySupports n w).card : ℝ) := by
        rw [binarySupports_card]
        exact_mod_cast Nat.choose_pos hw
      unfold shellMean
      rw [div_le_iff₀ hcard, mul_comm (exp _), ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro U hU
      have hu : U.card = w := (mem_powersetCard.mp hU).2
      refine (shellOverlap_mgf_le hn U hu (by linarith : (1:ℝ) ≤ 1+χ)).trans ?_
      rw [add_sub_cancel_left]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((div_le_iff₀ hn').mpr hsq) hχ)
    · refine (binaryReference_secondMoment Q₀ Q₁ h₀ hs).trans_le ?_
      have hle : (n:ℝ)*((w:ℝ)/n)^2 ≤ C^2 := by
        field_simp; linarith
      have hp : 0 ≤ χ * ((w:ℝ)/n)^2 := mul_nonneg hχ (sq_nonneg _)
      rw [add_comm]
      refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) n).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hχ)


private theorem inverse_uniform (Q₀ Q₁ : ProbDist Z) (h₀ : ∀ z, 0 < Q₀.pmf z)
    (hC : 0 < C) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, (w:ℝ) ≤ C * √n →
      ∀ hs : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1/2,
      inverseMoment (iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) h₀ n (fun _ => w) hs) n)
        (iidDist Q₀ n) t ≤ K := by
  let B := 1 + ∑ z, |Q₁.pmf z/Q₀.pmf z - 1|
  have hb : 0 < B := by unfold B; positivity
  let A := C*B
  have ha : 0 < A := mul_pos hC hb
  refine ⟨exp ((2*t+4*t^2)*A^2), exp_pos _, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((2*t*A)^2))]
    with n hn
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (sq_nonneg _) hn
  have hr := sqrt_pos.mpr hn'
  have hr2 := Real.sq_sqrt hn'.le
  intro w hw hs
  have he (z) : |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ A/√n := by
    have h : |Q₁.pmf z/Q₀.pmf z - 1| ≤ B := by
      exact (single_le_sum (fun x _ => abs_nonneg (Q₁.pmf x/Q₀.pmf x - 1))
        (mem_univ z)).trans (le_add_of_nonneg_left zero_le_one)
    simp only [referenceScore, Fintype.sum_unique, abs_div, abs_mul,
      abs_of_nonneg hn'.le, abs_of_nonneg (Nat.cast_nonneg w : (0:ℝ) ≤ w)]
    refine (div_le_div_of_nonneg_right (mul_le_mul hw h (abs_nonneg _) (by positivity))
      hn'.le).trans_eq ?_
    unfold A
    field_simp
    exact hr2
  have hte : 2*t*(A/√n) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hr]
    exact (lt_sqrt_of_sq_lt hn).le
  refine (reference_inverseMoment Q₀ _ h₀ n _ hs he ht hte).trans_eq ?_
  rw [div_pow, hr2]
  congr 1
  field_simp


private theorem absorb_constant (R S : ℝ) (hS : 0 ≤ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (ε/2 * log n) * (R/n) + S / n ≤ (n:ℝ)^(-1+ε) := by
  have hlim : Tendsto (fun n : ℕ => (n:ℝ) ^ (ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (R+S)), eventually_ge_atTop 1] with n h hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 1 ≤ (n:ℝ) ^ (ε/2) := one_le_rpow (by exact_mod_cast hn) (by positivity)
  change R+S ≤ (n:ℝ) ^ (ε/2) at h
  rw [mul_comm (ε/2), ← rpow_def_of_pos hn']
  have he : (n:ℝ)^(-1+ε) = ((n:ℝ)^(ε/2))^2/n := by
    rw [← Real.rpow_mul_natCast hn'.le, div_eq_mul_inv, ← rpow_neg_one,
      ← rpow_add hn']
    congr 1; push_cast; ring
  rw [he, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hn'.le
  nlinarith only [mul_le_mul_of_nonneg_left h (zero_le_one.trans hl),
    le_mul_of_one_le_left hS hl]


/-- Lemma 1(3), sharper KL and chi-square bounds. For each positive ε,
the n^(-1+ε) bound is uniform over the whole sparse weight range. -/
theorem binary_shell_kl_sharp (Q₀ Q₁ : ProbDist Z) (h₀ : ∀ z, 0 < Q₀.pmf z)
    (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, ∀ hw : w ≤ n, (w:ℝ) ≤ C * √n →
      ∃ hs : ∀ z, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z| ≤ 1/2,
        let N := iidDist Q₀ n
        let F := binaryShell Q₀ Q₁ hw
        let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) h₀ n (fun _ => w) hs) n
        klNats F G ≤ shellChiSq F G N ∧ shellChiSq F G N ≤ (n:ℝ)^(-1+ε) := by
  let t := 2/ε
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨K,hK,hM⟩ := inverse_uniform Q₀ Q₁ h₀ hC ht.le
  obtain ⟨L,hL,n₀,hL'⟩ := binaryShell_ratio_uniform Q₀ Q₁ h₀ hC
  let χ := chiSqDivergence Q₁ Q₀
  let R := 4*χ^2 * exp (4*χ*C^2)
  have hR : 0 ≤ R := by unfold R; positivity
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1, hM,
    absorb_constant (R*C^2) ((L+1)^2*K) (by positivity) hε] with n hn hn1 hK' hA
  intro w hw hc
  obtain ⟨hs,hc'⟩ := hL' n hn w hw hc
  refine ⟨hs, ?_⟩
  intro N F G
  have hp : ∀ z, 0 < G.pmf z := product_pos fun z => mul_pos (h₀ z)
    (show 0 < 1+referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) z by
      linarith [(abs_le.mp (hs z)).1])
  have hN : ∀ z, 0 < N.pmf z := product_pos h₀
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  let u := ε/2 * log n
  have hu := mul_nonneg (half_pos hε).le (log_nonneg hn')
  have he : exp (-t*u) = (n:ℝ)⁻¹ := by
    rw [show -t*u = -log n by unfold t u; field_simp, exp_neg, exp_log hn0]
  have hd : ((w:ℝ)/n)^2 ≤ C^2/n := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
    rw [mul_pow, Real.sq_sqrt hn0.le] at h
    field_simp; linarith
  refine ⟨kl_le_shellChiSq F G N hp hN,
    (shellChiSq_threshold F G N hp hN hc' ht.le hu).trans (le_trans ?_ hA)⟩
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [mul_div_assoc]
    exact (binary_shell_l2 Q₀ Q₁ h₀ hn1 hw hc hs).1.trans (mul_le_mul_of_nonneg_left hd hR)
  · rw [he, mul_right_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hK' w hc hs) (sq_nonneg _)) hn0.le


run_cmd do
  for result in #[``binary_shell_l2, ``binary_shell_kl_sharp] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
