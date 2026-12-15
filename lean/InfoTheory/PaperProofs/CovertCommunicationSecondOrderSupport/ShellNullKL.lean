import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.BinaryApproximation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PermutationKey
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceMoments

/-! KL covertness for the unrestricted permutation key in Theorem 2(1). -/

open InfoTheory InfoTheory.Bridge Real Finset Filter

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z] {n w : ℕ}

private theorem dist_eq_of_pmf_eq {P Q : ProbDist Z} (he : P.pmf = Q.pmf) : P = Q := by
  cases P; cases Q; congr

/-- Averaging the coordinates of a product of identical rows recovers that row. -/
theorem coordinateAverage_iidDist (hn : 0 < n) (P : ProbDist Z) :
    coordinateAverage hn (iidDist P n) = P := by
  classical
  apply dist_eq_of_pmf_eq
  funext z
  let f (y : Z) : ℝ := if y = z then 1 else 0
  have h := coordinateAverage_expectation hn (iidDist P n) f
  conv_rhs at h =>
    enter [2, x]
    rw [mul_sum]
  rw [sum_comm] at h
  simp_rw [iidDist_sum_coord P f] at h
  apply mul_left_cancel₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  simpa [f, mul_ite, nsmul_eq_mul] using h

/-- The exact averaged marginal of the shell agrees with the sparse reference
row. This follows by counting the active positions after each permutation. -/
theorem binaryShell_marginal (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (hn : 0 < n) (hw : w ≤ n)
    (hs : ∀ z, |referenceScore (dmcRow W false) (fun _ : Unit => dmcRow W true)
      n (fun _ => w) z| ≤ 1/2) :
    coordinateAverage hn (binaryShell (dmcRow W false) (dmcRow W true) hw) =
      referenceMarginal (dmcRow W false) (fun _ : Unit => dmcRow W true) h₀ n (fun _ => w) hs := by
  obtain ⟨S, hS⟩ := powersetCard_nonempty.mpr (show w ≤ (univ : Finset (Fin n)).card by
    simpa using hw)
  let X : Unit → ShellWord n w := fun _ => ⟨S, hS⟩
  let keyLaw : ProbDist (Equiv.Perm (Fin n) × Unit) := ProbDist.uniform
  have hcount (a : Equiv.Perm (Fin n) × Unit) :
      (∑ i, if permutationKeyEncoder X a i then (1 : ℝ) else 0) = w := by
    let f (j : Fin n) : ℝ := if j ∈ S then 1 else 0
    simp only [permutationKeyEncoder, X, decide_eq_true_eq]
    refine (Equiv.sum_comp a.1.symm f).trans ?_
    simp [f, (mem_powersetCard.mp hS).2]
  have hweight : averageActiveWeight keyLaw (permutationKeyEncoder X) = w := by
    simp_rw [averageActiveWeight, hcount, ← sum_mul, keyLaw.sum_one, one_mul]
  apply dist_eq_of_pmf_eq
  funext z
  rw [← permutationKey_warden W hw X, codebookWarden_marginal hn W keyLaw, hweight]
  simp [referenceMarginal, referenceScore, dmcRow]
  field_simp [(h₀ z).ne', (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']

/-- Exact divergence decomposition for the uniform shell and its product
reference, together with nonnegativity of the correction. -/
theorem binaryShell_kl_split (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (hn : 0 < n) (hw : w ≤ n)
    (hs : ∀ z, |referenceScore (dmcRow W false) (fun _ : Unit => dmcRow W true)
      n (fun _ => w) z| ≤ 1/2) :
    let N := iidDist (dmcRow W false) n
    let F := binaryShell (dmcRow W false) (dmcRow W true) hw
    let G := iidDist (referenceMarginal (dmcRow W false) (fun _ : Unit => dmcRow W true)
      h₀ n (fun _ => w) hs) n
    klNats F N = klNats G N + klNats F G ∧ 0 ≤ klNats F G := by
  intro N F G
  let P := referenceMarginal (dmcRow W false) (fun _ : Unit => dmcRow W true) h₀ n
    (fun _ => w) hs
  have hF : coordinateAverage hn F = P := binaryShell_marginal W h₀ hn hw hs
  have hG : coordinateAverage hn G = P := coordinateAverage_iidDist hn P
  have hproduct : klNats G N = n * klNats P (dmcRow W false) := by
    have h := marginalShiftKL hn G (dmcRow W false) h₀
    dsimp only at h
    rw [hG, show iidDist P n = G from rfl] at h
    simpa only [klNats, Known.klDivergence_self, mul_zero, add_zero] using h
  have hsplit : klNats F N = klNats G N + klNats F G := by
    rw [hproduct]
    simpa only [hF] using marginalShiftKL hn F (dmcRow W false) h₀
  have hle : klNats G N ≤ klNats F N := by
    rw [hproduct]
    simpa only [hF] using marginalShiftKL_lower_bound hn F (dmcRow W false) h₀
  exact ⟨hsplit, by linarith only [hle, hsplit]⟩

/-- Uniform two-sided KL estimate for the permutation-key output law in
Theorem 2(1). No central limit theorem is needed for this metric. -/
theorem binaryShell_kl_null_uniform (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false)) {C : ℝ} (hC : 0 < C) :
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, ∀ hw : w ≤ n, (w : ℝ) ≤ C * √n →
      |klNats (binaryShell (dmcRow W false) (dmcRow W true) hw) (iidDist (dmcRow W false) n) -
        (w : ℝ)^2 * chiSqDivergence (dmcRow W true) (dmcRow W false) / (2*n)| ≤ L / √n := by
  let Q₀ := dmcRow W false
  let Q₁ := dmcRow W true
  obtain ⟨K, hK, N, hN⟩ := referenceKL_uniform Q₀ (fun _ : Unit => Q₁) h₀ hC
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
    binary_shell_kl_sharp Q₀ Q₁ h₀ hC (by norm_num : (0 : ℝ) < 1/2)] with n hn hn' hsharp
  intro w hw hCw
  obtain ⟨hs, hupper⟩ := hsharp w hw hCw
  obtain ⟨_, href⟩ := hN n hn (fun _ => w) (by simpa using hCw)
  have hr : referenceRadius Q₀ (fun _ : Unit => Q₁) n (fun _ => w) =
      (w : ℝ) * √(chiSqDivergence Q₁ Q₀ / n) := by
    simpa [referenceRadius, Fin.sum_univ_one] using referenceRadius_binary Q₀ Q₁ h₀ n w
  rw [hr, mul_pow, Real.sq_sqrt (div_nonneg hχ.le (Nat.cast_nonneg n)),
    show (w : ℝ)^2 * (chiSqDivergence Q₁ Q₀ / n) / 2 =
      (w : ℝ)^2 * chiSqDivergence Q₁ Q₀ / (2*n) by ring] at href
  have herror := hupper.1.trans hupper.2
  rw [show (-1 + 1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
    ← Real.sqrt_eq_rpow, ← one_div] at herror
  obtain ⟨he, hpos⟩ := binaryShell_kl_split W h₀ hn' hw hs
  rw [he, add_div]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp href).1, (abs_le.mp href).2, herror, hpos]

/-- Upper bound used to pick the weight with a constant backoff. -/
theorem binaryShell_kl_null_le (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false)) {C : ℝ} (hC : 0 < C) :
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, ∀ hw : w ≤ n, (w : ℝ) ≤ C * √n →
      klNats (binaryShell (dmcRow W false) (dmcRow W true) hw) (iidDist (dmcRow W false) n) ≤
        (w : ℝ)^2 * chiSqDivergence (dmcRow W true) (dmcRow W false) / (2*n) + L / √n := by
  obtain ⟨L, hL, h⟩ := binaryShell_kl_null_uniform W h₀ hχ hC
  refine ⟨L, hL, ?_⟩
  filter_upwards [h] with n hn w hw hc
  linarith only [(abs_le.mp (hn w hw hc)).2]

run_cmd do
  for result in #[``coordinateAverage_iidDist, ``binaryShell_marginal, ``binaryShell_kl_split,
      ``binaryShell_kl_null_uniform, ``binaryShell_kl_null_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
