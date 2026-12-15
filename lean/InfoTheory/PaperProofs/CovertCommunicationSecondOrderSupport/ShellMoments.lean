import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellRatio
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellOverlap
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceMoments

/-! Second moments of the binary shell and sparse product densities under
the innocent product. Coordinatewise linear tilts cover both the fixed-word
likelihoods and the reference likelihood. -/

open Finset
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z : Type*} [Fintype Z] {n w : ℕ}

private def shellTilt (Q₀ Q₁ : ProbDist Z) (a : Fin n → ℝ) (z : Fin n → Z) : ℝ :=
  ∏ i, (1 + a i * (Q₁.pmf (z i) / Q₀.pmf (z i) - 1))

private def supportMask (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 1 else 0

private theorem shellTilt_inner (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ x, 0 < Q₀.pmf x)
    (a b : Fin n → ℝ) :
    finiteMean (iidDist Q₀ n) (fun z => shellTilt Q₀ Q₁ a z * shellTilt Q₀ Q₁ b z) =
      ∏ i, (1 + chiSqDivergence Q₁ Q₀ * a i * b i) := by
  let u (x : Z) := Q₁.pmf x / Q₀.pmf x - 1
  have hχ : (∑ x, Q₀.pmf x * (u x)^2) = chiSqDivergence Q₁ Q₀ := by
    unfold chiSqDivergence
    refine sum_congr rfl fun x _ => ?_
    rw [ite_eq_right (not_le.mpr (hQ₀ x))]
    dsimp [u]
    field_simp [(hQ₀ x).ne']
  have hu : (∑ x, Q₀.pmf x * u x) = 0 := by
    have he (x : Z) : Q₀.pmf x * u x = Q₁.pmf x - Q₀.pmf x := by
      dsimp [u]
      field_simp [(hQ₀ x).ne']
    simp_rw [he, sum_sub_distrib, Q₀.sum_one, Q₁.sum_one, sub_self]
  let F (i : Fin n) (x : Z) := Q₀.pmf x * ((1 + a i * u x) * (1 + b i * u x))
  have hi (i : Fin n) : (∑ x, F i x) = 1 + chiSqDivergence Q₁ Q₀ * a i * b i := by
    have he (x : Z) : F i x = Q₀.pmf x + Q₀.pmf x * u x * (a i + b i)
        + Q₀.pmf x * (u x)^2 * a i * b i := by dsimp [F]; ring
    simp_rw [he, sum_add_distrib, ← sum_mul, Q₀.sum_one, hu, hχ, zero_mul, add_zero]
  calc
    _ = ∑ z : Fin n → Z, ∏ i, F i (z i) := by
      refine sum_congr rfl fun z _ => ?_
      simp only [F, prod_mul_distrib]
      rfl
    _ = _ := by rw [← Fintype.prod_sum F]; exact prod_congr rfl fun i _ => hi i

private theorem shellTilt_shell (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ x, 0 < Q₀.pmf x)
    (hw : w ≤ n) (z : Fin n → Z) :
    (binaryShell Q₀ Q₁ hw).pmf z / (iidDist Q₀ n).pmf z =
      shellMean w (fun S => shellTilt Q₀ Q₁ (supportMask S) z) := by
  rw [binaryShell_density Q₀ Q₁ hQ₀, shellMean, binarySupports_card]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_ite_mem_eq S]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [supportMask, hi]

private theorem shellTilt_ref (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ x, 0 < Q₀.pmf x)
    (hs : ∀ x, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) x| ≤ 1/2)
    (z : Fin n → Z) :
    (iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n).pmf z /
      (iidDist Q₀ n).pmf z = shellTilt Q₀ Q₁ (fun _ => (w : ℝ) / n) z := by
  unfold iidDist shellTilt
  dsimp only
  rw [← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [referenceMarginal, referenceScore, Fintype.sum_unique,
    mul_div_cancel_left₀ _ (hQ₀ (z i)).ne']
  ring

private theorem mean_shell_mul (N : ProbDist Z) (f : Finset (Fin n) → Z → ℝ)
    (g : Z → ℝ) (w : ℕ) :
    finiteMean N (fun z => shellMean w (fun S => f S z) * g z) =
      shellMean w (fun S => finiteMean N (fun z => f S z * g z)) := by
  unfold finiteMean shellMean
  simp_rw [div_mul_eq_mul_div, ← mul_div_assoc, ← sum_div, sum_mul, mul_sum]
  rw [sum_comm]

/-- The reference likelihood's second moment under the innocent product. -/
theorem binaryReference_secondMoment (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ x, 0 < Q₀.pmf x)
    (hs : ∀ x, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) x| ≤ 1/2) :
    let N := iidDist Q₀ n
    let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n
    finiteMean N (fun z => (G.pmf z / N.pmf z)^2) =
      (1 + chiSqDivergence Q₁ Q₀ * ((w : ℝ) / n)^2)^n := by
  dsimp only
  simp_rw [shellTilt_ref Q₀ Q₁ hQ₀ hs, sq]
  rw [shellTilt_inner Q₀ Q₁ hQ₀, prod_const, card_univ, Fintype.card_fin, mul_assoc]

private theorem shellMean_const_of_mem (hw : w ≤ n) (f : Finset (Fin n) → ℝ)
    (c : ℝ) (hf : ∀ S, S.card = w → f S = c) : shellMean w f = c := by
  have h : (0 : ℝ) < (binarySupports n w).card := by
    rw [binarySupports_card]
    exact_mod_cast Nat.choose_pos hw
  unfold shellMean
  have hc : ∀ S ∈ binarySupports n w, f S = c := by
    intro S hS
    unfold binarySupports at hS
    exact hf S (mem_powersetCard.mp hS).2
  rw [sum_congr rfl (g := fun _ => c) hc,
    sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ h.ne']

/-- Cross moment of the shell and product likelihoods. -/
theorem binaryShell_crossMoment (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ x, 0 < Q₀.pmf x)
    (hw : w ≤ n)
    (hs : ∀ x, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) x| ≤ 1/2) :
    let N := iidDist Q₀ n
    let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n
    let F := binaryShell Q₀ Q₁ hw
    finiteMean N (fun z => F.pmf z / N.pmf z * (G.pmf z / N.pmf z)) =
      (1 + chiSqDivergence Q₁ Q₀ * ((w : ℝ) / n))^w := by
  dsimp only
  simp_rw [shellTilt_ref Q₀ Q₁ hQ₀ hs, shellTilt_shell Q₀ Q₁ hQ₀ hw]
  rw [mean_shell_mul _ (fun S => shellTilt Q₀ Q₁ (supportMask S))]
  refine shellMean_const_of_mem hw _ _ fun S hS => ?_
  rw [shellTilt_inner Q₀ Q₁ hQ₀]
  let c := 1 + chiSqDivergence Q₁ Q₀ * ((w : ℝ) / n)
  rw [show c^w = ∏ _i ∈ S, c by rw [prod_const, hS], ← prod_ite_mem_eq S]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [supportMask, hi, c]

/-- The shell's second moment is the generating function of the overlap of
two independent uniformly sampled supports. -/
theorem binaryShell_secondMoment (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ x, 0 < Q₀.pmf x)
    (hw : w ≤ n) :
    let N := iidDist Q₀ n
    let F := binaryShell Q₀ Q₁ hw
    finiteMean N (fun z => (F.pmf z / N.pmf z)^2) =
      shellMean w (n := n) (fun S => shellMean w
        (fun T => (1 + chiSqDivergence Q₁ Q₀)^(S ∩ T).card)) := by
  dsimp only
  simp_rw [shellTilt_shell Q₀ Q₁ hQ₀ hw, sq]
  let L (S : Finset (Fin n)) := shellTilt Q₀ Q₁ (supportMask S)
  rw [mean_shell_mul _ L]
  apply congrArg (shellMean w (n := n))
  funext S
  simp_rw [mul_comm (L S _)]
  rw [mean_shell_mul _ L]
  apply congrArg (shellMean w (n := n))
  funext T
  unfold L
  rw [shellTilt_inner Q₀ Q₁ hQ₀]
  let c := 1 + chiSqDivergence Q₁ Q₀
  rw [show c ^ (S ∩ T).card = ∏ _i ∈ S ∩ T, c by rw [prod_const],
    ← prod_ite_mem_eq (S ∩ T)]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> simp [supportMask, hi, hj, c]

/-- The squared density error reduces to the overlap series for any single
fixed support of the given size. -/
theorem binaryShell_l2_identity (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ x, 0 < Q₀.pmf x)
    (hw : w ≤ n)
    (hs : ∀ x, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) x| ≤ 1/2)
    (S : Finset (Fin n)) (hS : S.card = w) :
    let N := iidDist Q₀ n
    let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n
    let F := binaryShell Q₀ Q₁ hw
    let χ := chiSqDivergence Q₁ Q₀
    finiteMean N (fun z => (F.pmf z / N.pmf z - G.pmf z / N.pmf z)^2) =
      shellMean w (fun T => (1 + χ) ^ (S ∩ T).card) -
        2 * (1 + χ * ((w : ℝ) / n)) ^ w + (1 + χ * ((w : ℝ) / n) ^ 2) ^ n := by
  intro N G F χ
  let f (z : Fin n → Z) := F.pmf z / N.pmf z
  let g (z : Fin n → Z) := G.pmf z / N.pmf z
  have hff : finiteMean N (fun z => f z ^ 2) =
      shellMean w (fun T => (1 + χ) ^ (S ∩ T).card) := by
    refine (binaryShell_secondMoment Q₀ Q₁ hQ₀ hw).trans ?_
    refine shellMean_const_of_mem hw _ _ fun U hU => ?_
    rw [shellOverlap_mgf_eq U hU, shellOverlap_mgf_eq S hS]
  have hfg : finiteMean N (fun z => f z * g z) = (1 + χ * ((w : ℝ) / n))^w :=
    binaryShell_crossMoment Q₀ Q₁ hQ₀ hw hs
  have hgg : finiteMean N (fun z => g z ^ 2) = (1 + χ * ((w : ℝ) / n)^2)^n :=
    binaryReference_secondMoment Q₀ Q₁ hQ₀ hs
  rw [← hff, ← hfg, ← hgg]
  unfold finiteMean
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [f, g]
  ring

end

run_cmd do
  for result in #[``shellTilt_inner, ``shellTilt_shell, ``shellTilt_ref, ``mean_shell_mul,
      ``binaryReference_secondMoment,
      ``shellMean_const_of_mem, ``binaryShell_crossMoment, ``binaryShell_secondMoment,
      ``binaryShell_l2_identity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
