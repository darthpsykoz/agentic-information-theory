import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL

/-! Binary sparse constant-composition laws and the uniform deterministic
density comparison in the sparse constant-composition lemma, part (3). -/

open Finset
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z] {n w : ℕ}

/-- The output law of the binary shell. A binary word of weight w is specified
uniquely by its support S, uniformly chosen among the w-subsets. -/
noncomputable def binaryShell (Q₀ Q₁ : ProbDist Z) (hw : w ≤ n) : ProbDist (Fin n → Z) where
  pmf z := (∑ S ∈ powersetCard w (univ : Finset (Fin n)),
    ∏ i, (if i ∈ S then Q₁ else Q₀).pmf (z i)) / (n.choose w : ℝ)
  nonneg z := div_nonneg (sum_nonneg fun S _ =>
    prod_nonneg fun i _ => (if i ∈ S then Q₁ else Q₀).nonneg (z i)) (Nat.cast_nonneg _)
  sum_one := by
    have hS (S : Finset (Fin n)) : (∑ z : Fin n → Z,
        ∏ i, (if i ∈ S then Q₁ else Q₀).pmf (z i)) = 1 := by
      rw [← Fintype.prod_sum (fun i a => (if i ∈ S then Q₁ else Q₀).pmf a)]
      exact prod_eq_one fun i _ => (if i ∈ S then Q₁ else Q₀).sum_one
    have hc : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hw
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [hS, card_powersetCard, hc.ne']

/-- The shell likelihood ratio is a normalized elementary symmetric sum. -/
theorem binaryShell_density (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ a, 0 < Q₀.pmf a)
    (hw : w ≤ n) (z : Fin n → Z) :
    (binaryShell Q₀ Q₁ hw).pmf z / (iidDist Q₀ n).pmf z =
      (∑ S ∈ powersetCard w (univ : Finset (Fin n)),
        ∏ i ∈ S, Q₁.pmf (z i) / Q₀.pmf (z i)) / (n.choose w : ℝ) := by
  unfold binaryShell iidDist
  dsimp only
  rw [div_right_comm, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← prod_div_distrib, ← prod_ite_mem_eq S]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi, (hQ₀ (z i)).ne']

/-- Dropping the distinctness restriction costs at most the terms with
repeated indices in the ordinary power. Induct on the available positions. -/
private theorem shell_sum_bound (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (s : Finset (Fin n)) (k : ℕ) :
    (k.factorial : ℝ) * (∑ S ∈ powersetCard k s, ∏ i ∈ S, r i) ≤
      (∑ i ∈ s, r i) ^ k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      have he : powersetCard (k+1) (∅ : Finset (Fin n)) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp (by simp)
      simp [he]
  | @insert a s ha ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hnot (S : Finset (Fin n)) {j : ℕ} (hS : S ∈ powersetCard j s) : a ∉ S :=
        fun h => ha ((mem_powersetCard.mp hS).1 h)
      have hd : Disjoint (powersetCard (k+1) s) ((powersetCard k s).image (insert a)) := by
        refine Finset.disjoint_left.mpr fun S hS hi => ?_
        obtain ⟨T, _, rfl⟩ := mem_image.mp hi
        exact hnot _ hS (mem_insert_self _ _)
      have hinj : Set.InjOn (insert a) (↑(powersetCard k s) : Set (Finset (Fin n))) := by
        intro S hS T hT h
        simpa [hnot S hS, hnot T hT] using congrArg (fun U : Finset (Fin n) => U.erase a) h
      have he : (∑ S ∈ powersetCard k s, ∏ i ∈ insert a S, r i) =
          r a * ∑ S ∈ powersetCard k s, ∏ i ∈ S, r i := by
        rw [mul_sum]
        exact sum_congr rfl fun S hS => prod_insert (hnot _ hS)
      rw [powersetCard_succ_insert ha, sum_union hd, sum_image hinj, he,
        sum_insert ha, add_comm (r a), mul_add]
      have hs := Finset.sum_nonneg (s := s) fun i _ => hr i
      refine le_trans ?_ (pow_add_mul_le_add_pow hs
        (show 0 ≤ 2 * (∑ i ∈ s, r i) + r a by linarith [hr a]) (k+1))
      refine add_le_add (ih (k+1)) ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have ht := mul_le_mul_of_nonneg_left (ih k)
        (mul_nonneg (Nat.cast_nonneg (k+1)) (hr a))
      convert ht using 1 <;> ring


/-- The shell density is bounded by a linear exponential tilt, with an
explicit uniform loss for sampling without replacement. -/
theorem binaryShell_density_exp (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ a, 0 < Q₀.pmf a)
    (hw : w ≤ n) (hn : 0 < n) (hw' : 2 * (w : ℝ) ≤ n) (z : Fin n → Z) :
    (binaryShell Q₀ Q₁ hw).pmf z / (iidDist Q₀ n).pmf z ≤
      Real.exp (2 * (w : ℝ)^2 / n +
        ∑ i, referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)) := by
  let r (i : Fin n) := Q₁.pmf (z i) / Q₀.pmf (z i)
  have hr (i) : 0 ≤ r i := div_nonneg (Q₁.nonneg _) (hQ₀ _).le
  let A := ∑ S ∈ powersetCard w (univ : Finset (Fin n)), ∏ i ∈ S, r i
  have hA : 0 ≤ A := sum_nonneg fun S _ => prod_nonneg fun i _ => hr i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - w := by linarith
  have hc : (0 : ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hw
  have hfac : ((n : ℝ) - w)^w ≤ (w.factorial : ℝ) * n.choose w := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.cast_sub hw]
    exact_mod_cast (Nat.pow_le_pow_left (show n - w ≤ n + 1 - w by omega) w).trans
      (Nat.pow_sub_le_descFactorial n w)
  have hx : (n : ℝ) / (n - (w : ℝ)) ≤ Real.exp (2 * (w : ℝ) / n) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hd, add_mul, div_mul_eq_mul_div, one_mul]
    rw [← sub_le_iff_le_add, le_div_iff₀ hn']
    nlinarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg w)]
  have hy : (∑ i, r i) / n ≤ Real.exp ((∑ i, r i) / n - 1) := by
    simpa using Real.add_one_le_exp ((∑ i, r i) / n - 1)
  rw [binaryShell_density Q₀ Q₁ hQ₀]
  change A / (n.choose w : ℝ) ≤ _
  calc
    _ ≤ ((∑ i, r i) / ((n : ℝ) - w)) ^ w := by
      rw [div_pow, div_le_div_iff₀ hc (by positivity)]
      calc
        _ ≤ A * ((w.factorial : ℝ) * n.choose w) := mul_le_mul_of_nonneg_left hfac hA
        _ = ((w.factorial : ℝ) * A) * n.choose w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (shell_sum_bound r hr univ w) hc.le
    _ ≤ (Real.exp (2 * (w : ℝ) / n) * Real.exp ((∑ i, r i) / n - 1)) ^ w := by
      apply pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ => hr i) hd.le)
      rw [show (∑ i, r i) / ((n : ℝ) - w) =
        (n : ℝ) / (n - (w : ℝ)) * ((∑ i, r i) / n) by field_simp]
      exact mul_le_mul hx hy (div_nonneg (sum_nonneg fun i _ => hr i) hn'.le)
        (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      simp only [referenceScore, Fintype.sum_unique]
      simp only [← Finset.sum_div, ← Finset.mul_sum,
        sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, r]
      field_simp

private theorem shell_log_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    x - 2*x^2 ≤ Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith [(abs_le.mp hx).1]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ hp]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2*x by linarith [(abs_le.mp hx).1])]

/-- Finite comparison with the actual sparse product, allowing zero mass
in the active row. The tilt need only be bounded pointwise by e ≤ 1/2. -/
theorem binaryShell_ratio_finite (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ a, 0 < Q₀.pmf a)
    (hw : w ≤ n) (hn : 0 < n) (hw' : 2 * (w : ℝ) ≤ n)
    {e : ℝ} (he : e ≤ 1/2)
    (hs : ∀ a, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) a| ≤ e)
    (z : Fin n → Z) :
    let G := iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w)
      (fun a => (hs a).trans he)) n
    (binaryShell Q₀ Q₁ hw).pmf z / (iidDist Q₀ n).pmf z ≤
      Real.exp (2 * (w : ℝ)^2 / n + 2 * n * e^2) * (G.pmf z / (iidDist Q₀ n).pmf z) := by
  intro G
  let t (i : Fin n) := referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) (z i)
  have ht (i) : |t i| ≤ 1/2 := (hs (z i)).trans he
  have hpos (i) : 0 < 1 + t i := by linarith [(abs_le.mp (ht i)).1]
  have hG : G.pmf z / (iidDist Q₀ n).pmf z = Real.exp (∑ i, Real.log (1 + t i)) := by
    change (∏ i, Q₀.pmf (z i) * (1 + t i)) / (∏ i, Q₀.pmf (z i)) = _
    rw [prod_mul_distrib, mul_div_cancel_left₀ _
      (prod_pos fun i _ => hQ₀ (z i)).ne', Real.exp_sum]
    exact prod_congr rfl fun i _ => (Real.exp_log (hpos i)).symm
  have hl (i) : t i ≤ 2 * e^2 + Real.log (1 + t i) := by
    have hsq : (t i)^2 ≤ e^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs (z i)) 2
    linarith [shell_log_lower (ht i)]
  rw [hG, ← Real.exp_add]
  refine (binaryShell_density_exp Q₀ Q₁ hQ₀ hw hn hw' z).trans (Real.exp_le_exp.mpr ?_)
  have hsum := sum_le_sum (s := univ) fun i _ => hl i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change 2 * (w : ℝ)^2 / n + (∑ i, t i) ≤ _
  linarith

/-- The deterministic bound of the sparse constant-composition lemma (3).
The two densities use exactly the same innocent product in the denominator.
The output, blocklength, and weight are all quantified after the constant. -/
theorem binaryShell_ratio_uniform (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ a, 0 < Q₀.pmf a)
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C₁ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℕ, ∀ hw : w ≤ n,
      (w : ℝ) ≤ C₀ * Real.sqrt n →
      ∃ hs : ∀ a, |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) a| ≤ 1/2,
      ∀ z : Fin n → Z,
        (binaryShell Q₀ Q₁ hw).pmf z / (iidDist Q₀ n).pmf z ≤ C₁ *
          ((iidDist (referenceMarginal Q₀ (fun _ : Unit => Q₁) hQ₀ n (fun _ => w) hs) n).pmf z /
            (iidDist Q₀ n).pmf z) := by
  let B := 1 + ∑ a, |Q₁.pmf a / Q₀.pmf a - 1|
  let A := C₀ * B
  have hB : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have hB' : 0 < B := by linarith
  have hA : 0 < A := mul_pos hC₀ hB'
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 ((2*A)^2))
  refine ⟨Real.exp (2*C₀^2 + 2*A^2), Real.exp_pos _, N, fun n hn w hw hw₀ => ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith [le_max_left (1 : ℝ) ((2*A)^2)]
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have hsq := Real.sq_sqrt hn'.le
  have hh : 2*A ≤ Real.sqrt (n : ℝ) := by
    have hh' := Real.sqrt_le_sqrt ((le_max_right _ _).trans (hN.trans hnR))
    rwa [Real.sqrt_sq (by positivity)] at hh'
  have hw' : 2 * (w : ℝ) ≤ n := by
    have hl : C₀ ≤ A := le_mul_of_one_le_right hC₀.le hB
    have hl' : 2*C₀ ≤ Real.sqrt (n : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hl' hsqrt.le]
  have hs (a) : |referenceScore Q₀ (fun _ : Unit => Q₁) n (fun _ => w) a| ≤
      A / Real.sqrt n := by
    have hb : |Q₁.pmf a / Q₀.pmf a - 1| ≤ B := by
      exact (Finset.single_le_sum
        (fun x (_ : x ∈ (univ : Finset Z)) => abs_nonneg (Q₁.pmf x / Q₀.pmf x - 1))
        (mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)
    simp only [referenceScore, Fintype.sum_unique, abs_div, abs_mul,
      abs_of_nonneg hn'.le, abs_of_nonneg (show (0 : ℝ) ≤ w by positivity)]
    calc
      _ ≤ (C₀ * Real.sqrt n * B) / n :=
        div_le_div_of_nonneg_right (mul_le_mul hw₀ hb (abs_nonneg _) (by positivity)) hn'.le
      _ = A / Real.sqrt n := by
        dsimp [A]
        field_simp
        exact hsq
  have he : A / Real.sqrt n ≤ 1/2 := (div_le_iff₀ hsqrt).mpr (by linarith)
  refine ⟨fun a => (hs a).trans he, fun z => ?_⟩
  have hnp : 0 < n := by exact_mod_cast hn'
  refine (binaryShell_ratio_finite Q₀ Q₁ hQ₀ hw hnp hw' he hs z).trans ?_
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (ProbDist.nonneg _ _) (ProbDist.nonneg _ _))
  apply Real.exp_le_exp.mpr
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [div_le_iff₀ hn']
    have hw2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hw₀ 2
    rw [mul_pow, hsq] at hw2
    linarith
  · rw [div_pow, hsq]
    field_simp

run_cmd do
  for result in #[``binaryShell, ``binaryShell_density, ``shell_sum_bound,
      ``binaryShell_density_exp, ``shell_log_lower,
      ``binaryShell_ratio_finite,
      ``binaryShell_ratio_uniform] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
