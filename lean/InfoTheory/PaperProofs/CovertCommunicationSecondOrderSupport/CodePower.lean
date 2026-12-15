import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedTransfer

/-! Theorem 2 converse. Average a finite test-power shortfall over the actual
uniform key and message. The rate need not lie on a specified inverse branch. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z : Type*} [Fintype Y] [Fintype Z] {n M K : ℕ}

theorem codePower_average (W : DMC Bool Z) (hM : 0 < M) (hK : 0 < K)
    (enc : Fin K → Fin M → Fin n → Bool) (T : (Fin n → Z) → ℝ)
    {c p x : ℝ}
    (hpow : ∀ a : Fin n → Bool, p ≤ (∑ y, (W.power n).trans a y * T y) +
      c * max (x - binaryWeight a) 0) :
    letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0,hK⟩,⟨0,hM⟩⟩⟩
    let R := codebookWardenLaw W ProbDist.uniform (fun a : Fin K × Fin M => enc a.1 a.2)
    p ≤ (∑ y, R.pmf y * T y) +
      c * ((∑ s, ∑ m, max (x - (binaryWeight (enc s m) : ℝ)) 0) / ((K : ℝ) * M)) := by
  have hk : 0 < (K:ℝ)*M := by positivity
  simp only [codebookWardenLaw, mixtureDist, dmcRow, ProbDist.uniform, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type, ← mul_sum]
  simp_rw [mul_assoc, ← mul_sum]
  rw [one_div, inv_mul_eq_div, ← mul_div_assoc, ← add_div, le_div_iff₀ hk]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_sum]
  calc
    _ = ∑ _ : Fin K, ∑ _ : Fin M, p := by simp; ring
    _ ≤ _ := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [sum_comm, ← sum_add_distrib]
      refine sum_le_sum fun m _ => ?_
      simpa only [sum_mul] using hpow (enc s m)


/-- A code with log size at least f(x) inherits the test's power at x
up to the per-coordinate loss times a blocklength-independent constant. -/
theorem codePower_converse (B : DMC Bool Y) {ε : ℝ} (hshort : WeightShortfallConverse B ε) :
    ∃ H > 0, ∀ {n M : ℕ} (W : DMC Bool Z) (cover : ProbDist (Fin n → Z) → Prop),
    KeyedMeasure B W ε n cover M →
    ∀ x : ℝ, 1 ≤ x →
    binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε x ≤ log M →
    ∀ (T : (Fin n → Z) → ℝ) (p c : ℝ), 0 ≤ c →
    (∀ a : Fin n → Bool, p ≤ (∑ z, (W.power n).trans a z * T z) +
      c * max (x - binaryWeight a) 0) →
    ∃ R, cover R ∧ p ≤ (∑ z, R.pmf z * T z) + c * H := by
  let D := klNats (dmcRow B true) (dmcRow B false)
  obtain ⟨hk,H,hH,hs⟩ := hshort
  change 0 < D/2 at hk
  have hD : 0 < D := by linarith
  refine ⟨H/(D/2),by positivity,?_⟩
  rintro n M W cover ⟨hm,K,hk',enc,dec,herr,hcover⟩ x hx hr T p c hc hp
  obtain ⟨y,hy,he⟩ := binaryRate_exists_ge hD hx hr
  have hpow (a : Fin n → Bool) : p ≤ (∑ z, (W.power n).trans a z * T z) +
      c * max (y - binaryWeight a) 0 :=
    (hp a).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub hy le_rfl) le_rfl) hc))
  refine ⟨_,hcover,(codePower_average W hm hk' enc T hpow).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hs hm hk' enc dec herr y (hx.trans hy) he).2 hc)


run_cmd do
  for result in #[``codePower_average, ``codePower_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
