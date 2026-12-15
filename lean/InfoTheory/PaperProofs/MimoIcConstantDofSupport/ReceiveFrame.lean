import InfoTheory.PaperProofs.MimoIcConstantDofSupport.RestrictedProjection

set_option maxHeartbeats 2000000

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open scoped BigOperators

 def realFrame {m N : ℕ} (Φ : Fin m → Fin N → ℂ) :
    (Fin N → ℂ) →ₗ[ℝ] (Fin (m*2) → ℝ) where
  toFun x := projectionRealVector (fun k => ∑ b, star (Φ k b) * x b)
  map_add' x y := by
    ext i
    simp only [projectionRealVector, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Complex.add_re, Complex.add_im]
    split_ifs <;> rfl
  map_smul' c x := by
    ext i
    simp only [projectionRealVector, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      Finset.mul_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    split_ifs <;> simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc] <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem realFrame_single {m N : ℕ} (Φ : Fin m → Fin N → ℂ)
    (a : Fin m) (r : Fin 2) (b : Fin N) (z : ℂ) :
    realFrame Φ (Pi.single b z) (finProdFinEquiv (a,r)) =
      if r = 0 then (star (Φ a b) * z).re else (star (Φ a b) * z).im := by
  classical
  change projectionRealVector (fun k => ∑ c, star (Φ k c) * (Pi.single b z : Fin N → ℂ) c) _ = _
  have hs (k : Fin m) : (∑ c, star (Φ k c) * (Pi.single b z : Fin N → ℂ) c) = star (Φ k b) * z := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [Pi.single_apply, hc.symm]
    · simp
  simp only [projectionRealVector, Equiv.symm_apply_apply, hs]

theorem realFrame_orthonormal {m N : ℕ} (Φ : Fin m → Fin N → ℂ)
    (h : ∀ i k, ∑ b, star (Φ i b) * Φ k b = if i = k then (1 : ℂ) else 0) :
    ∀ i k, ∑ u : Fin N × Bool,
      realFrame Φ (Pi.single u.1 (if u.2 then Complex.I else 1)) i *
      realFrame Φ (Pi.single u.1 (if u.2 then Complex.I else 1)) k =
        if i = k then (1 : ℝ) else 0 := by
  classical
  intro i k
  let e := finProdFinEquiv (m := m) (n := 2)
  obtain ⟨⟨a,ar⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,br⟩,rfl⟩ := e.surjective k
  have hre := congrArg Complex.re (h a b)
  have him := congrArg Complex.im (h a b)
  dsimp only [e]
  fin_cases ar <;> fin_cases br <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, realFrame_single] <;>
    simp [Complex.mul_re, Complex.mul_im,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq] at hre him ⊢ <;>
    split_ifs at hre him ⊢ <;> simp_all <;>
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at * <;>
    simp only [mul_comm (Φ _ _).im (Φ _ _).re] at * <;> linarith

open Lean in
run_cmd do
  for decl in #[``realFrame_orthonormal] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
