import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.OriginExit
import Mathlib.Probability.Distributions.Binomial

/-! The monomial basis, dimension, and exact binomial rate of Reed–Muller codes. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open Finset MeasureTheory
open scoped BigOperators

/-- Indices of the monomials of allowed degree. -/
abbrev AllowedMonomial (m r : ℕ) := {S : Finset (Fin m) // S.card ≤ r}

private theorem monomial_on_indicator {m : ℕ} (T S : Finset (Fin m)) :
    rmMonomial m T (fun i => if i ∈ S then 1 else 0) = if T ⊆ S then 1 else 0 := by
  unfold rmMonomial
  split_ifs with h
  · exact prod_eq_one fun i hi => ite_eq_left (h hi)
  · obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hiT (ite_eq_right hiS)

private theorem allowedMonomial_linearIndependent (m r : ℕ) :
    LinearIndependent (ZMod 2) (fun S : AllowedMonomial m r => rmMonomial m S.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have hRank (n : ℕ) : ∀ T : AllowedMonomial m r, T.val.card = n → c T = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro T hT
        let x : Fin m → ZMod 2 := fun i => if i ∈ T.val then 1 else 0
        have hx := congrFun hc x
        have hEval : (∑ U : AllowedMonomial m r, c U * if U.val ⊆ T.val then 1 else 0) = 0 := by
          change (∑ U : AllowedMonomial m r, c U • rmMonomial m U.val) x = 0 at hx
          rw [Finset.sum_apply] at hx
          simpa only [Pi.smul_apply, smul_eq_mul, x, monomial_on_indicator] using hx
        rw [Finset.sum_eq_single T] at hEval
        · simpa using hEval
        · intro U _ hne
          by_cases hsub : U.val ⊆ T.val
          · have hProper := ssubset_of_subset_of_ne hsub (fun he => hne (Subtype.ext he))
            have hlt : U.val.card < n := hT ▸ card_lt_card hProper
            simp [ih U.val.card hlt U rfl]
          · simp [hsub]
        · simp
  exact hRank S.val.card S rfl

private theorem reedMuller_eq_span_monomials (m r : ℕ) :
    reedMullerCode m r =
      Submodule.span (ZMod 2) (Set.range (fun S : AllowedMonomial m r => rmMonomial m S.val)) := by
  unfold reedMullerCode
  congr 1
  ext f
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨⟨S, hS⟩, rfl⟩
  · rintro ⟨S, rfl⟩
    exact ⟨S.val, S.property, rfl⟩

/-- The basis of the actual Reed–Muller code indexed by allowed monomials. -/
noncomputable def reedMullerMonomialBasis (m r : ℕ) :
    Module.Basis (AllowedMonomial m r) (ZMod 2) (reedMullerCode m r) :=
  (Module.Basis.span (allowedMonomial_linearIndependent m r)).map
    (LinearEquiv.ofEq _ _ (reedMuller_eq_span_monomials m r).symm)

/-- The basis vectors are precisely the manuscript's square-free monomials. -/
theorem reedMullerMonomialBasis_apply (m r : ℕ) (S : AllowedMonomial m r) :
    (reedMullerMonomialBasis m r S : (Fin m → ZMod 2) → ZMod 2) = rmMonomial m S.val := by
  simp [reedMullerMonomialBasis]

/-- The dimension in Proposition 1(1), with zero binomial coefficients also allowing `r > m`. -/
theorem reedMuller_finrank_eq_binomial_sum (m r : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode m r) = ∑ j ∈ range (r+1), m.choose j := by
  classical
  rw [Module.finrank_eq_card_basis (reedMullerMonomialBasis m r)]
  let S := (range (r+1)).biUnion fun j => (univ : Finset (Fin m)).powersetCard j
  have hS (T : Finset (Fin m)) : T ∈ S ↔ T.card ≤ r := by
    simp only [S, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun ⟨j, hj, hT⟩ => by omega, fun h => ⟨T.card, by omega, rfl⟩⟩
  let e : AllowedMonomial m r ≃ {T // T ∈ S} :=
    { toFun := fun T => ⟨T.val, (hS T).mpr T.property⟩
      invFun := fun T => ⟨T.val, (hS T).mp T.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  unfold S
  rw [Finset.card_biUnion]
  · simp only [card_powersetCard, card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro T hi hj
    exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

/-- The rate in Proposition 1(1) is the CDF of the actual fair-binomial measure. -/
theorem binomialRate_eq_binomial_cdf (m r : ℕ) :
    binomialRate m r =
      (ProbabilityTheory.binomial m ⟨1/2, by norm_num⟩).real (Set.Iic r) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1/2, by norm_num⟩
  change binomialRate m r = (ProbabilityTheory.binomial m p).real (Set.Iic r)
  have hSet : (↑(range (r+1)) : Set ℕ) = Set.Iic r := by
    ext j
    simp
  rw [← hSet, ← MeasureTheory.sum_measureReal_singleton, binomialRate, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [ProbabilityTheory.binomial_real_singleton]
  change (m.choose j : ℝ) / (2:ℝ)^m =
    (m.choose j : ℝ) * (1/2:ℝ)^j * (1 - 1/2:ℝ)^(m-j)
  by_cases hj : j ≤ m
  · rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hj, div_pow, one_pow, mul_one_div]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]

/-- The actual normalized dimension equals the manuscript's binomial probability. -/
theorem reedMuller_rate_eq_binomial_cdf (m r : ℕ) :
    (Module.finrank (ZMod 2) (reedMullerCode m r) : ℝ) / (2 : ℝ)^m =
      (ProbabilityTheory.binomial m ⟨1/2, by norm_num⟩).real (Set.Iic r) := by
  rw [← binomialRate_eq_binomial_cdf, reedMuller_finrank_eq_binomial_sum, binomialRate]
  push_cast
  rfl

run_cmd do
  for result in #[``reedMullerMonomialBasis_apply, ``reedMuller_finrank_eq_binomial_sum,
      ``binomialRate_eq_binomial_cdf, ``reedMuller_rate_eq_binomial_cdf] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
