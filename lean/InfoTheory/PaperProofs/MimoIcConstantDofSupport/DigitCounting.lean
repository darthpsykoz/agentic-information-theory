import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Rational monomial spaces and exact digit counting for the MIMO achievability argument. -/

open Filter Module
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.MimoIcConstantDof

/-- A real monomial evaluated at the quotient-channel gains. -/
noncomputable def gainMonomial {r : ℕ} (e : Fin r → ℝ) (a : Fin r → ℕ) : ℝ :=
  ∏ i, e i ^ a i

/-- The distinct values of monomials of total degree at most the cutoff. -/
noncomputable def gainMonomials {r : ℕ} (e : Fin r → ℝ) (l : ℕ) : Finset ℝ :=
  ((Finset.univ : Finset (Fin r → Fin (l + 1))).filter
    (fun a => (∑ i, (a i).val) ≤ l)).image fun a => gainMonomial e fun i => (a i).val

theorem mem_gainMonomials {r l : ℕ} {e : Fin r → ℝ} {v : ℝ} :
    v ∈ gainMonomials e l ↔
      ∃ a : Fin r → ℕ, (∑ i, a i) ≤ l ∧ gainMonomial e a = v := by
  classical
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨fun i => (a i).val, (Finset.mem_filter.mp ha).2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    let b (i : Fin r) : Fin (l + 1) := ⟨a i, Nat.lt_succ_of_le <|
      (Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans ha⟩
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

/-- The rational span V_l in Lemma 8. -/
noncomputable def gainSpan {r : ℕ} (e : Fin r → ℝ) (l : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (gainMonomials e l : Set ℝ)

noncomputable instance {r : ℕ} (e : Fin r → ℝ) (l : ℕ) : FiniteDimensional ℚ (gainSpan e l) :=
  FiniteDimensional.span_of_finite ℚ (gainMonomials e l).finite_toSet

/-- The quantity p_l is the dimension of the rational monomial span. -/
noncomputable def gainDimension {r : ℕ} (e : Fin r → ℝ) (l : ℕ) : ℕ :=
  finrank ℚ (gainSpan e l)

private theorem one_mem_gainMonomials {r : ℕ} (e : Fin r → ℝ) (l : ℕ) :
    1 ∈ gainMonomials e l :=
  mem_gainMonomials.mpr ⟨fun _ => 0, by simp, by simp [gainMonomial]⟩

private theorem gainSpan_mono {r : ℕ} (e : Fin r → ℝ) : Monotone (gainSpan e) := by
  intro l m h
  apply Submodule.span_mono
  intro v hv
  obtain ⟨a, ha, he⟩ := mem_gainMonomials.mp hv
  exact mem_gainMonomials.mpr ⟨a, ha.trans h, he⟩

theorem gainDimension_pos {r : ℕ} (e : Fin r → ℝ) (l : ℕ) :
    0 < gainDimension e l := by
  rw [gainDimension, Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨1, Submodule.subset_span (one_mem_gainMonomials e l)⟩, fun h =>
    one_ne_zero (congrArg Subtype.val h)⟩

private theorem gainDimension_mono {r : ℕ} (e : Fin r → ℝ) :
    Monotone (gainDimension e) := by
  intro l m h
  exact Submodule.finrank_mono (gainSpan_mono e h)

private theorem gainDimension_le_pow {r : ℕ} (e : Fin r → ℝ) (l : ℕ) :
    gainDimension e l ≤ (l + 1)^r := by
  classical
  have h : gainDimension e l ≤ (gainMonomials e l).card := by
    exact finrank_span_finset_le_card (R := ℚ) (gainMonomials e l)
  exact h.trans (Finset.card_image_le.trans
    ((Finset.card_filter_le _ _).trans (by simp)))

/-- Lemma 8(1): successive dimensions have lower limiting ratio one.
An eventual growth factor above one contradicts the polynomial dimension bound. -/
theorem gainDimension_ratio_liminf {r : ℕ} (e : Fin r → ℝ) :
    liminf (fun l : ℕ => (gainDimension e (l + 1) : ℝ) / gainDimension e l) atTop = 1 := by
  let p := gainDimension e
  let ratio (l : ℕ) := (p (l + 1) : ℝ) / p l
  have hp (l : ℕ) : (0 : ℝ) < p l := by exact_mod_cast gainDimension_pos e l
  have hratio : ∀ᶠ l in atTop, 1 ≤ ratio l := Eventually.of_forall fun l =>
    (le_div_iff₀ (hp l)).mpr (by simpa using (show (p l : ℝ) ≤ p (l + 1) by
      exact_mod_cast gainDimension_mono e (Nat.le_succ l)))
  have hUpper (a : ℝ) (hevent : ∀ᶠ l in atTop, a ≤ ratio l) : a ≤ 1 := by
    by_contra! ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
    have hpow (n : ℕ) : a^n ≤ (p (n + N) : ℝ) := by
      induction n with
      | zero =>
        simpa using (show (1 : ℝ) ≤ p N by exact_mod_cast gainDimension_pos e N)
      | succ n ih =>
        have hh := (le_div_iff₀ (hp (n + N))).mp (hN (n + N) (by omega))
        rw [pow_succ, mul_comm]
        exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (by
          simpa only [Nat.succ_eq_add_one, Nat.add_right_comm n 1 N] using hh)
    have hpoly (n : ℕ) : 1 ≤ ((n + (N + 1) : ℕ) : ℝ)^r / a^n := by
      rw [le_div_iff₀ (by positivity), one_mul]
      refine (hpow n).trans ?_
      exact_mod_cast (by simpa [p, Nat.add_assoc] using gainDimension_le_pow e (n + N))
    have hlim : Tendsto (fun n : ℕ => ((n + (N + 1) : ℕ) : ℝ)^r / a^n) atTop (𝓝 0) := by
      have h := (tendsto_pow_const_div_const_pow_of_one_lt r ha).comp
        (tendsto_add_atTop_nat (N + 1))
      have hh := h.const_mul (a^(N + 1))
      simp only [mul_zero] at hh
      refine hh.congr fun n => ?_
      change a^(N + 1) * (((n + (N + 1) : ℕ) : ℝ)^r / a^(n + (N + 1))) =
        ((n + (N + 1) : ℕ) : ℝ)^r / a^n
      rw [pow_add a n (N + 1)]
      have haz : a ≠ 0 := by linarith
      field_simp
    obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds zero_lt_one)).exists
    exact (not_lt_of_ge (hpoly n)) hn
  exact le_antisymm
    (liminf_le_of_le (isBoundedUnder_of_eventually_ge hratio) hUpper)
    (le_liminf_of_le ⟨1, fun a ha => hUpper a (eventually_map.mp ha)⟩ hratio)

private theorem mul_mem_gainSpan_succ {r l : ℕ} (e : Fin r → ℝ) (i : Fin r)
    {v : ℝ} (hv : v ∈ gainMonomials e l) : e i * v ∈ gainSpan e (l + 1) := by
  classical
  obtain ⟨a, ha, rfl⟩ := mem_gainMonomials.mp hv
  apply Submodule.subset_span
  refine mem_gainMonomials.mpr ⟨fun j => a j + if j = i then 1 else 0, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega
  · simp only [gainMonomial, pow_add, Finset.prod_mul_distrib]
    have he : (∏ j : Fin r, e j ^ (if j = i then 1 else 0)) = e i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [he, mul_comm]

/-- One may always choose a basis consisting of evaluated monomials, even
when the gain values satisfy algebraic relations. -/
theorem exists_gainMonomialBasis {r : ℕ} (e : Fin r → ℝ) (l : ℕ) :
    ∃ b : Basis (Fin (gainDimension e l)) ℚ (gainSpan e l),
      ∀ h, (b h : ℝ) ∈ gainMonomials e l := by
  classical
  let s : Set (gainSpan e l) :=
    (Subtype.val : gainSpan e l → ℝ) ⁻¹' (gainMonomials e l : Set ℝ)
  have hs : ⊤ ≤ Submodule.span ℚ s := by
    unfold s gainSpan
    rw [Submodule.span_span_coe_preimage]
  let b := Basis.ofSpan hs
  letI := FiniteDimensional.fintypeBasisIndex b
  let reindex := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  refine ⟨b.reindex reindex, fun h => ?_⟩
  let i : Fin (finrank ℚ (gainSpan e l)) := h
  change (b.reindex reindex) i ∈ s
  have hi : (b.reindex reindex) i = b (reindex.symm i) := b.reindex_apply reindex i
  have hmem : b (reindex.symm i) ∈ s :=
    Basis.ofSpan_subset hs (Set.mem_range_self (reindex.symm i))
  exact Eq.mpr (congrArg (fun x => x ∈ s) hi) hmem

/-- The digit corresponding to an integer vector of coefficients in the given
monomial basis. -/
noncomputable def basisDigit {r l p Q : ℕ} {e : Fin r → ℝ}
    (b : Basis (Fin p) ℚ (gainSpan e l)) (c : Fin p → Fin Q) : ℝ :=
  ∑ h, ((c h).val : ℝ) * (b h : ℝ)

noncomputable def gainDigits {r l p : ℕ} {e : Fin r → ℝ}
    (b : Basis (Fin p) ℚ (gainSpan e l)) (Q : ℕ) : Finset ℝ :=
  Finset.univ.image (basisDigit b (Q := Q))

/-- The first assertion in Lemma 8(2). Distinct digit vectors have different
evaluations because the gain span is taken over the rationals. -/
theorem gainDigits_card {r l p : ℕ} {e : Fin r → ℝ}
    (b : Basis (Fin p) ℚ (gainSpan e l)) (Q : ℕ) :
    (gainDigits b Q).card = Q^p := by
  have hb (c : Fin p → Fin Q) :
      basisDigit b c = (b.equivFun.symm (fun h => ((c h).val : ℚ)) : ℝ) := by
    rw [Basis.equivFun_symm_apply]
    simp [basisDigit, Rat.smul_def]
  rw [gainDigits, Finset.card_image_of_injective, Finset.card_univ]
  · simp
  · intro c d h
    simp only [hb] at h
    have h' := b.equivFun.symm.injective (Subtype.val_injective h)
    funext i
    exact Fin.ext (by exact_mod_cast congrFun h' i)

/-- The actual scalar values obtained by adding signed gain–digit products.
The three sign indices give the integers -1, 0, and 1. -/
noncomputable def signedGainDigitSums {r l p : ℕ} (e : Fin r → ℝ)
    (b : Basis (Fin p) ℚ (gainSpan e l)) (n₀ Q : ℕ) : Finset ℝ :=
  (Finset.univ : Finset (Fin n₀ → Fin 3 × Fin r × (Fin p → Fin Q))).image
    fun t => ∑ k, (((t k).1.val : ℝ) - 1) * e (t k).2.1 * basisDigit b (t k).2.2

private theorem common_integer_coordinates {I : Type*} [Fintype I] (a : I → ℚ) :
    ∃ θ : ℕ, 0 < θ ∧ ∃ z : I → ℤ, ∀ i, (θ : ℚ) * a i = (z i : ℚ) := by
  classical
  let θ := ∏ i, (a i).den
  have hp : 0 < θ := Finset.prod_pos fun i _ => Rat.den_pos _
  have hdiv (i : I) : (a i).den ∣ θ :=
    Finset.dvd_prod_of_mem (fun j => (a j).den) (Finset.mem_univ i)
  choose k hk using hdiv
  refine ⟨θ, hp, fun i => (k i : ℤ) * (a i).num, fun i => ?_⟩
  nth_rw 1 [hk i]
  push_cast
  conv_lhs => arg 2; rw [← Rat.num_div_den (a i)]
  have hn : ((a i).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (a i)).ne'
  field_simp [hn] <;> ring

/-- The second assertion of Lemma 8(2). The constant is fixed by the gain
coordinates in the next rational span and is independent of Q. -/
theorem signedGainDigitSums_card_le {r l p p' : ℕ} (e : Fin r → ℝ)
    (b : Basis (Fin p) ℚ (gainSpan e l))
    (hb : ∀ h, (b h : ℝ) ∈ gainMonomials e l)
    (b' : Basis (Fin p') ℚ (gainSpan e (l + 1))) (n₀ : ℕ) :
    ∃ C : ℕ, ∀ Q ≥ 2, (signedGainDigitSums e b n₀ Q).card ≤ (2 * C * Q + 1)^p' := by
  classical
  let w (i : Fin r) (h : Fin p) : gainSpan e (l + 1) :=
    ⟨e i * (b h : ℝ), mul_mem_gainSpan_succ e i (hb h)⟩
  obtain ⟨θ, hθ, z, hz⟩ := common_integer_coordinates
    (fun t : Fin r × Fin p × Fin p' => b'.repr (w t.1 t.2.1) t.2.2)
  let Z := (Finset.univ : Finset (Fin r × Fin p × Fin p')).sup fun t => (z t).natAbs
  let C := n₀ * p * Z
  have hZ (i : Fin r) (h : Fin p) (g : Fin p') : |z (i, h, g)| ≤ (Z : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.le_sup (f := fun t => (z t).natAbs) (Finset.mem_univ (i, h, g))
  have hexpand (i : Fin r) (h : Fin p) :
      (θ : ℝ) * (e i * (b h : ℝ)) = ∑ g, (z (i, h, g) : ℝ) * (b' g : ℝ) := by
    have hreal (g : Fin p') :
        (θ : ℝ) * (b'.repr (w i h) g : ℝ) = (z (i, h, g) : ℝ) := by
      exact_mod_cast hz (i, h, g)
    have hsum : (∑ g, (b'.repr (w i h) g : ℝ) * (b' g : ℝ)) = e i * (b h : ℝ) := by
      have ht := congrArg Subtype.val (b'.sum_repr (w i h))
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, w] using ht
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [← mul_assoc, hreal]
  refine ⟨C, fun Q hQ => ?_⟩
  let I := Finset.Icc (-((C * Q : ℕ) : ℤ)) (C * Q : ℤ)
  let Output := ∀ _ : Fin p', {n : ℤ // n ∈ I}
  let decode (v : Output) : ℝ := (θ : ℝ)⁻¹ * ∑ g, ((v g).val : ℝ) * (b' g : ℝ)
  have hcI : I.card = 2 * C * Q + 1 := by
    rw [Int.card_Icc]
    have hn : (0 : ℤ) ≤ (C : ℤ) * Q := by positivity
    have he : (C : ℤ) * Q + 1 - -(↑(C * Q) : ℤ) = ((2 * C * Q + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  have hsubset : signedGainDigitSums e b n₀ Q ⊆ (Finset.univ : Finset Output).image decode := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    let coeff (g : Fin p') : ℤ :=
      ∑ k, ∑ h, (((t k).1.val : ℤ) - 1) * ((t k).2.2 h).val * z ((t k).2.1, h, g)
    have hbound (g : Fin p') : |coeff g| ≤ (C : ℤ) * Q := by
      have hterm (k : Fin n₀) (h : Fin p) :
          |(((t k).1.val : ℤ) - 1) * ((t k).2.2 h).val * z ((t k).2.1, h, g)| ≤ (Q : ℤ) * Z := by
        have hs : |(((t k).1.val : ℤ) - 1)| ≤ 1 := by
          rw [abs_le]
          have := (t k).1.isLt
          omega
        have ht : (0 : ℤ) ≤ ((t k).2.2 h).val := by positivity
        have htQ : (((t k).2.2 h).val : ℤ) ≤ Q := by exact_mod_cast ((t k).2.2 h).isLt.le
        rw [abs_mul, abs_mul, abs_of_nonneg ht]
        exact (mul_le_mul (mul_le_mul hs htQ ht (by norm_num)) (hZ _ _ _)
          (abs_nonneg _) (by positivity)).trans_eq
            (by ring)
      calc
        |coeff g| ≤ ∑ k, |∑ h, (((t k).1.val : ℤ) - 1) *
            ((t k).2.2 h).val * z ((t k).2.1, h, g)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n₀, ∑ _ : Fin p, (Q : ℤ) * Z := by
          refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun h _ => hterm k h
        _ = _ := by simp [C]; ring
    let v (g : Fin p') : {n : ℤ // n ∈ I} :=
      ⟨coeff g, Finset.mem_Icc.mpr (by
        have hd := abs_le.mp (hbound g)
        simpa only [I, Nat.cast_mul] using hd)⟩
    refine Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ?_⟩
    have hθr : (θ : ℝ) ≠ 0 := by exact_mod_cast hθ.ne'
    apply (mul_right_injective₀ hθr)
    dsimp only [decode]
    rw [← mul_assoc, mul_inv_cancel₀ hθr, one_mul]
    simp only [v, coeff, basisDigit, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_one,
      Int.cast_natCast, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    apply Finset.sum_congr rfl
    intro h _
    calc
      _ = (((t k).1.val : ℝ) - 1) * ((t k).2.2 h).val *
          ∑ g, (z ((t k).2.1, h, g) : ℝ) * (b' g : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      _ = _ := by rw [← hexpand]; ring
  refine (Finset.card_le_card hsubset).trans (Finset.card_image_le.trans ?_)
  simp [Output, hcI]

/-- Both parts of the digit-counting lemma in the manuscript's rational
monomial spaces. The count is uniform in the integer digit range. -/
theorem digitCounting {r : ℕ} (e : Fin r → ℝ) :
    liminf (fun l : ℕ => (gainDimension e (l + 1) : ℝ) / gainDimension e l) atTop = 1 ∧
      ∀ l (b : Basis (Fin (gainDimension e l)) ℚ (gainSpan e l)),
        (∀ h, (b h : ℝ) ∈ gainMonomials e l) →
        (∀ Q ≥ 2, (gainDigits b Q).card = Q^(gainDimension e l)) ∧
        ∀ n₀, ∃ C : ℕ, ∀ Q ≥ 2,
          (signedGainDigitSums e b n₀ Q).card ≤ (2 * C * Q + 1)^(gainDimension e (l + 1)) := by
  refine ⟨gainDimension_ratio_liminf e, fun l b hb => ⟨fun Q _ => gainDigits_card b Q, ?_⟩⟩
  obtain ⟨b', _⟩ := exists_gainMonomialBasis e (l + 1)
  exact signedGainDigitSums_card_le e b hb b'

run_cmd do
  for result in #[``gainDimension_pos, ``gainDimension_ratio_liminf, ``exists_gainMonomialBasis, ``gainDigits_card, ``digitCounting] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
