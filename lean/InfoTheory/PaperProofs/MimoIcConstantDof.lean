import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-! The decomposition-regime envelope for the constant symmetric MIMO interference channel. -/

open scoped BigOperators
open Module

namespace InfoTheory.PaperProofs.MimoIcConstantDof

abbrev DimensionPair (M N : ℕ) := Fin (M+1) × Fin (N+1)
abbrev CrossLink (K M N : ℕ) :=
  Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ)

/-- A dimension pair is attainable if uniform subspaces with that pair exist for
every cross-link array. Diagonal entries of the array are ignored. -/
def Attainable (K M N : ℕ) (p : DimensionPair M N) : Prop :=
  ∀ H : CrossLink K M N,
    ∃ (V : Fin K → Submodule ℂ (Fin M → ℂ)) (W : Fin K → Submodule ℂ (Fin N → ℂ)),
      (∀ i, finrank ℂ (V i) = p.1.val) ∧ (∀ j, finrank ℂ (W j) = p.2.val) ∧
        ∀ i j, i ≠ j → (V i).map (H j i) ≤ W j

private def origin (M N : ℕ) : DimensionPair M N := (0, 0)
private def full (M N : ℕ) : DimensionPair M N := (Fin.last M, Fin.last N)

private theorem attainable_origin (K M N : ℕ) : Attainable K M N (origin M N) := by
  intro H
  refine ⟨fun _ => ⊥, fun _ => ⊥, ?_, ?_, fun i j _ => ?_⟩
  · simp [origin, finrank_bot]
  · simp [origin, finrank_bot]
  · simp

private theorem attainable_full (K M N : ℕ) : Attainable K M N (full M N) := by
  intro H
  exact ⟨fun _ => ⊤, fun _ => ⊤, fun _ => by simp [full], fun _ => by simp [full],
    fun _ _ _ => le_top⟩

/-- The ordinate of the lower convex hull at the given abscissa, expressed
with one coefficient per integer dimension pair. -/
noncomputable def envelope (K M N : ℕ) (x : ℝ) : ℝ :=
  sInf {y | ∃ w : DimensionPair M N → ℝ,
    (∀ p, 0 ≤ w p) ∧ (∀ p, ¬ Attainable K M N p → w p = 0) ∧
      (∑ p, w p) = 1 ∧ (∑ p, w p * p.1.val) = x ∧ (∑ p, w p * p.2.val) = y}

/-- The per-user intersection of the envelope with the available dimensions. -/
noncomputable def envelopeDoF (K M N : ℕ) : ℝ :=
  sSup {x | x ∈ Set.Icc 0 (M : ℝ) ∧ x + envelope K M N x ≤ N}

/-- The dimension count in Proposition 3(2), kept explicit while the geometric
argument from attainability to the count is unformalized. -/
def AttainableDimensionCount (K M N : ℕ) : Prop :=
  ∀ p : DimensionPair M N, Attainable K M N p →
    1 ≤ p.1.val → p.2.val < N →
      let x : ℝ := p.1.val
      let y : ℝ := p.2.val
      ((K : ℝ) - 1)*x*((N : ℝ) - y) ≤ x*((M : ℝ) - x) + y*((N : ℝ) - y)

private theorem point_above_line {K M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hregime : (M : ℝ)/N + (N : ℝ)/M ≤ (K : ℝ)-1)
    (hcount : AttainableDimensionCount K M N) {p : DimensionPair M N}
    (hp : Attainable K M N p) :
    ((N : ℝ)/M) * p.1.val ≤ p.2.val := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  let x : ℝ := p.1.val
  let y : ℝ := p.2.val
  have hxM : x ≤ M := by dsimp [x]; exact_mod_cast (show p.1.val ≤ M by omega)
  have hy₀ : 0 ≤ y := by positivity
  by_contra! hbelow
  change y < (N : ℝ)/M*x at hbelow
  have hx₀ : 0 < x := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hNp.le hMp.le) h
    linarith
  have hyN : y < N := hbelow.trans_le (by
    calc
      _ ≤ ((N : ℝ)/M)*M := mul_le_mul_of_nonneg_left hxM (by positivity)
      _ = N := div_mul_cancel₀ _ hMp.ne')
  have hdim := hcount p hp (by dsimp [x] at hx₀; exact_mod_cast hx₀)
    (by dsimp [y] at hyN; exact_mod_cast hyN)
  change ((K : ℝ)-1)*x*((N : ℝ)-y) ≤ x*((M : ℝ)-x)+y*((N : ℝ)-y) at hdim
  have h₁ : ((M : ℝ)-x)/((N : ℝ)-y) < (M : ℝ)/N := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hyN) hNp]
    have h := (lt_div_iff₀ hMp).mp (show y < (N : ℝ)*x/M by
      convert hbelow using 1
      ring)
    nlinarith
  have h₂ : y/x < (N : ℝ)/M := (div_lt_iff₀ hx₀).mpr hbelow
  have hsum : ((K : ℝ)-1) ≤ ((M : ℝ)-x)/((N : ℝ)-y) + y/x := by
    have h := (le_div_iff₀ (mul_pos hx₀ (sub_pos.mpr hyN))).mpr (by
      simpa only [mul_assoc] using hdim)
    refine h.trans_eq ?_
    field_simp [hx₀.ne', (sub_pos.mpr hyN).ne']
  linarith

set_option maxHeartbeats 600000 in
/-- The convex envelope and numerical DoF crossing in Corollary 1, given the
dimension-count implication of Proposition 3(2). -/
theorem decompositionEnvelope {K M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hregime : (M : ℝ)/N + (N : ℝ)/M ≤ (K : ℝ)-1)
    (hcount : AttainableDimensionCount K M N) :
    (∀ x ∈ Set.Icc 0 (M : ℝ), envelope K M N x = ((N : ℝ)/M)*x) ∧
      envelopeDoF K M N = (M : ℝ)*N/(M+N) := by
  classical
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hlower (x y : ℝ) (w : DimensionPair M N → ℝ) (h₀ : ∀ p, 0 ≤ w p)
      (hs : ∀ p, ¬ Attainable K M N p → w p = 0)
      (hx : (∑ p, w p * p.1.val) = x) (hy : (∑ p, w p * p.2.val) = y) :
      ((N : ℝ)/M)*x ≤ y := by
    rw [← hx, ← hy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    by_cases hp : Attainable K M N p
    · calc
        _ = w p * (((N : ℝ)/M) * p.1.val) := by ring
        _ ≤ w p * p.2.val :=
          mul_le_mul_of_nonneg_left (point_above_line hM hN hregime hcount hp) (h₀ p)
    · simp [hs p hp]
  have he (x : ℝ) (hx : x ∈ Set.Icc 0 (M : ℝ)) :
      envelope K M N x = ((N : ℝ)/M)*x := by
    let t := x/(M : ℝ)
    have ht : 0 ≤ t := div_nonneg hx.1 hMp.le
    have ht₁ : t ≤ 1 := (div_le_one hMp).mpr hx.2
    let w (p : DimensionPair M N) :=
      (if p = full M N then t else 0) + (if p = origin M N then 1-t else 0)
    have hw (p : DimensionPair M N) : 0 ≤ w p := by
      unfold w
      split_ifs <;> linarith
    have hws (p : DimensionPair M N) (hp : ¬ Attainable K M N p) : w p = 0 := by
      have hf : p ≠ full M N := by rintro rfl; exact hp (attainable_full K M N)
      have hz : p ≠ origin M N := by rintro rfl; exact hp (attainable_origin K M N)
      simp [w, hf, hz]
    have htot : (∑ p, w p) = 1 := by simp [w, Finset.sum_add_distrib]
    have hsingle (p : DimensionPair M N) (c : ℝ) (f : DimensionPair M N → ℝ) :
        (∑ q, (if q = p then c else 0) * f q) = c * f p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [hqp]
      · simp
    have hsum (f : DimensionPair M N → ℝ) :
        (∑ p, w p * f p) = t * f (full M N) + (1-t) * f (origin M N) := by
      simp_rw [w, add_mul, Finset.sum_add_distrib]
      rw [hsingle, hsingle]
    have hxw : (∑ p, w p * p.1.val) = x := by
      rw [hsum (fun p => p.1.val)]
      simp [full, origin, t, hMp.ne']
    have hyw : (∑ p, w p * p.2.val) = ((N : ℝ)/M)*x := by
      rw [hsum (fun p => p.2.val)]
      simp [full, origin, t]
      ring
    exact IsLeast.csInf_eq ⟨⟨w, hw, hws, htot, hxw, hyw⟩,
      fun y ⟨v, hv, hs, _, hxv, hyv⟩ => hlower x y v hv hs hxv hyv⟩
  refine ⟨he, ?_⟩
  have hsum : 0 < (M : ℝ) + N := add_pos hMp hNp
  let d : ℝ := (M : ℝ)*N/(M+N)
  have hd : d ∈ Set.Icc 0 (M : ℝ) := by
    refine ⟨by positivity, (div_le_iff₀ hsum).mpr ?_⟩
    nlinarith
  have hde : d + ((N : ℝ)/M)*d = N := by
    dsimp [d]
    field_simp
  apply IsGreatest.csSup_eq
  refine ⟨⟨hd, by rw [he d hd, hde]⟩, ?_⟩
  rintro x ⟨hx, h⟩
  rw [he x hx] at h
  by_contra! hgt
  have hprod := mul_lt_mul_of_pos_left hgt (div_pos hNp hMp)
  linarith

run_cmd do
  for result in #[``decompositionEnvelope] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
