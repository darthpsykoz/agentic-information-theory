import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Linarith

/-! The even-trace optimization on actual Weierstrass elliptic curves. -/

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

variable (F : Type*) [Field F] [Fintype F]

/-- The Frobenius trace obtained by counting all nonsingular rational points, including infinity. -/
def ellipticPointTraceOccurs (t : ℤ) : Prop :=
  ∃ W : WeierstrassCurve F, W.IsElliptic ∧
    t = (Fintype.card F : ℤ) + 1 - Nat.card W.toAffine.Point

/-- The rational point type counted in the trace is finite over the finite field. -/
theorem finite_ellipticPoint (W : WeierstrassCurve F) : Finite W.toAffine.Point := by
  letI : Finite (WithZero {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2}) := by
    change Finite (Option _)
    infer_instance
  exact Finite.of_equiv _ W.toAffine.nonsingularPointEquiv.symm

/-- Waterhouse (1969), Theorem 4.1, in the even-trace, odd-characteristic case.
The exceptional traces of the form ±√q or ±3^((m+1)/2) are odd and therefore absent. -/
def CitedWaterhouseEvenTraces (p m : ℕ) : Prop :=
  ∀ t : ℤ, Even t →
    (ellipticPointTraceOccurs F t ↔
      t^2 ≤ 4 * (Fintype.card F : ℤ) ∧
      (¬ p ∣ t.natAbs ∨ (Even m ∧ t.natAbs = 2 * Nat.sqrt (Fintype.card F)) ∨
        (t = 0 ∧ (Odd m ∨ p % 4 ≠ 1))))

private noncomputable def evenTraceRadius (q p m : ℕ) : ℕ := by
  classical
  exact if Odd m ∧ p ∣ Nat.sqrt q then Nat.sqrt q - 1 else Nat.sqrt q

/-- Half the maximum even elliptic order, with the odd-degree correction. -/
noncomputable def waterhouseHalfMaxOrder (q p m : ℕ) : ℕ := (q + 1)/2 + evenTraceRadius q p m

private theorem even_hasse_lower {q : ℕ} {t : ℤ} (ht : Even t) (h : t^2 ≤ 4 * (q : ℤ)) :
    -(2 * (Nat.sqrt q : ℤ)) ≤ t := by
  obtain ⟨u, hu⟩ := ht
  have huq : u^2 ≤ (q : ℤ) := by
    rw [hu] at h
    nlinarith
  have habs : (↑(u.natAbs ^ 2) : ℤ) = u^2 := by
    rw [← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg u)]
  have huu : u.natAbs ≤ Nat.sqrt q := Nat.le_sqrt'.2 (by exact_mod_cast habs.le.trans huq)
  have huu' : (u.natAbs : ℤ) ≤ Nat.sqrt q := by exact_mod_cast huu
  have hneg : -u ≤ (u.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -u))
  omega

private theorem natAbs_neg_two_mul (n : ℕ) : (-(2 * (n : ℤ))).natAbs = 2 * n := by
  simp [Int.natAbs_mul]

private theorem two_mul_sub_one_nondiv {p s : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hs : 0 < s) (hps : p ∣ s) : ¬ p ∣ 2 * (s - 1) := by
  intro hd
  rcases hp.dvd_mul.mp hd with h | h
  · have hp₂ := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have he : s - (s - 1) = 1 := by omega
    exact hp.not_dvd_one (he ▸ Nat.dvd_sub hps h)

private theorem natAbs_neg_two_mul_of_optimum {q p m : ℕ} (hp : p.Prime)
    (hp₃ : 3 ≤ p) (hq : 0 < q) :
    ¬ p ∣ (-(2 * (evenTraceRadius q p m : ℤ))).natAbs ∨
      (Even m ∧ (-(2 * (evenTraceRadius q p m : ℤ))).natAbs = 2 * Nat.sqrt q) := by
  classical
  rw [natAbs_neg_two_mul, evenTraceRadius]
  by_cases hm : Even m
  · rw [ite_eq_right (fun h => (Nat.not_even_iff_odd.mpr h.1) hm)]
    exact Or.inr ⟨hm, rfl⟩
  · apply Or.inl
    by_cases hs : p ∣ Nat.sqrt q
    · rw [ite_eq_left ⟨Nat.not_even_iff_odd.mp hm, hs⟩]
      exact two_mul_sub_one_nondiv hp hp₃ (Nat.le_sqrt'.2 (by simpa using (Nat.succ_le_of_lt hq))) hs
    · rw [ite_eq_right (fun h => hs h.2)]
      intro hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hp₂ := Nat.le_of_dvd (by decide : 0 < 2) h
        omega
      · exact hs h

/-- Part (a) of Theorem 2 for the actual elliptic-curve point counts, conditional
only on the cited characterization of even traces. -/
theorem maximum_even_elliptic_order {p m : ℕ} [CharP F p]
    (hp : p.Prime) (hpodd : Odd p) (hq : Fintype.card F = p^m)
    (hWaterhouse : CitedWaterhouseEvenTraces F p m) :
    IsGreatest {N : ℕ | Even N ∧ ∃ W : WeierstrassCurve F,
      W.IsElliptic ∧ N = Nat.card W.toAffine.Point}
      (2 * waterhouseHalfMaxOrder (Fintype.card F) p m) := by
  classical
  let q := Fintype.card F
  let s := Nat.sqrt q
  let b := evenTraceRadius q p m
  have hqodd : Odd q := by
    change Odd (Fintype.card F)
    rw [hq]
    exact hpodd.pow
  have hp₃ : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨j, hj⟩ := hpodd
    omega
  have hqpos : 0 < q := Fintype.card_pos
  have hspos : 0 < s := Nat.le_sqrt'.2 (by simpa using (Nat.succ_le_of_lt hqpos))
  have hb : b ≤ s := by
    change evenTraceRadius q p m ≤ Nat.sqrt q
    unfold evenTraceRadius
    split <;> omega
  have hbsq : (b : ℤ)^2 ≤ q := by
    exact_mod_cast (Nat.le_sqrt'.1 hb)
  have hqeven : Even (q+1) := by
    obtain ⟨j, hj⟩ := hqodd
    exact ⟨j+1, by omega⟩
  have htwo : 2 * waterhouseHalfMaxOrder q p m = q + 1 + 2*b := by
    unfold waterhouseHalfMaxOrder
    change 2 * ((q+1)/2 + b) = _
    have hd := (even_iff_two_dvd.mp hqeven)
    omega
  rw [show Fintype.card F = q from rfl, htwo]
  have hcand : ellipticPointTraceOccurs F (-(2 * (b : ℤ))) := by
    have hEven : Even (-(2 * (b : ℤ))) := ⟨-(b : ℤ), by ring⟩
    apply (hWaterhouse _ hEven).mpr
    refine ⟨by change (-(2 * (b : ℤ)))^2 ≤ 4 * (q : ℤ); nlinarith, ?_⟩
    rcases natAbs_neg_two_mul_of_optimum hp hp₃ hqpos (m := m) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨W, hW, hWcard⟩ := hcand
  constructor
  · refine ⟨hqeven.add ⟨b, by omega⟩, W, hW, ?_⟩
    change -(2 * (b : ℤ)) = (q : ℤ) + 1 - Nat.card W.toAffine.Point at hWcard
    omega
  · rintro N ⟨hN, V, hV, rfl⟩
    let t : ℤ := (q : ℤ) + 1 - Nat.card V.toAffine.Point
    have htEven : Even t := (even_iff_two_dvd.mpr (by
      have hq₂ : (2 : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast even_iff_two_dvd.mp hqeven
      have hN₂ : (2 : ℤ) ∣ (Nat.card V.toAffine.Point : ℤ) := by
        exact_mod_cast even_iff_two_dvd.mp hN
      exact dvd_sub hq₂ hN₂))
    obtain ⟨hH, hcases⟩ := (hWaterhouse t htEven).mp ⟨V, hV, rfl⟩
    have ht := even_hasse_lower htEven hH
    change -(2 * (s : ℤ)) ≤ t at ht
    have hmin : -(2 * (b : ℤ)) ≤ t := by
      by_cases h : Odd m ∧ p ∣ s
      · have htne : t ≠ -(2 * (s : ℤ)) := by
          intro hz
          rw [hz, natAbs_neg_two_mul] at hcases
          rcases hcases with hno | ⟨he, _⟩ | ⟨hz', _⟩
          · exact hno (dvd_mul_of_dvd_right h.2 2)
          · exact (Nat.not_even_iff_odd.mpr h.1) he
          · omega
        obtain ⟨u, hu⟩ := htEven
        simp only [b, evenTraceRadius, show Nat.sqrt q = s from rfl, ite_eq_left h]
        omega
      · simpa [b, evenTraceRadius, show Nat.sqrt q = s from rfl, h] using ht
    change -(2 * (b : ℤ)) ≤ (q : ℤ) + 1 - Nat.card V.toAffine.Point at hmin
    omega

/-- The maximum-order curve has the subgroup evaluation set and forbidden sum
needed for the elliptic code construction of Part (b). -/
theorem exists_maximum_elliptic_order_indexTwo {p m : ℕ} [CharP F p] [DecidableEq F]
    (hp : p.Prime) (hpodd : Odd p) (hq : Fintype.card F = p^m)
    (hWaterhouse : CitedWaterhouseEvenTraces F p m) :
    ∃ (W : WeierstrassCurve F) (hW : W.IsElliptic),
      letI : W.IsElliptic := hW
      ∃ (H : AddSubgroup W.toAffine.Point) (x : W.toAffine.Point),
        Nat.card H = waterhouseHalfMaxOrder (Fintype.card F) p m ∧ H.index = 2 ∧ x ∉ H ∧
        ∀ S : Finset W.toAffine.Point, (∀ y ∈ S, y ∈ H) → (∑ y ∈ S, y) ≠ x := by
  obtain ⟨_, W, hW, hWcard⟩ := (maximum_even_elliptic_order F hp hpodd hq hWaterhouse).1
  letI : W.IsElliptic := hW
  letI : Finite W.toAffine.Point := finite_ellipticPoint F W
  have hd : 2 ∣ Nat.card (Multiplicative W.toAffine.Point) := ⟨_, hWcard.symm⟩
  obtain ⟨J, hi, _⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hd
  let H : AddSubgroup W.toAffine.Point := J.toAddSubgroup'
  have hindex : H.index = 2 := hi
  have hproper : H ≠ ⊤ := by
    intro h
    have := AddSubgroup.index_eq_one.mpr h
    omega
  obtain ⟨x, hx⟩ : ∃ x : W.toAffine.Point, x ∉ H := by
    by_contra! h
    exact hproper (top_unique fun x _ => h x)
  have hmul := H.index_mul_card
  rw [hindex, ← hWcard] at hmul
  refine ⟨W, hW, H, x, by omega, hindex, hx, ?_⟩
  intro S hS he
  exact hx (he ▸ H.sum_mem hS)

open Lean in
run_cmd do
  for result in #[``ellipticPointTraceOccurs, ``CitedWaterhouseEvenTraces,
      ``finite_ellipticPoint, ``waterhouseHalfMaxOrder, ``maximum_even_elliptic_order,
      ``exists_maximum_elliptic_order_indexTwo] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
