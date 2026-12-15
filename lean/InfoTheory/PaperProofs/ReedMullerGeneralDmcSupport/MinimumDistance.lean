import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalSampling

/-! The exact minimum-weight lower bound for the frozen Reed–Muller code. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (rm_zero_eq_span)
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Word (m : ℕ) := Point m → ZMod 2

private theorem binary_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
private theorem binary_sums_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by decide +revert

private theorem rmWordWeight_as_sum {m : ℕ} (f : Word m) :
    rmWordWeight f = ∑ x : Point m, if f x = 1 then (1 : ℕ) else 0 := by
  classical
  unfold rmWordWeight
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]

/-- Any nonzero binary word has positive Hamming weight. -/
theorem rmWordWeight_pos_of_ne_zero {m : ℕ} {f : Word m} (hf : f ≠ 0) : 0 < rmWordWeight f := by
  classical
  have h : ∃ x, f x = 1 := by
    by_contra! hz
    apply hf
    funext x
    exact (binary_cases (f x)).resolve_right (hz x)
  obtain ⟨x,hx⟩ := h
  exact Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩

/-- The two last-coordinate slices partition the Hamming weight. -/
theorem rmWordWeight_snoc {m : ℕ} (f : Word (m+1)) :
    rmWordWeight f = rmWordWeight (fun z : Point m => f (Fin.snoc z 0)) +
      rmWordWeight (fun z : Point m => f (Fin.snoc z 1)) := by
  classical
  simp_rw [rmWordWeight_as_sum]
  let e := Fin.snocEquiv (fun _ : Fin (m+1) => ZMod 2)
  rw [← e.sum_comp (fun x => if f x = 1 then (1:ℕ) else 0), Fintype.sum_prod_type]
  have hU : (univ : Finset (ZMod 2)) = {0,1} := by decide
  rw [hU, sum_insert (by decide), sum_singleton]
  rfl

/-- A wrong last-coordinate parity certifies a one in at least one slice. -/
theorem rmWordWeight_lastDerivative_le {m : ℕ} (f : Word (m+1)) :
    rmWordWeight (lastCoordinateDerivative f) ≤ rmWordWeight f := by
  classical
  rw [rmWordWeight_snoc]
  simp_rw [rmWordWeight_as_sum]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  change (if f (Fin.snoc z 0) + f (Fin.snoc z 1) = 1 then (1:ℕ) else 0) ≤
    (if f (Fin.snoc z 0) = 1 then 1 else 0) + (if f (Fin.snoc z 1) = 1 then 1 else 0)
  rcases binary_cases (f (Fin.snoc z 0)) with ha | ha <;>
    rcases binary_cases (f (Fin.snoc z 1)) with hb | hb <;> simp [ha,hb]

private def snocZeroLinear (m : ℕ) : Point m →ₗ[ZMod 2] Point (m+1) where
  toFun z := Fin.snoc z 0
  map_add' a b := by
    funext i
    refine Fin.lastCases (by simp) (fun j => by simp) i
  map_smul' c a := by
    funext i
    refine Fin.lastCases (by simp) (fun j => by simp) i

private theorem rm_zero_word_eq_one {m : ℕ} {f : Word m} (hf : f ∈ reedMullerCode m 0) (hne : f ≠ 0) :
    f = fun _ => 1 := by
  rw [rm_zero_eq_span] at hf
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
  rcases binary_cases c with h | h
  · rw [h, zero_smul] at hc
    exact False.elim (hne hc.symm)
  · rw [h, one_smul] at hc
    exact hc.symm

/-- Proposition 1(4), the exact `2^(m-r)` minimum-weight lower bound on
all nonzero words of the actual Reed–Muller code. -/
theorem reedMuller_minimum_weight {m r : ℕ} (hr : r ≤ m) {f : Word m}
    (hf : f ∈ reedMullerCode m r) (hne : f ≠ 0) : 2 ^ (m-r) ≤ rmWordWeight f := by
  classical
  induction m generalizing r with
  | zero =>
      simpa using (Nat.succ_le_iff.mpr (rmWordWeight_pos_of_ne_zero hne))
  | succ m ih =>
      by_cases hFull : r = m+1
      · rw [hFull, Nat.sub_self, pow_zero]
        exact rmWordWeight_pos_of_ne_zero hne
      · have hr' : r ≤ m := by omega
        cases r with
        | zero =>
            rw [rm_zero_word_eq_one hf hne]
            simp [rmWordWeight, ZMod.card]
        | succ r =>
            let d := lastCoordinateDerivative f
            by_cases hd : d = 0
            · let g : Word m := fun z => f (Fin.snoc z 0)
              have hgh : (fun z : Point m => f (Fin.snoc z 1)) = g := by
                funext z
                have h := congrFun hd z
                change f (Fin.snoc z 0) + f (Fin.snoc z 1) = 0 at h
                exact (binary_sums_zero_iff _ _).mp h |>.symm
              have hG : g ∈ reedMullerCode m (r+1) :=
                reedMullerCode_comp_linear_dimensions hf (snocZeroLinear m)
              have hg : g ≠ 0 := by
                intro h0
                apply hne
                funext y
                obtain ⟨⟨b,z⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (m+1) => ZMod 2)).surjective y
                change f (Fin.snoc z b) = 0
                rcases binary_cases b with hb | hb
                · rw [hb]; exact congrFun h0 z
                · rw [hb]; exact (congrFun hgh z).trans (congrFun h0 z)
              have hBound := ih hr' hG hg
              rw [rmWordWeight_snoc f, hgh, ← two_mul]
              have hExp : (m+1)-(r+1) = (m-(r+1))+1 := by omega
              rw [hExp, pow_succ']
              exact Nat.mul_le_mul_left _ hBound
            · have hD : d ∈ reedMullerCode m r := lastCoordinateDerivative_mem hf
              rw [show (m+1)-(r+1) = m-r by omega]
              exact (ih (by omega) hD hd).trans (rmWordWeight_lastDerivative_le f)

run_cmd do
  for result in #[``rmWordWeight_pos_of_ne_zero, ``rmWordWeight_snoc, ``rmWordWeight_lastDerivative_le,
      ``reedMuller_minimum_weight] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
