import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ListLikelihood

/-! Maximum likelihood realizes the optimal average block risk for this uniform code. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Output (m k : ℕ) := Point m → Fin k

private noncomputable local instance codeFintype (m r : ℕ) :
    Fintype (reedMullerCode m r) := Fintype.ofFinite _

/-- A deterministic optimizer over all codewords, using the physical product
likelihood and the uniform codeword prior. -/
noncomputable def rmBlockMapDecoder {m r k : ℕ} (W : DMC Bool (Fin k)) (y : Output m k) :
    reedMullerCode m r :=
  ((univ : Finset (reedMullerCode m r)).exists_max_image (fun c => rmWordLikelihood W c.val y)
    ⟨0, mem_univ _⟩).choose

theorem rmBlockMapDecoder_maximizes {m r k : ℕ} (W : DMC Bool (Fin k)) (y : Output m k)
    (c : reedMullerCode m r) :
    rmWordLikelihood W c.val y ≤ rmWordLikelihood W (rmBlockMapDecoder (r := r) W y).val y :=
  ((univ : Finset (reedMullerCode m r)).exists_max_image (fun c => rmWordLikelihood W c.val y)
    ⟨0, mem_univ _⟩).choose_spec.2 c (mem_univ _)

/-- The optimal uniform Reed–Muller block error. -/
noncomputable def rmOptimalBlockError {m r k : ℕ} (W : DMC Bool (Fin k)) : ℝ :=
  rmDecoderRisk W (rmBlockMapDecoder (m := m) (r := r) W)

theorem rmOptimalBlockError_le {m r k : ℕ} (W : DMC Bool (Fin k))
    (d : Output m k → reedMullerCode m r) : rmOptimalBlockError (m := m) (r := r) W ≤ rmDecoderRisk W d := by
  classical
  let q : ℝ := 1/(Nat.card (reedMullerCode m r) : ℝ)
  have hRisk (g : Output m k → reedMullerCode m r) :
      rmDecoderRisk W g =
        ∑ y : Output m k, ((∑ c : reedMullerCode m r, jointAtom W (c,y)) - q * rmWordLikelihood W (g y).val y) := by
    unfold rmDecoderRisk
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro y _
    have hC : (∑ c : reedMullerCode m r, if g y = c then jointAtom W (c,y) else 0) =
        q * rmWordLikelihood W (g y).val y := by
      simp only [sum_ite_eq, mem_univ, ↓reduceIte]
      rfl
    rw [← hC, ← sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    by_cases h : g y = c <;> simp [h]
  unfold rmOptimalBlockError
  rw [hRisk, hRisk]
  exact sum_le_sum fun y _ => sub_le_sub_left (mul_le_mul_of_nonneg_left
    (rmBlockMapDecoder_maximizes W y (d y)) (by dsimp [q]; positivity)) _

/-- The code finset used by the cataloged block-risk functional. -/
noncomputable def rmCodeFinset (m r : ℕ) : Finset ((Point m) → ZMod 2) := by
  exact (univ : Finset (reedMullerCode m r)).map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_rmCodeFinset_iff {m r : ℕ} (c : Point m → ZMod 2) :
    c ∈ rmCodeFinset m r ↔ c ∈ reedMullerCode m r := by
  classical
  constructor
  · intro h
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp h
    exact z.property
  · intro h
    exact Finset.mem_map.mpr ⟨⟨c,h⟩, mem_univ _, rfl⟩

theorem rmBlockError_eq_decoderRisk {m r k : ℕ} (W : DMC Bool (Fin k))
    (d : Output m k → reedMullerCode m r) :
    rmBlockError W m (rmCodeFinset m r) (fun y => (d y).val) = rmDecoderRisk W d := by
  classical
  have hCard : (rmCodeFinset m r).card = Nat.card (reedMullerCode m r) := by
    rw [rmCodeFinset, card_map, card_univ, Nat.card_eq_fintype_card]
  have hNonzero : (rmCodeFinset m r).card ≠ 0 := by rw [hCard]; exact Nat.card_pos.ne'
  rw [rmBlockError, ite_eq_right hNonzero, hCard, rmDecoderRisk, Fintype.sum_prod_type]
  unfold rmCodeFinset
  rw [sum_map, mul_sum]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  change (1/(Nat.card (reedMullerCode m r):ℝ)) *
    (if (d y).val ≠ c.val then rmWordLikelihood W c.val y else 0) =
    (if d y ≠ c then (1/(Nat.card (reedMullerCode m r):ℝ)) * rmWordLikelihood W c.val y else 0)
  have he : (d y).val = c.val ↔ d y = c := Subtype.ext_iff.symm
  by_cases h : d y = c
  · simp [h]
  · have hv : (d y).val ≠ c.val := fun H => h (he.mp H)
    simp [h, hv]

run_cmd do
  for result in #[``rmBlockMapDecoder_maximizes, ``rmOptimalBlockError_le, ``mem_rmCodeFinset_iff,
      ``rmBlockError_eq_decoderRisk] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
