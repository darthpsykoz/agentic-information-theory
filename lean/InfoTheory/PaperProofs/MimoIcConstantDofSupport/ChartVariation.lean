import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CoordinateCharts

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Finset
open scoped BigOperators

private theorem graph_pivot {n : ℕ} (s : Finset (Fin n)) (A : ↥s → ↥(sᶜ) → ℂ)
    (i j : ↥s) : graphVector s A i j.val = if j = i then 1 else 0 := by
  classical
  unfold graphVector
  simp only [Pi.add_apply, Finset.sum_apply]
  have hz : (∑ q : ↥(sᶜ), (Pi.single q.val (A i q) : Fin n → ℂ) j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    have hn : j.val ≠ q.val := fun h => (mem_compl.mp q.property) (h ▸ j.property)
    simp [hn]
  rw [hz, add_zero]
  by_cases hji : j = i
  · subst j; simp
  · have hn : j.val ≠ i.val := fun h => hji (Subtype.ext h)
    simp [Pi.single_apply, hn, hji]

private theorem graph_compl {n : ℕ} (s : Finset (Fin n)) (A : ↥s → ↥(sᶜ) → ℂ)
    (i : ↥s) (q : ↥(sᶜ)) : graphVector s A i q.val = A i q := by
  classical
  unfold graphVector
  simp only [Pi.add_apply, Finset.sum_apply]
  have hn : q.val ≠ i.val := fun h => (mem_compl.mp q.property) (h ▸ i.property)
  simp only [Pi.single_apply, hn, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hne
    have hne' : q.val ≠ b.val := fun h => hne (Subtype.ext h.symm)
    simp [hne']
  · simp

 theorem chartLink_variation {M N : ℕ} (s : Finset (Fin M)) (t : Finset (Fin N))
    (A : ↥s → ↥(sᶜ) → ℂ) (B : ↥t → ↥(tᶜ) → ℂ)
    (F : FreeEntries s t) (H : Columns M N) (h : chartLink s t A B F = H)
    (d : ℂ →+ ℂ) (hd : ∀ x y, d (x*y) = d x * y + x * d y)
    (hs : ∀ (r : ↥(sᶜ)) (b : Fin N), d (H r.val b) = 0)
    (ht : ∀ (a : Fin M) (j : ↥t), d (H a j.val) = 0)
    (i : ↥s) (q : ↥(tᶜ)) :
    d (H i.val q.val) = (∑ j : ↥t, d (B j q) * F.2 i j) -
      ∑ r : ↥(sᶜ), (H r.val q.val - ∑ j : ↥t, B j q * H r.val j.val) * d (A i r) := by
  classical
  have hcompl (r : ↥(sᶜ)) (b : Fin N) : F.1 r b = H r.val b := by
    have hh := congrFun (congrFun h r.val) b
    simpa [chartLink, mem_compl.mp r.property] using hh
  have hchart (b : Fin N) : H i.val b =
      (∑ j : ↥t, F.2 i j * graphVector t B j b) - ∑ r : ↥(sᶜ), A i r * H r.val b := by
    have hh := congrFun (congrFun h i.val) b
    simpa [chartLink, i.property, Finset.sum_apply, hcompl, smul_eq_mul] using hh.symm
  have hpivot (j : ↥t) : F.2 i j = H i.val j.val + ∑ r : ↥(sᶜ), A i r * H r.val j.val := by
    have hh := hchart j.val
    simp only [graph_pivot] at hh
    have hsum : (∑ k : ↥t, F.2 i k * (if j = k then 1 else 0)) = F.2 i j := by
      simp
    rw [hsum] at hh
    exact eq_add_of_sub_eq hh.symm
  have hpder (j : ↥t) : d (F.2 i j) = ∑ r : ↥(sᶜ), d (A i r) * H r.val j.val := by
    rw [hpivot, map_add, map_sum, ht]
    simp only [zero_add, hd, hs, mul_zero, add_zero]
  rw [hchart q.val]
  simp only [graph_compl, map_sub, map_sum, hd, hs, mul_zero, add_zero, hpder]
  simp only [Finset.sum_add_distrib, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  have hswap : (∑ j : ↥t, ∑ r : ↥(sᶜ), (d (A i r) * H r.val j.val) * B j q) =
      ∑ r : ↥(sᶜ), ∑ j : ↥t, (B j q * H r.val j.val) * d (A i r) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hswap]
  have hf : (∑ j : ↥t, F.2 i j * d (B j q)) = ∑ j : ↥t, d (B j q) * F.2 i j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf]
  have hl : (∑ r : ↥(sᶜ), d (A i r) * H r.val q.val) =
      ∑ r : ↥(sᶜ), H r.val q.val * d (A i r) := by
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hl]
  ring

open Lean in
run_cmd do
  for decl in #[``chartLink_variation] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
